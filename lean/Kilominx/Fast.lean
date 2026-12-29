import Kilominx.Basic
/-! # Arrays built on all processors -/
namespace Kilominx

@[inline] def rd (A : Array Nat) (i : Nat) : Nat := A.getD i 0

def spawnAll {α : Type} (n s : Nat) (f : Nat → α) : (r z : Nat) → List (Task (Array α))
  | 0, _ => []
  | r + 1, z => Task.spawn (fun _ => Array.ofFn (n := min s (n - s * z)) fun i => f (s * z + i.val)) :: spawnAll n s f r (z + 1)
def gather {α : Type} : List (Task (Array α)) → Array α → Array α
  | [], A => A
  | t :: l, A => gather l (A ++ t.get)
/-- The array of `f 0, .., f (n - 1)`. -/
def buildA {α : Type} (n : Nat) (f : Nat → α) : Array α := gather (spawnAll n ((n + 63) / 64) f 64 0) (Array.mkEmpty n)

/-- Does `p` hold for all numbers below `n`? Blocks of `s` on all processors. -/
def checkAll (n s : Nat) (p : Nat → Bool) : Bool :=
  let ts := (List.range (n / s + 1)).map fun b => Task.spawn fun _ => below s fun i => decide (n ≤ s * b + i) || p (s * b + i)
  ts.all Task.get

/-- `f (i + r - 1) (... (f i a))` -/
@[specialize] def up {α : Type} (f : Nat → α → α) : (r i : Nat) → α → α
  | 0, _, a => a
  | r + 1, i, a => up f r (i + 1) (f i a)

/-- `f 0 + .. + f (n - 1)` -/
@[specialize] def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

section
variable {α : Type} (d : α)
theorem getD_ge {A : Array α} {i} (h : A.size ≤ i) : A.getD i d = d := by
  simp only [Array.getD]; rw [dif_neg (Nat.not_lt.2 h)]
theorem getD_ofFn {n : Nat} {f : Fin n → α} {i} (h : i < n) : (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem getD_append (A B : Array α) (i) : (A ++ B).getD i d = if i < A.size then A.getD i d else B.getD (i - A.size) d := by
  have s := Array.size_append A B
  by_cases h : i < A.size
  · rw [if_pos h]
    unfold Array.getD
    rw [dif_pos (show i < (A ++ B).size by omega), dif_pos h]
    exact Array.get_append_left h
  · rw [if_neg h]
    by_cases c : i - A.size < B.size
    · unfold Array.getD
      rw [dif_pos (show i < (A ++ B).size by omega), dif_pos c]
      exact Array.get_append_right (by omega)
    · rw [getD_ge _ (by omega), getD_ge _ (by omega)]
theorem gather_ok (n s : Nat) (f : Nat → α) : ∀ (r z : Nat) (A : Array α), A.size = min (s * z) n → (∀ i, i < A.size → A.getD i d = f i) →
    (gather (spawnAll n s f r z) A).size = min (s * (z + r)) n ∧ ∀ i, i < (gather (spawnAll n s f r z) A).size → (gather (spawnAll n s f r z) A).getD i d = f i
  | 0, z, A, hs, h => ⟨hs, h⟩
  | r + 1, z, A, hs, h => by
    unfold spawnAll gather
    rw [show z + (r + 1) = z + 1 + r by omega]
    have m : s * (z + 1) = s * z + s := rfl
    apply gather_ok n s f r (z + 1)
    · rw [Array.size_append, hs]; simp only [Task.spawn, Array.size_ofFn]; omega
    · intro i hi
      rw [Array.size_append] at hi
      simp only [Task.spawn, Array.size_ofFn] at hi
      rw [getD_append]
      by_cases c : i < A.size
      · rw [if_pos c]; exact h i c
      · rw [if_neg c]
        have : i - A.size < min s (n - s * z) := by omega
        simp only [Task.spawn]
        rw [getD_ofFn d this]
        show f (s * z + (i - A.size)) = f i
        congr 1; omega
theorem getD_buildA {n} {f : Nat → α} {i} (h : i < n) : (buildA n f).getD i d = f i := by
  have := gather_ok d n ((n + 63) / 64) f 64 0 (Array.mkEmpty n) (by show 0 = _; omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
  apply this.2
  rw [this.1]; omega
end

theorem all_get {α} {f : α → Bool} : ∀ {l : List α}, (l.map fun a => Task.spawn fun _ => f a).all Task.get = true → ∀ a ∈ l, f a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, m => by
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact all_get h.2 a m
theorem mem_range {n i : Nat} (hi : i < n) : i ∈ List.range n := by
  have key : ∀ n l i, i < n ∨ i ∈ l → i ∈ List.range.loop n l := by
    intro n
    induction n with
    | zero => intro l i h; exact h.resolve_left (Nat.not_lt_zero _)
    | succ n ih =>
      intro l i h
      apply ih
      rcases h with h | h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ List.mem_cons_self _ _)
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact key n [] i (Or.inl hi)
theorem checkAll_ok {n s p} (hs : 0 < s) (h : checkAll n s p = true) {i} (hi : i < n) : p i = true := by
  unfold checkAll at h
  have d := Nat.div_add_mod i s
  have l : i / s < n / s + 1 := by
    rw [Nat.div_lt_iff_lt_mul hs, Nat.succ_mul]
    have := Nat.div_add_mod n s; have := Nat.mod_lt n hs
    rw [Nat.mul_comm]; omega
  have := all_get h (i / s) (mem_range l)
  have := below_iff.1 this (i % s) (Nat.mod_lt _ hs)
  rw [d, Bool.or_eq_true, decide_eq_true_eq] at this
  exact this.resolve_left (by omega)
end Kilominx
