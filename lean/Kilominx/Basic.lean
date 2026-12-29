import Kilominx.Defs
import Kilominx.Lists
import Lean
namespace Kilominx

/-- Close `f = true` by kernel evaluation (nothing is trusted beyond the kernel). -/
elab "kernel_eval" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let t ← g.getType'
    let some (_, _, r) := t.eq? | throwError "kernel_eval: goal is not an equation"
    g.assign (← Lean.Meta.mkEqRefl r)
  Lean.Elab.Tactic.replaceMainGoal []

def allB {α} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: l => cond (f a) (allB f l) false
theorem allB_iff {α} {f : α → Bool} {l} : allB f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allB]
  | cons a l ih =>
    simp only [allB, List.mem_cons, forall_eq_or_imp, ← ih]
    cases f a <;> simp
theorem andB {a b : Bool} : (cond a b false) = true ↔ a = true ∧ b = true := by cases a <;> simp

def upto : Nat → List Nat
  | 0 => []
  | k + 1 => k :: upto k
theorem mem_upto {i k} : i ∈ upto k ↔ i < k := by
  induction k with
  | zero => simp [upto]
  | succ k ih => simp only [upto, List.mem_cons, ih]; omega

/-- All `i < k` pass. -/
def below (k : Nat) (f : Nat → Bool) : Bool := allB f (upto k)
theorem below_iff {k f} : below k f = true ↔ ∀ i, i < k → f i = true := by
  simp only [below, allB_iff, mem_upto]

theorem beqN {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-! ## Words as maps of stickers -/

def actW : List Move → Nat → Nat
  | [], p => p
  | m :: w, p => act m (actW w p)

theorem turns_eq (c : Col) (w) : turns c w = fun p => c (actW w p) := by
  induction w generalizing c with
  | nil => rfl
  | cons m w ih => simp only [turns, List.foldl] at *; rw [ih]; rfl

theorem actW_append (u v p) : actW (u ++ v) p = actW u (actW v p) := by
  induction u with
  | nil => rfl
  | cons m u ih => simp [actW, ih]

theorem turns_append (c u v) : turns c (u ++ v) = turns (turns c u) v := by simp [turns]

theorem cw_out {f p} (h : 60 ≤ p) : cw f p = p := by unfold cw; rw [if_pos h]

theorem cw_facts : below 12 (fun f => below 60 fun p =>
    cond (Nat.beq (cw f (cw f (cw f (cw f (cw f p))))) p) (cond (Nat.blt (cw f p) 60)
      (Nat.beq (cw f (mate p)) (mate (cw f p))) false) false) = true := by kernel_eval
theorem mate_facts : below 60 (fun p => cond (Nat.blt (mate p) 60) (Nat.beq (mate (mate (mate p))) p) false) = true := by
  kernel_eval

theorem mate_lt {p} (h : p < 60) : mate p < 60 := by
  have := below_iff.1 mate_facts p h; rw [andB] at this; exact Nat.le_of_ble_eq_true this.1

theorem cw_lt {f p} (hf : f < 12) (h : p < 60) : cw f p < 60 := by
  have := below_iff.1 (below_iff.1 cw_facts f hf) p h
  rw [andB, andB] at this; exact Nat.le_of_ble_eq_true this.2.1
theorem cw_mate {f p} (hf : f < 12) (h : p < 60) : cw f (mate p) = mate (cw f p) := by
  have := below_iff.1 (below_iff.1 cw_facts f hf) p h
  rw [andB, andB] at this; exact beqN.1 this.2.2
theorem cw5 {f p} (hf : f < 12) : cw f (cw f (cw f (cw f (cw f p)))) = p := by
  by_cases h : p < 60
  · have := below_iff.1 (below_iff.1 cw_facts f hf) p h
    rw [andB] at this; exact beqN.1 this.1
  · simp only [cw_out (Nat.le_of_not_lt h)]

theorem act_lt {m p} (hm : m.face < 12) (h : p < 60) : act m p < 60 := by
  unfold act; split
  · exact cw_lt hm (cw_lt hm (cw_lt hm (cw_lt hm h)))
  · exact cw_lt hm h
theorem act_mate {m p} (hm : m.face < 12) (h : p < 60) : act m (mate p) = mate (act m p) := by
  have h1 := cw_lt hm h; have h2 := cw_lt hm h1; have h3 := cw_lt hm h2
  unfold act; split
  · rw [cw_mate hm h, cw_mate hm h1, cw_mate hm h2, cw_mate hm h3]
  · exact cw_mate hm h
theorem act_out {m p} (h : 60 ≤ p) : act m p = p := by
  unfold act; split <;> simp only [cw_out h]

def Move.neg (m : Move) : Move := ⟨m.face, !m.inv⟩
theorem act_neg {m p} (hm : m.face < 12) : act m (act m.neg p) = p := by
  obtain ⟨f, b⟩ := m
  cases b <;> simp only [act, Move.neg, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
    exact cw5 hm
theorem act_neg' {m p} (hm : m.face < 12) : act m.neg (act m p) = p := by
  obtain ⟨f, b⟩ := m
  cases b <;> simp only [act, Move.neg, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
    exact cw5 hm

def negW (w : List Move) : List Move := (w.map Move.neg).reverse

theorem actW_neg {w} (hw : Legal w) (p) : actW w (actW (negW w) p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons m w ih =>
    have ih := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [negW, List.map_cons, List.reverse_cons] at *
    rw [actW_append]; simp only [actW]; rw [ih, act_neg (hw m (List.mem_cons_self _ _))]
theorem actW_neg' {w} (hw : Legal w) (p) : actW (negW w) (actW w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons m w ih =>
    have ih := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    simp only [negW, List.map_cons, List.reverse_cons] at *
    rw [actW_append]; simp only [actW]; rw [act_neg' (hw m (List.mem_cons_self _ _)), ih]
theorem actW_inj {w} (hw : Legal w) {p q} (h : actW w p = actW w q) : p = q := by
  rw [← actW_neg' hw p, h, actW_neg' hw]

theorem legal_neg {w} (h : Legal w) : Legal (negW w) := by
  intro m hm
  simp only [negW, List.mem_reverse, List.mem_map] at hm
  obtain ⟨m', h1, rfl⟩ := hm
  exact h m' h1
theorem legal_append {u v} (hu : Legal u) (hv : Legal v) : Legal (u ++ v) := by
  intro m hm
  rcases List.mem_append.1 hm with h | h
  · exact hu m h
  · exact hv m h
theorem length_neg (w) : (negW w).length = w.length := by simp [negW]

theorem actW_lt {w p} (hw : Legal w) (h : p < 60) : actW w p < 60 := by
  induction w with
  | nil => exact h
  | cons m w ih => exact act_lt (hw m (List.mem_cons_self _ _)) (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
theorem actW_mate {w p} (hw : Legal w) (h : p < 60) : actW w (mate p) = mate (actW w p) := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    have hw' : Legal w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [actW]; rw [ih hw', act_mate (hw m (List.mem_cons_self _ _)) (actW_lt hw' h)]
theorem actW_out {w p} (h : 60 ≤ p) : actW w p = p := by
  induction w with
  | nil => rfl
  | cons m w ih => simp only [actW]; rw [ih, act_out h]

end Kilominx
