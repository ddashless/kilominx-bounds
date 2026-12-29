import Kilominx.Basic
import Kilominx.Data
/-! # The positions of one class -/
namespace Kilominx

/-! ## Positions in the class -/

def mvOf (k : Nat) : Move := ⟨k / 2, Nat.beq (k % 2) 1⟩
def wd (l : List Nat) : List Move := l.map mvOf

/-- The same action, read from the table `moves`. -/
def actF (k p : Nat) : Nat := (moves.getD k 0 / 64 ^ p) % 64
def evalF : List Nat → Nat → Nat
  | [], p => p
  | k :: l, p => actF k (evalF l p)

theorem moves_ok : below 24 (fun k => cond (Nat.blt (mvOf k).face 12)
    (below 60 fun p => Nat.beq (actF k p) (act (mvOf k) p)) false) = true := by kernel_eval
theorem moves_facts {k} (hk : k < 24) : (mvOf k).face < 12 ∧ ∀ p, p < 60 → actF k p = act (mvOf k) p := by
  have := below_iff.1 moves_ok k hk
  rw [andB, below_iff] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, fun p hp => beqN.1 (this.2 p hp)⟩

def codesB (l : List Nat) : Bool := allB (fun k => Nat.blt k 24) l
theorem codes_legal {l} (h : codesB l = true) : Legal (wd l) := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
  exact (moves_facts (Nat.le_of_ble_eq_true (allB_iff.1 h k hk))).1
theorem evalF_eq {l} (h : codesB l = true) {p} (hp : p < 60) : evalF l p = actW (wd l) p := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have h1 := allB_iff.1 h
    have h2 : codesB l = true := allB_iff.2 fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    show actF k (evalF l p) = act (mvOf k) (actW (wd l) p)
    rw [ih h2, (moves_facts (Nat.le_of_ble_eq_true (h1 k (List.mem_cons_self _ _)))).2 _ (actW_lt (codes_legal h2) hp)]

def memN (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => cond (Nat.beq a b) true (memN a l)
theorem memN_iff {a l} : memN a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons b l ih =>
    simp only [memN, List.mem_cons, ← ih, ← beqN (a := a) (b := b)]
    cases Nat.beq a b <;> simp
def nodupN : List Nat → Bool
  | [] => true
  | p :: l => cond (memN p l) false (nodupN l)
theorem nodupN_iff {l} : nodupN l = true ↔ Nodup l := by
  induction l with
  | nil => simp [nodupN, Nodup]
  | cons p l ih =>
    simp only [nodupN, Nodup, ← ih, ← memN_iff]
    cases memN p l <;> simp

abbrev Levels := List (Nat × List (List Move))

def chain : Levels → List (List Move)
  | [] => [[]]
  | (_, W) :: r => W.bind fun u => (chain r).map (u ++ ·)
def chainSize : Levels → Nat
  | [] => 1
  | (_, W) :: r => W.length * chainSize r

/-- Each level moves its own place to different stickers and leaves earlier places alone. -/
def ChainOK : List Nat → Levels → Prop
  | _, [] => True
  | done, (s, W) :: r => (∀ u ∈ W, Legal u ∧ ∀ p ∈ done, actW u p = p) ∧
      Nodup (W.map fun u => actW u s) ∧ ChainOK (s :: done) r

abbrev Codes := List (Nat × List (Nat × List Nat))
def toLevels (L : Codes) : Levels := L.map fun l => (l.1, l.2.map fun u => wd u.2)

def chainB : List Nat → Codes → Bool
  | _, [] => true
  | done, (s, W) :: r =>
    cond (Nat.blt s 60) (cond (allB (fun u => cond (codesB u.2) (cond (Nat.beq (evalF u.2 s) u.1)
      (allB (fun p => Nat.beq (evalF u.2 p) p) done) false) false) W)
      (cond (nodupN (W.map Prod.fst)) (chainB (s :: done) r) false) false) false

theorem chainB_ok : ∀ {L done}, (∀ p ∈ done, p < 60) → chainB done L = true → ChainOK done (toLevels L) := by
  intro L
  induction L with
  | nil => intro _ _ _; trivial
  | cons a r ih =>
    obtain ⟨s, W⟩ := a
    intro done hd h
    simp only [chainB, andB, allB_iff, beqN, nodupN_iff] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have h0 : s < 60 := Nat.le_of_ble_eq_true h0
    refine ⟨?_, ?_, ih ?_ h3⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨c1, _, c3⟩ := h1 u hu
      exact ⟨codes_legal c1, fun p hp => by rw [← evalF_eq c1 (hd p hp)]; exact c3 p hp⟩
    · have : (W.map fun u => wd u.2).map (fun u => actW u s) = W.map Prod.fst := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        obtain ⟨c1, c2, _⟩ := h1 u hu
        show actW (wd u.2) s = u.1
        rw [← evalF_eq c1 h0, c2]
      show Nodup ((W.map fun u => wd u.2).map (fun u => actW u s))
      rw [this]; exact h2
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h0
      · exact hd p hp

theorem chain_length (L) : (chain L).length = chainSize L := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨s, W⟩ := a
    simp only [chain, chainSize]
    rw [length_bind_const _ (chainSize r) (fun u _ => by rw [List.length_map, ih])]

theorem chain_facts {L done} (h : ChainOK done L) : ∀ w ∈ chain L, Legal w ∧ ∀ p ∈ done, actW w p = p := by
  induction L generalizing done with
  | nil =>
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun m hm => absurd hm (List.not_mem_nil _), fun _ _ => rfl⟩
  | cons a r ih =>
    obtain ⟨s, W⟩ := a
    intro w hw
    obtain ⟨u, hu, hw⟩ := List.mem_bind.1 hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i1, i2⟩ := ih h.2.2 v hv
    refine ⟨legal_append (h.1 u hu).1 i1, fun p hp => ?_⟩
    rw [actW_append, i2 p (List.mem_cons_of_mem _ hp)]; exact (h.1 u hu).2 p hp

theorem map_inj {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) : ∀ l r : List α, l.map f = r.map f → l = r := by
  intro l
  induction l with
  | nil => intro r h; cases r with
    | nil => rfl
    | cons => cases h
  | cons a l ih => intro r h; cases r with
    | nil => cases h
    | cons b r =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a b h.1, ih r h.2]

theorem map_bind {α β γ} (f : α → List β) (g : β → γ) (l : List α) :
    (l.bind f).map g = l.bind (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.bind_cons, List.map_append, ih]

theorem chain_nodup {L done} (h : ChainOK done L) :
    Nodup ((chain L).map fun w => (L.map Prod.fst).map (actW w)) := by
  induction L generalizing done with
  | nil => exact ⟨List.not_mem_nil _, trivial⟩
  | cons a r ih =>
    obtain ⟨s, W⟩ := a
    obtain ⟨h1, h2, h3⟩ := h
    have ih := ih h3
    simp only [chain]
    rw [map_bind]
    refine nodup_bind (fun l => l.headD 0) (fun u => actW u s) _ ?_ h2 ?_
    · intro u _ l hl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      show actW (u ++ v) s = _
      rw [actW_append, (chain_facts h3 v hv).2 s (List.mem_cons_self _ _)]
    · intro u hu
      rw [List.map_map]
      refine nodup_map ?_ (nodup_of_map _ ih)
      intro v hv v' hv' e
      refine inj_of_nodup_map ih v hv v' hv' ?_
      simp only [Function.comp, List.map_cons, List.cons.injEq] at e
      apply map_inj (f := actW u) (fun a b => actW_inj (h1 u hu).1)
      have : ∀ (v) (l : List Nat), (l.map (actW v)).map (actW u) = l.map (actW (u ++ v)) := by
        intro v l; rw [List.map_map]
        exact List.map_congr_left (fun p _ => (actW_append u v p).symm)
      rw [this, this]; exact e.2

def eqB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: r => cond (Nat.beq a b) (eqB l r) false
  | _, _ => false
theorem eqB_iff : ∀ {l r : List Nat}, eqB l r = true ↔ l = r := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [eqB]
  | cons a l ih => intro r; cases r with
    | nil => simp [eqB]
    | cons b r => simp only [eqB, andB, beqN, ih, List.cons.injEq]

def theLevels : Levels := toLevels levels

theorem places_ok : allB (fun s => Nat.blt s 60) (slots ++ theLevels.map Prod.fst) = true := by kernel_eval
theorem levels_table : chainB slots levels = true := by kernel_eval
theorem levels_ok : ChainOK slots theLevels := chainB_ok (fun p hp =>
  Nat.le_of_ble_eq_true (allB_iff.1 places_ok p (List.mem_append_left _ hp))) levels_table
/-- The class has `15! / 2 * 3^14` positions. -/
def classSize : Nat := 3127282982119296000
theorem size_ok : Nat.beq (chainSize theLevels) classSize = true := by kernel_eval
theorem setup_ok : cond (codesB setup) (eqB (slots.map (evalF setup)) target) false = true := by kernel_eval

end Kilominx
