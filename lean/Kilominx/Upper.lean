import Kilominx.Layers
/-! # At most 26 face turns: how the two stages fit together

Here any turn of one face counts as one move.  The two stage results are hypotheses, because they come from
large searches.  Lean checks that they fit together, including the change of view between face pairs. -/
namespace Kilominx

/-- A face turn: a face and an amount from 1 to 4 fifths. -/
abbrev FTurn := Nat × Nat
def LegalF (w : List FTurn) : Prop := ∀ m ∈ w, m.1 < 12 ∧ 1 ≤ m.2 ∧ m.2 < 5
/-- The same turns, written as fifth turns. -/
def fifths (w : List FTurn) : List Move := w.bind fun m => power m.1 m.2

/-- Every position can be solved in at most `n` face turns. -/
def FaceTurnsAtMost (n : Nat) : Prop :=
  ∀ g, Legal g → ∃ w, LegalF w ∧ w.length ≤ n ∧ Solved (turns (turns std g) (fifths w))

/-- A rotation of the whole puzzle: it keeps stickers of a face together, in order, and corner pieces whole. -/
structure Rotation where
  r : Nat → Nat
  s : Nat → Nat
  r_lt : ∀ p, p < 60 → r p < 60
  s_lt : ∀ p, p < 60 → s p < 60
  rs : ∀ p, p < 60 → r (s p) = p
  sr : ∀ p, p < 60 → s (r p) = p
  r_rot : ∀ p, p < 60 → r (rot p) = rot (r p)
  r_mate : ∀ p, p < 60 → r (mate p) = mate (r p)

theorem rot_lt {p} (h : p < 60) : rot p < 60 := by unfold rot; omega
theorem rot_face (p) : rot p / 5 = p / 5 := by unfold rot; omega

namespace Rotation

def inv (R : Rotation) : Rotation where
  r := R.s
  s := R.r
  r_lt := R.s_lt
  s_lt := R.r_lt
  rs := R.sr
  sr := R.rs
  r_rot := fun p h => by
    have e := R.r_rot (R.s p) (R.s_lt p h)
    rw [R.rs p h] at e; rw [← e, R.sr _ (rot_lt (R.s_lt p h))]
  r_mate := fun p h => by
    have e := R.r_mate (R.s p) (R.s_lt p h)
    rw [R.rs p h] at e; rw [← e, R.sr _ (mate_lt (R.s_lt p h))]

def comp (R S : Rotation) : Rotation where
  r := fun p => R.r (S.r p)
  s := fun p => S.s (R.s p)
  r_lt := fun p h => R.r_lt _ (S.r_lt p h)
  s_lt := fun p h => S.s_lt _ (R.s_lt p h)
  rs := fun p h => by simp only; rw [S.rs _ (R.s_lt p h), R.rs p h]
  sr := fun p h => by simp only; rw [R.sr _ (S.r_lt p h), S.sr p h]
  r_rot := fun p h => by simp only; rw [S.r_rot p h, R.r_rot _ (S.r_lt p h)]
  r_mate := fun p h => by simp only; rw [S.r_mate p h, R.r_mate _ (S.r_lt p h)]

/-- Where a face goes. -/
def face (R : Rotation) (f : Nat) : Nat := R.r (5 * f) / 5

theorem face_eq (R : Rotation) {p} (h : p < 60) : R.r p / 5 = R.face (p / 5) := by
  have h0 : 5 * (p / 5) < 60 := by omega
  have st : ∀ q, q < 60 → R.r (rot q) / 5 = R.r q / 5 := fun q hq => by rw [R.r_rot q hq, rot_face]
  have a1 := rot_lt h0
  have a2 := rot_lt a1
  have a3 := rot_lt a2
  have : p = 5 * (p / 5) ∨ p = rot (5 * (p / 5)) ∨ p = rot (rot (5 * (p / 5))) ∨
      p = rot (rot (rot (5 * (p / 5)))) ∨ p = rot (rot (rot (rot (5 * (p / 5))))) := by
    have r1 : rot (5 * (p / 5)) = 5 * (p / 5) + 1 := by unfold rot; omega
    have r2 : rot (5 * (p / 5) + 1) = 5 * (p / 5) + 2 := by unfold rot; omega
    have r3 : rot (5 * (p / 5) + 2) = 5 * (p / 5) + 3 := by unfold rot; omega
    have r4 : rot (5 * (p / 5) + 3) = 5 * (p / 5) + 4 := by unfold rot; omega
    rw [r1, r2, r3, r4]; omega
  unfold face
  generalize 5 * (p / 5) = q at *
  rcases this with e | e | e | e | e <;> rw [e]
  · exact st _ h0
  · rw [st _ a1, st _ h0]
  · rw [st _ a2, st _ a1, st _ h0]
  · rw [st _ a3, st _ a2, st _ a1, st _ h0]

theorem face_lt (R : Rotation) {f} (h : f < 12) : R.face f < 12 := by
  have := R.r_lt (5 * f) (by omega); unfold face; omega
theorem face_inv (R : Rotation) {f} (h : f < 12) : R.face (R.inv.face f) = f := by
  have h5 : 5 * f < 60 := by omega
  have e := R.face_eq (R.s_lt _ h5)
  rw [R.rs _ h5] at e
  show R.face (R.s (5 * f) / 5) = f
  rw [← e]; omega
theorem face_iff (R : Rotation) {p f} (h : p < 60) (hf : f < 12) : R.r p / 5 = R.face f ↔ p / 5 = f := by
  rw [R.face_eq h]
  constructor
  · intro e
    have := congrArg R.inv.face e
    have k : ∀ g, g < 12 → R.inv.face (R.face g) = g := fun g hg => R.inv.face_inv hg
    rwa [k _ (by omega), k _ hf] at this
  · intro e; rw [e]

/-- Turning a face and rotating the puzzle. -/
theorem cw_eq (R : Rotation) {f p} (hf : f < 12) (h : p < 60) : cw (R.face f) (R.r p) = R.r (cw f p) := by
  have m1 := mate_lt h
  have m2 := mate_lt m1
  unfold cw
  rw [if_neg (Nat.not_le.2 (R.r_lt p h)), if_neg (Nat.not_le.2 h), ← R.r_mate p h, ← R.r_mate _ m1]
  simp only [R.face_iff h hf, R.face_iff m1 hf, R.face_iff m2 hf]
  split
  · rw [R.r_rot p h]
  split
  · rw [← R.r_rot _ m1, ← R.r_mate _ (rot_lt m1), ← R.r_mate _ (mate_lt (rot_lt m1))]
  split
  · rw [← R.r_rot _ m2, ← R.r_mate _ (rot_lt m2)]
  · rfl

def move (R : Rotation) (m : Move) : Move := ⟨R.face m.face, m.inv⟩
theorem act_eq (R : Rotation) {m : Move} {p} (hm : m.face < 12) (h : p < 60) : act (R.move m) (R.r p) = R.r (act m p) := by
  have c1 := cw_lt hm h
  have c2 := cw_lt hm c1
  have c3 := cw_lt hm c2
  unfold act move
  simp only
  split
  · rw [R.cw_eq hm h, R.cw_eq hm c1, R.cw_eq hm c2, R.cw_eq hm c3]
  · exact R.cw_eq hm h
theorem actW_eq (R : Rotation) {w : List Move} (hw : Legal w) {p} (h : p < 60) : actW (w.map R.move) (R.r p) = R.r (actW w p) := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    have h2 : Legal w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    show act (R.move m) (actW (w.map R.move) (R.r p)) = _
    rw [ih h2, R.act_eq (hw m (List.mem_cons_self _ _)) (Kilominx.actW_lt h2 h)]; rfl
theorem map_legal (R : Rotation) {w} (hw : Legal w) : Legal (w.map R.move) := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
  exact R.face_lt (hw k hk)
theorem map_inv (R : Rotation) {w} (hw : Legal w) : (w.map R.inv.move).map R.move = w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    simp only [List.map_cons]
    rw [ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    congr 1
    show (⟨R.face (R.inv.face m.face), m.inv⟩ : Move) = m
    rw [R.face_inv (hw m (List.mem_cons_self _ _))]

end Rotation

theorem power_legal {f i} (hf : f < 12) : Legal (power f i) := by
  intro m hm
  match i with
  | 0 => cases hm
  | 1 | 2 | 3 | _ + 4 =>
    simp only [power, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    first | (subst hm; exact hf) | (rcases hm with rfl | rfl <;> exact hf)
theorem fifths_legal {w} (h : LegalF w) : Legal (fifths w) := by
  intro m hm
  obtain ⟨k, hk, hm⟩ := List.mem_bind.1 hm
  exact power_legal (h k hk).1 m hm
theorem fifths_append (u v) : fifths (u ++ v) = fifths u ++ fifths v := by simp [fifths, List.append_bind]
theorem power_map (R : Rotation) (f i) : (power f i).map R.move = power (R.face f) i := by
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl
theorem fifths_map (R : Rotation) (w : List FTurn) : fifths (w.map fun m => (R.face m.1, m.2)) = (fifths w).map R.move := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    show power (R.face m.1) m.2 ++ fifths (w.map _) = (power m.1 m.2 ++ fifths w).map R.move
    rw [List.map_append, power_map, ih]

/-- The sticker sits on one of the 8 corner pieces that touch face 0 or face 1. -/
def Held (p : Nat) : Prop := p / 5 ≤ 1 ∨ mate p / 5 ≤ 1 ∨ mate (mate p) / 5 ≤ 1

/-- The 8 corners of faces 0 and 1 are solved relative to each other. -/
def HeldSolved (g : List Move) : Prop := ∃ S : Rotation, ∀ p, p < 60 → Held p → actW g p = S.r p

/-- What the stage A search reports: some pair of adjacent faces (faces 0 and 1 moved by a rotation `R`)
can have its 8 corners solved in at most `a` face turns. -/
def StageA (a : Nat) : Prop := ∀ g, Legal g → ∃ w, LegalF w ∧ w.length ≤ a ∧
  ∃ R S : Rotation, ∀ p, p < 60 → Held p → actW (g ++ fifths w) (R.r p) = S.r p

/-- What the stage B search reports, for the one pair of faces 0 and 1. -/
def StageB (b : Nat) : Prop := ∀ g, Legal g → HeldSolved g →
  ∃ w, LegalF w ∧ w.length ≤ b ∧ Solved (turns std (g ++ fifths w))

/-- **The two stages add up**, although stage A may end with any of the 30 face pairs. -/
theorem stages_add {a b : Nat} (hA : StageA a) (hB : StageB b) : FaceTurnsAtMost (a + b) := by
  intro g hg
  obtain ⟨w1, l1, n1, R, S, h1⟩ := hA g hg
  have hx := legal_append hg (fifths_legal l1)
  have hu := R.inv.map_legal hx
  have e : ∀ p, p < 60 → actW ((g ++ fifths w1).map R.inv.move) p = R.s (actW (g ++ fifths w1) (R.r p)) := by
    intro p hp
    have := R.inv.actW_eq hx (R.r_lt p hp)
    have e2 : R.inv.r (R.r p) = p := R.sr p hp
    rw [e2] at this; exact this
  obtain ⟨w2, l2, n2, h2⟩ := hB _ hu ⟨R.inv.comp S, fun p hp hh => by rw [e p hp, h1 p hp hh]; rfl⟩
  have l3 : LegalF (w2.map fun m => (R.face m.1, m.2)) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    exact ⟨R.face_lt (l2 k hk).1, (l2 k hk).2⟩
  refine ⟨w1 ++ w2.map fun m => (R.face m.1, m.2), ?_, by rw [List.length_append, List.length_map]; omega, ?_⟩
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact l1 m hm
    · exact l3 m hm
  · have hy := legal_append hu (fifths_legal l2)
    have ew : g ++ fifths (w1 ++ w2.map fun m => (R.face m.1, m.2)) =
        ((g ++ fifths w1).map R.inv.move ++ fifths w2).map R.move := by
      rw [List.map_append, R.map_inv hx, fifths_append, fifths_map, List.append_assoc]
    rw [← turns_append, ew]
    generalize (g ++ fifths w1).map R.inv.move ++ fifths w2 = y at h2 hy
    intro p q hp hq hpq
    have key : ∀ p, p < 60 → turns std (y.map R.move) p = R.face (turns std y (R.s p)) := by
      intro p hp
      have := R.actW_eq hy (R.s_lt p hp)
      rw [R.rs p hp] at this
      rw [turns_eq, turns_eq]
      show actW (y.map R.move) p / 5 = R.face (actW y (R.s p) / 5)
      rw [this, R.face_eq (actW_lt hy (R.s_lt p hp))]
    rw [key p hp, key q hq]
    congr 1
    exact h2 _ _ (R.s_lt p hp) (R.s_lt q hq) (by
      have a1 := R.inv.face_eq hp
      have a2 := R.inv.face_eq hq
      rw [hpq] at a1; exact a1.trans a2.symm)

/-- **Conditional result.**  The two hypotheses are what our searches report.  Lean does **not** check them. -/
theorem at_most_26 (stageA : StageA 10) (stageB : StageB 16) : FaceTurnsAtMost 26 := stages_add stageA stageB

end Kilominx
