import Kilominx.Basic
/-! # Normal forms for turn sequences

Two faces that do not touch commute.  A *layer* gives each of the 12 faces a power `0 .. 4`
so that all faces with a non-zero power commute with each other.  Every turn sequence can be
written as a list of layers, at no extra cost, in which each face used in a layer touches some
face used in the next layer (otherwise it could be moved there). -/
namespace Kilominx

attribute [local irreducible] cw

/-- Faces that share an edge. -/
def touch (f g : Nat) : Bool := (ring f).any (Nat.beq g)

def commB (f g : Nat) : Bool := below 60 fun p => Nat.beq (cw f (cw g p)) (cw g (cw f p))
theorem comm_table : below 12 (fun f => below 12 fun g => cond (touch f g) true (commB f g)) = true := by kernel_eval
theorem touch_symm : below 12 (fun f => below 12 fun g => cond (touch f g) (touch g f) (!touch g f)) = true := by kernel_eval

theorem cw_comm {f g} (hf : f < 12) (hg : g < 12) (h : touch f g = false) (p) : cw f (cw g p) = cw g (cw f p) := by
  by_cases hp : p < 60
  · have := below_iff.1 (below_iff.1 comm_table f hf) g hg
    rw [h] at this
    exact beqN.1 (below_iff.1 this p hp)
  · simp only [cw_out (Nat.le_of_not_lt hp)]

/-- The fifth turns that make up the `i`-th power of a face turn. -/
def power (f : Nat) : Nat → List Move
  | 0 => []
  | 1 => [⟨f, false⟩]
  | 2 => [⟨f, false⟩, ⟨f, false⟩]
  | 3 => [⟨f, true⟩, ⟨f, true⟩]
  | _ => [⟨f, true⟩]
def pcost : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 1

theorem power_length (f i) : (power f i).length = pcost i := by
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- repeated clockwise turns -/
def cwN (f : Nat) : Nat → Nat → Nat
  | 0, p => p
  | i + 1, p => cw f (cwN f i p)
theorem cwN_add (f i j p) : cwN f (i + j) p = cwN f i (cwN f j p) := by
  induction i with
  | zero => simp [cwN]
  | succ i ih => rw [Nat.succ_add]; simp only [cwN, ih]
theorem cwN_five {f} (hf : f < 12) (p) : cwN f 5 p = p := cw5 hf
theorem cwN_mod {f} (hf : f < 12) (i p) : cwN f (i % 5) p = cwN f i p := by
  have : ∀ k r p, cwN f (r + 5 * k) p = cwN f r p := by
    intro k; induction k with
    | zero => intro r p; rfl
    | succ k ih => intro r p; rw [Nat.mul_succ, ← Nat.add_assoc, cwN_add, cwN_five hf, ih]
  conv => rhs; rw [← Nat.mod_add_div i 5]
  exact (this _ _ _).symm
theorem power_eq {f} (hf : f < 12) {i} (hi : i < 5) (p) : actW (power f i) p = cwN f i p := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 4, _ => rfl
  | 3, _ =>
    have h : cwN f 3 p = cwN f 8 p := cwN_mod hf 8 p
    rw [h]; rfl
  | k + 5, h => omega

theorem cw_cwN {f g} (hf : f < 12) (hg : g < 12) (h : touch f g = false) (j p) : cw f (cwN g j p) = cwN g j (cw f p) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cwN]; rw [cw_comm hf hg h, ih]
theorem cwN_comm {f g} (hf : f < 12) (hg : g < 12) (h : touch f g = false) (i j p) :
    cwN f i (cwN g j p) = cwN g j (cwN f i p) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cwN]; rw [ih, cw_cwN hf hg h]

/-! ## Layers -/

/-- A layer: the power of each face. -/
abbrev Layer := Nat → Nat

def faces : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11]
theorem mem_faces {f} : f ∈ faces ↔ f < 12 := by
  simp only [faces, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega

def Valid (A : Layer) : Prop := (∀ f, A f < 5) ∧ ∀ f g, f < 12 → g < 12 → A f ≠ 0 → A g ≠ 0 → touch f g = false

def ev (A : Layer) : List Nat → Nat → Nat
  | [], p => p
  | f :: l, p => cwN f (A f) (ev A l p)
def lcost (A : Layer) : List Nat → Nat
  | [] => 0
  | f :: l => pcost (A f) + lcost A l
/-- number of faces used -/
def used (A : Layer) : List Nat → Nat
  | [] => 0
  | f :: l => (if A f = 0 then 0 else 1) + used A l

def upd (A : Layer) (f i : Nat) : Layer := fun g => if g = f then i else A g

theorem ev_upd_not {A f i l} (h : f ∉ l) (p) : ev (upd A f i) l p = ev A l p := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [ev, ih h.2, upd, if_neg (Ne.symm h.1)]
theorem lcost_upd_not {A f i l} (h : f ∉ l) : lcost (upd A f i) l = lcost A l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [lcost, ih h.2, upd, if_neg (Ne.symm h.1)]
theorem used_upd_not {A f i l} (h : f ∉ l) : used (upd A f i) l = used A l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [used, ih h.2, upd, if_neg (Ne.symm h.1)]

/-- `f` commutes with everything used in `A`. -/
def Free (A : Layer) (f : Nat) : Prop := ∀ g, g < 12 → A g ≠ 0 → touch f g = false

theorem touch_self {f} (hf : f < 12) : touch f f = false := by
  have : below 12 (fun f => !touch f f) = true := by kernel_eval
  simpa using below_iff.1 this f hf

theorem cwN_ev {A f} (hf : f < 12) (h : Free A f) (i) : ∀ l, (∀ g ∈ l, g < 12) → ∀ p, cwN f i (ev A l p) = ev A l (cwN f i p) := by
  intro l
  induction l with
  | nil => intro _ p; rfl
  | cons g l ih =>
    intro hl p
    have ih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hg := hl g (List.mem_cons_self _ _)
    simp only [ev]
    by_cases h0 : A g = 0
    · rw [h0]; exact ih p
    · rw [cwN_comm hf hg (h g hg h0), ih]

/-- Multiplying a layer by a power of a free face changes one entry. -/
theorem ev_upd {A f} (hf : f < 12) (h : Free A f) (i) : ∀ l, (∀ g ∈ l, g < 12) → Nodup l → f ∈ l → ∀ p,
    ev (upd A f ((i + A f) % 5)) l p = cwN f i (ev A l p) := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons g l ih =>
    intro hl hn hm p
    have hl' := fun x hx => hl x (List.mem_cons_of_mem g hx)
    have hg := hl g (List.mem_cons_self _ _)
    by_cases e : g = f
    · subst e
      simp only [ev]
      rw [ev_upd_not hn.1]
      simp only [upd, if_true]
      rw [cwN_mod hf, cwN_add]
    · have hm : f ∈ l := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm e
        · exact h
      simp only [ev]
      rw [ih hl' hn.2 hm]
      simp only [upd, if_neg e]
      by_cases h0 : A g = 0
      · rw [h0]; rfl
      · exact (cwN_comm hf hg (h g hg h0) _ _ _).symm

theorem pcost_add : ∀ i j, i < 5 → j < 5 → pcost ((i + j) % 5) ≤ pcost i + pcost j := by
  intro i j hi hj
  have : below 5 (fun i => below 5 fun j => Nat.ble (pcost ((i + j) % 5)) (pcost i + pcost j)) = true := by decide
  exact Nat.le_of_ble_eq_true (below_iff.1 (below_iff.1 this i hi) j hj)

theorem lcost_upd {A f v} : ∀ l, Nodup l → f ∈ l → lcost (upd A f v) l + pcost (A f) = lcost A l + pcost v := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons g l ih =>
    intro hn hm
    by_cases e : g = f
    · subst e
      simp only [lcost]; rw [lcost_upd_not hn.1]; simp only [upd, if_true]; omega
    · have hm : f ∈ l := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm e
        · exact h
      have := ih hn.2 hm
      simp only [lcost, upd, if_neg e] at *; omega
theorem used_upd {A f v} : ∀ l, Nodup l → f ∈ l →
    used (upd A f v) l + (if A f = 0 then 0 else 1) = used A l + (if v = 0 then 0 else 1) := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons g l ih =>
    intro hn hm
    by_cases e : g = f
    · subst e
      simp only [used]; rw [used_upd_not hn.1]; simp only [upd, if_true]; omega
    · have hm : f ∈ l := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm e
        · exact h
      have := ih hn.2 hm
      simp only [used, upd, if_neg e] at *; omega

theorem faces_nodup : Nodup faces := by simp [faces, Nodup]
theorem faces_lt : ∀ g ∈ faces, g < 12 := fun _ h => mem_faces.1 h

/-! ## Lists of layers -/

def evs : List Layer → Nat → Nat
  | [], p => p
  | A :: W, p => ev A faces (evs W p)
def costs : List Layer → Nat
  | [] => 0
  | A :: W => lcost A faces + costs W
/-- Layers further from the end weigh more. -/
def weight : List Layer → Nat
  | [] => 0
  | A :: W => (used A faces + 1) * (W.length + 1) + weight W

theorem evs_append (U W p) : evs (U ++ W) p = evs U (evs W p) := by
  induction U with
  | nil => rfl
  | cons A U ih => show ev A faces (evs (U ++ W) p) = _; rw [ih]; rfl
theorem costs_append (U W) : costs (U ++ W) = costs U + costs W := by
  induction U with
  | nil => simp [costs]
  | cons A U ih => show lcost A faces + costs (U ++ W) = lcost A faces + costs U + costs W; rw [ih]; omega
/-- Replacing a tail by a lighter, not longer one makes the whole list lighter. -/
theorem weight_append {U W W'} (h : weight W' < weight W) (hl : W'.length ≤ W.length) :
    weight (U ++ W') < weight (U ++ W) := by
  induction U with
  | nil => exact h
  | cons A U ih =>
    show (used A faces + 1) * ((U ++ W').length + 1) + weight (U ++ W') < (used A faces + 1) * ((U ++ W).length + 1) + weight (U ++ W)
    rw [List.length_append, List.length_append]
    have : (used A faces + 1) * (U.length + W'.length + 1) ≤ (used A faces + 1) * (U.length + W.length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

def isUsed (A : Layer) : Bool := faces.any fun f => !Nat.beq (A f) 0
/-- Every face used in `A` touches a face used in `B`. -/
def linked (A B : Layer) : Bool := allB (fun f => cond (Nat.beq (A f) 0) true (faces.any fun g => cond (touch f g) (!Nat.beq (B g) 0) false)) faces

/-- Normal form: no empty layer, and each layer is linked to the next. -/
def Normal : List Layer → Prop
  | [] => True
  | [A] => isUsed A = true
  | A :: B :: W => isUsed A = true ∧ linked A B = true ∧ Normal (B :: W)

theorem ev_unused {A} (h : isUsed A = false) (p) : ev A faces p = p := by
  have h0 : ∀ f ∈ faces, A f = 0 := by
    intro f hf
    apply Classical.byContradiction
    intro hne
    have : isUsed A = true := by
      simp only [isUsed, List.any_eq_true]
      refine ⟨f, hf, ?_⟩
      cases h' : Nat.beq (A f) 0 with
      | false => rfl
      | true => exact absurd (beqN.1 h') hne
    rw [h] at this; cases this
  have : ∀ l, (∀ f ∈ l, f ∈ faces) → ev A l p = p := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons f l ih =>
      intro hl
      simp only [ev]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), h0 f (hl f (List.mem_cons_self _ _))]; rfl
  exact this _ (fun _ h => h)

/-- A list that is not normal can be replaced by a lighter one that costs no more. -/
theorem improve : ∀ W : List Layer, (∀ A ∈ W, Valid A) → ¬ Normal W →
    ∃ W', (∀ A ∈ W', Valid A) ∧ costs W' ≤ costs W ∧ weight W' < weight W ∧ W'.length ≤ W.length ∧ ∀ p, evs W' p = evs W p := by
  intro W
  induction W with
  | nil => intro _ h; exact absurd trivial h
  | cons A W ih =>
    intro hv hn
    by_cases hu : isUsed A = true
    · cases W with
      | nil => exact absurd hu hn
      | cons B W =>
        by_cases hl : linked A B = true
        · -- the fault is further on
          have hn' : ¬ Normal (B :: W) := fun h => hn ⟨hu, hl, h⟩
          obtain ⟨W', h1, h2, h3, h4, h5⟩ := ih (fun X hX => hv X (List.mem_cons_of_mem _ hX)) hn'
          refine ⟨A :: W', ?_, ?_, ?_, ?_, ?_⟩
          · intro X hX
            rcases List.mem_cons.1 hX with rfl | hX
            · exact hv _ (List.mem_cons_self _ _)
            · exact h1 X hX
          · simp only [costs] at *; omega
          · exact weight_append (U := [A]) h3 h4
          · simp only [List.length_cons] at *; omega
          · intro p; simp only [evs, h5]
        · -- some face of `A` can move into `B`
          have hf : ∃ f, f < 12 ∧ A f ≠ 0 ∧ Free B f := by
            apply Classical.byContradiction
            intro hno
            apply hl
            simp only [linked, allB_iff]
            intro f hf
            cases h0 : Nat.beq (A f) 0 with
            | true => rfl
            | false =>
              have hA : A f ≠ 0 := fun e => by rw [e] at h0; cases h0
              apply Classical.byContradiction
              intro hany
              apply hno
              refine ⟨f, mem_faces.1 hf, hA, ?_⟩
              intro g hg hB
              cases ht : touch f g with
              | false => rfl
              | true =>
                exfalso; apply hany
                simp only [cond_false, List.any_eq_true]
                refine ⟨g, mem_faces.2 hg, ?_⟩
                rw [ht, cond_true]
                cases h' : Nat.beq (B g) 0 with
                | false => rfl
                | true => exact absurd (beqN.1 h') hB
          obtain ⟨f, hf, hA, hB⟩ := hf
          have vA := hv A (List.mem_cons_self _ _)
          have vB := hv B (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          have hfm := mem_faces.2 hf
          have fA : Free A f := fun g hg h => vA.2 f g hf hg hA h
          refine ⟨upd A f 0 :: upd B f ((A f + B f) % 5) :: W, ?_, ?_, ?_, ?_, ?_⟩
          · intro X hX
            simp only [List.mem_cons] at hX
            rcases hX with rfl | rfl | hX
            · refine ⟨fun g => ?_, fun g k hg hk h1 h2 => ?_⟩
              · unfold upd; split
                · omega
                · exact vA.1 g
              · unfold upd at h1 h2
                split at h1
                · exact absurd rfl h1
                · split at h2
                  · exact absurd rfl h2
                  · exact vA.2 g k hg hk h1 h2
            · refine ⟨fun g => ?_, fun g k hg hk h1 h2 => ?_⟩
              · unfold upd; split
                · exact Nat.mod_lt _ (by decide)
                · exact vB.1 g
              · unfold upd at h1 h2
                have sy : touch g f = false ↔ touch f g = false := by
                  have := below_iff.1 (below_iff.1 touch_symm f hf) g hg
                  revert this; cases touch f g <;> cases touch g f <;> simp
                split at h1
                · next e =>
                  subst e
                  split at h2
                  · next e => subst e; exact touch_self hg
                  · exact hB k hk h2
                · split at h2
                  · next e => subst e; exact sy.2 (hB g hg h1)
                  · exact vB.2 g k hg hk h1 h2
            · exact hv X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX))
          · have c1 := lcost_upd (A := A) (f := f) (v := 0) faces faces_nodup hfm
            have c2 := lcost_upd (A := B) (f := f) (v := (A f + B f) % 5) faces faces_nodup hfm
            have c3 := pcost_add (A f) (B f) (vA.1 f) (vB.1 f)
            have : pcost 0 = 0 := rfl
            simp only [costs]; omega
          · have u1 := used_upd (A := A) (f := f) (v := 0) faces faces_nodup hfm
            have u2 := used_upd (A := B) (f := f) (v := (A f + B f) % 5) faces faces_nodup hfm
            rw [if_neg hA, if_pos rfl] at u1
            have u3 : used (upd B f ((A f + B f) % 5)) faces ≤ used B faces + 1 := by
              split at u2 <;> split at u2 <;> omega
            simp only [weight, List.length_cons]
            have m1 : (used A faces + 1) * (W.length + 1 + 1) = (used (upd A f 0) faces + 1) * (W.length + 1 + 1) + (W.length + 1 + 1) := by
              rw [show used A faces + 1 = (used (upd A f 0) faces + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have m2 : (used (upd B f ((A f + B f) % 5)) faces + 1) * (W.length + 1) ≤ (used B faces + 1) * (W.length + 1) + (W.length + 1) := by
              have := Nat.mul_le_mul_right (W.length + 1) (Nat.succ_le_succ u3)
              refine Nat.le_trans this ?_
              show (used B faces + 1 + 1) * (W.length + 1) ≤ _
              rw [Nat.add_mul (used B faces + 1) 1, Nat.one_mul]; exact Nat.le_refl _
            omega
          · exact Nat.le_refl _
          · intro p
            simp only [evs]
            rw [ev_upd hf hB (A f) faces faces_lt faces_nodup hfm]
            -- pull `f` out of `A` on the right
            have e0 : ∀ q, ev A faces q = ev (upd A f 0) faces (cwN f (A f) q) := by
              intro q
              have hF0 : Free (upd A f 0) f := by
                intro g hg h
                unfold upd at h; split at h
                · exact absurd rfl h
                · exact fA g hg h
              rw [← cwN_ev hf hF0 _ faces faces_lt]
              have := ev_upd hf hF0 (A f) faces faces_lt faces_nodup hfm q
              rw [← this]
              congr 1
              funext g
              unfold upd
              by_cases hg : g = f
              · subst hg; simp only [if_true, Nat.add_zero]; exact (Nat.mod_eq_of_lt (vA.1 g)).symm
              · simp only [if_neg hg]
            rw [e0]
    · -- `A` is empty
      have hu : isUsed A = false := by cases h : isUsed A <;> simp_all
      refine ⟨W, fun X hX => hv X (List.mem_cons_of_mem _ hX), ?_, ?_, ?_, ?_⟩
      · simp only [costs]; omega
      · simp only [weight]
        have : 1 ≤ (used A faces + 1) * (W.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      · simp only [List.length_cons]; omega
      · intro p; simp only [evs]; exact (ev_unused hu _).symm

theorem normalize : ∀ (k : Nat) (W : List Layer), weight W ≤ k → (∀ A ∈ W, Valid A) →
    ∃ W', (∀ A ∈ W', Valid A) ∧ Normal W' ∧ costs W' ≤ costs W ∧ ∀ p, evs W' p = evs W p := by
  intro k
  induction k with
  | zero =>
    intro W hk hv
    by_cases hn : Normal W
    · exact ⟨W, hv, hn, Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨W', _, _, h3, _⟩ := improve W hv hn; omega
  | succ k ih =>
    intro W hk hv
    by_cases hn : Normal W
    · exact ⟨W, hv, hn, Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨W', h1, h2, h3, _, h5⟩ := improve W hv hn
      obtain ⟨W'', g1, g2, g3, g4⟩ := ih W' (by omega) h1
      exact ⟨W'', g1, g2, Nat.le_trans g3 h2, fun p => (g4 p).trans (h5 p)⟩

/-- Every sequence of `d` fifth turns has a normal form of cost at most `d`. -/
theorem normal_form (w : List Move) (hw : Legal w) :
    ∃ W, (∀ A ∈ W, Valid A) ∧ Normal W ∧ costs W ≤ w.length ∧ ∀ p, evs W p = actW w p := by
  have raw : ∃ W, (∀ A ∈ W, Valid A) ∧ costs W ≤ w.length ∧ ∀ p, evs W p = actW w p := by
    induction w with
    | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil _), Nat.le_refl _, fun _ => rfl⟩
    | cons m w ih =>
      obtain ⟨W, h1, h2, h3⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have hm : m.face < 12 := hw m (List.mem_cons_self _ _)
      have hfm := mem_faces.2 hm
      let i := if m.inv then 4 else 1
      have hi : i < 5 := by show (if m.inv then 4 else 1) < 5; cases m.inv <;> decide
      let Z : Layer := fun _ => 0
      have hZ : Free Z m.face := fun g _ h => absurd rfl h
      refine ⟨upd Z m.face ((i + 0) % 5) :: W, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.1 hX with rfl | hX
        · refine ⟨fun g => ?_, fun g k hg hk a b => ?_⟩
          · unfold upd; split
            · exact Nat.mod_lt _ (by decide)
            · show 0 < 5; decide
          · unfold upd at a b
            split at a
            · next e1 =>
              split at b
              · next e2 => rw [e1, e2]; exact touch_self hm
              · exact absurd rfl b
            · exact absurd rfl a
        · exact h1 X hX
      · have := lcost_upd (A := Z) (f := m.face) (v := (i + 0) % 5) faces faces_nodup hfm
        have z : lcost Z faces = 0 := rfl
        have c : pcost ((i + 0) % 5) = 1 := by
          show pcost (((if m.inv then 4 else 1) + 0) % 5) = 1; cases m.inv <;> rfl
        have z' : pcost (Z m.face) = 0 := rfl
        simp only [costs, List.length_cons]; omega
      · intro p
        simp only [evs, actW, h3]
        have := ev_upd hm hZ i faces faces_lt faces_nodup hfm (actW w p)
        have z : ∀ q, ev Z faces q = q := fun q => rfl
        rw [z] at this
        refine Eq.trans this ?_
        obtain ⟨f, b⟩ := m
        cases b <;> rfl
  obtain ⟨W, h1, h2, h3⟩ := raw
  obtain ⟨W', g1, g2, g3, g4⟩ := normalize _ W (Nat.le_refl _) h1
  exact ⟨W', g1, g2, Nat.le_trans g3 h2, fun p => (g4 p).trans (h3 p)⟩

end Kilominx
