import Kilominx.SpinTables
/-! # Solved means solved up to rotating the puzzle -/
namespace Kilominx

attribute [local irreducible] mate spin faceKnown forced start0 spins

/-- A solved position is the solved puzzle, rotated. -/
theorem solved_spin {w} (hw : Legal w) (hs : Solved (turns std w)) :
    ∃ s, s < 60 ∧ turns std w = fun p => std (spin s p) := by
  generalize hc : turns std w = c at hs
  have hlab : ∀ p, p < 60 → ∃ t, t < 60 ∧ lab c p = lab std t := fun p hp =>
    ⟨_, actW_lt hw hp, by rw [← hc, lab_turns hw hp]⟩
  have hlt : ∀ p, p < 60 → c p < 12 := by
    intro p hp
    have := actW_lt hw hp
    rw [← hc, turns_eq]; show actW w p / 5 < 12; omega
  obtain ⟨r, hr, er⟩ := hlab 0 (by decide)
  obtain ⟨s, hs60, es⟩ := List.any_eq_true.1 (below_iff.1 spin_mate_table r hr)
  have hs60 := mem_upto.1 hs60
  have es := beqN.1 es
  refine ⟨s, hs60, ?_⟩
  -- colour of a whole face
  let Known (f : Nat) : Prop := ∀ p, p < 60 → p / 5 = f → c p = spin s p / 5
  have rotAll : ∀ q, q < 60 → c q = spin s q / 5 → Known (q / 5) := by
    intro q hq hcq p hp hpq
    rw [hs p q hp hq hpq, hcq]
    exact spin_face hs60 hq hp hpq.symm
  have dec : ∀ a b e a' b' e' : Nat, a < 12 → b < 12 → a' < 12 → b' < 12 →
      a + 12 * b + 144 * e = a' + 12 * b' + 144 * e' → a = a' ∧ b = b' ∧ e = e' := by
    intro a b e a' b' e' _ _ _ _ _; omega
  have m1 := mate_lt m0
  have f0 := spin_facts (p := 0) hs60 (by decide)
  have f1 := spin_facts hs60 m0
  have f2 := spin_facts hs60 m1
  have start : c 0 = spin s 0 / 5 ∧ c (mate 0) = spin s (mate 0) / 5 ∧ c (mate (mate 0)) = spin s (mate (mate 0)) / 5 := by
    have e : lab c 0 = lab std (spin s 0) := by rw [es]; exact er
    simp only [lab, std] at e
    rw [f1.2.1, f0.2.1]
    have g0 := f0.1; have g1 := mate_lt g0
    exact dec _ _ _ _ _ _ (hlt _ (by decide)) (hlt _ m0) (by omega) (by omega) e
  have grow : ∀ l known, (∀ q ∈ l, q ∈ forced ∧ q < 60) → (∀ f ∈ known, Known f) → ∀ f ∈ faceKnown known l, Known f := by
    intro l
    induction l with
    | nil => intro known _ h; rw [faceKnown_nil]; exact h
    | cons q l ih =>
      intro known hl hk
      obtain ⟨hq, hq60⟩ := hl q (List.mem_cons_self _ _)
      rw [faceKnown_cons]
      cases h1 : known.any (Nat.beq (q / 5)) with
      | false => exact hk
      | true =>
        cases h2 : known.any (Nat.beq (mate q / 5)) with
        | false => exact hk
        | true =>
          simp only [cond_true]
          obtain ⟨x, hx, ex⟩ := List.any_eq_true.1 h1
          obtain ⟨y, hy, ey⟩ := List.any_eq_true.1 h2
          have ex := beqN.1 ex; have ey := beqN.1 ey
          have k1 := hk x hx q hq60 ex
          have mq := mate_lt hq60
          have k2 := hk y hy (mate q) mq ey
          have mmq := mate_lt mq
          have k3 : c (mate (mate q)) = spin s (mate (mate q)) / 5 := by
            obtain ⟨t, ht, et⟩ := hlab q hq60
            have fq := spin_facts hs60 hq60
            have fm := spin_facts hs60 mq
            have e := third fq.1 (hlt _ mmq) ht (y := c (mate (mate q))) (by
              rw [← et, ← fq.2.1, ← k1, ← k2]; unfold lab; rfl)
            rw [e, fm.2.1, fq.2.1]
          refine ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ?_
          intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact rotAll _ mmq k3
          · exact hk f hf
  have base : ∀ f ∈ start0, Known f := by
    intro f hf
    rcases start0_iff hf with h | h | h
    · rw [h]; exact rotAll 0 (by decide) start.1
    · rw [h]; exact rotAll _ m0 start.2.1
    · rw [h]; exact rotAll _ m1 start.2.2
  have all := grow forced start0
    (fun q hq => ⟨hq, Nat.le_of_ble_eq_true (allB_iff.1 forced_lt q hq)⟩) base
  funext p
  by_cases hp : p < 60
  · obtain ⟨f, hf, ef⟩ := List.any_eq_true.1 (below_iff.1 forced_all' (p / 5) (by omega))
    exact all f hf p hp (beqN.1 ef)
  · have hp := Nat.le_of_not_lt hp
    rw [spin_out hp, ← hc, turns_eq]; show std (actW w p) = _; rw [actW_out hp]

end Kilominx
