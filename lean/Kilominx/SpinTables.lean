import Kilominx.Count
/-! # Solved means solved up to rotating the puzzle -/
namespace Kilominx

/-- The colours of a corner piece, read from one of its stickers. -/
def lab (c : Col) (p : Nat) : Nat := c p + 12 * c (mate p) + 144 * c (mate (mate p))

theorem lab_turns {w p} (hw : Legal w) (hp : p < 60) (c) : lab (turns c w) p = lab c (actW w p) := by
  simp only [lab, turns_eq, actW_mate hw hp, actW_mate hw (mate_lt hp)]

theorem lab_std_table : below 60 (fun p => below 60 fun q => cond (Nat.beq (lab std p) (lab std q)) (Nat.beq p q) true) = true := by
  kernel_eval
theorem lab_std_inj {p q} (hp : p < 60) (hq : q < 60) (h : lab std p = lab std q) : p = q := by
  have := below_iff.1 (below_iff.1 lab_std_table p hp) q hq
  rw [h, Nat.beq_refl] at this; exact beqN.1 this

/-! ## Rotations of the whole puzzle -/

/-- `spin s` keeps faces and corner pieces together, and `t = s` is the only sticker it sends to the first target. -/
theorem spin_table : below 60 (fun s => below 60 fun p =>
    cond (Nat.blt (spin s p) 60) (cond (Nat.beq (spin s (mate p)) (mate (spin s p)))
      (cond (Nat.beq (spin s (rot p)) (rot (spin s p)))
        (Bool.xor (Nat.beq (spin s p) (target.headD 0)) (!Nat.beq p s)) false) false) false) = true := by kernel_eval

theorem spin_face_table : below 60 (fun s => below 60 fun p => Nat.beq (spin s p / 5) (spin s (p / 5 * 5) / 5)) = true := by kernel_eval
theorem spin_face {s p q} (hs : s < 60) (hp : p < 60) (hq : q < 60) (h : p / 5 = q / 5) : spin s p / 5 = spin s q / 5 := by
  have a := beqN.1 (below_iff.1 (below_iff.1 spin_face_table s hs) p hp)
  have b := beqN.1 (below_iff.1 (below_iff.1 spin_face_table s hs) q hq)
  rw [a, b, h]

theorem spin_facts {s p} (hs : s < 60) (hp : p < 60) : spin s p < 60 ∧ spin s (mate p) = mate (spin s p) ∧
    spin s (rot p) = rot (spin s p) ∧ (spin s p = target.headD 0 ↔ p = s) := by
  have := below_iff.1 (below_iff.1 spin_table s hs) p hp
  simp only [andB, beqN] at this
  refine ⟨Nat.le_of_ble_eq_true this.1, this.2.1, this.2.2.1, ?_⟩
  have h := this.2.2.2
  rw [← beqN, ← beqN (a := p)]
  revert h
  cases Nat.beq (spin s p) (target.headD 0) <;> cases Nat.beq p s <;> simp

theorem spin_mate_table : below 60 (fun r => (upto 60).any fun s => Nat.beq (spin s 0) r) = true := by kernel_eval

/-- Colours of the 12 faces are forced one after another: face `b` by faces `f`, `a` at sticker `q`. -/
def forced : List Nat := [1, 2, 3, 6, 7, 12, 17, 22, 31]

/-- With two colours of a corner known, only one third colour gives a real corner. -/
theorem third_table : below 60 (fun q => below 12 fun y =>
    cond ((upto 60).any fun t => Nat.beq (lab std t) (q / 5 + 12 * (mate q / 5) + 144 * y))
      (Nat.beq y (mate (mate q) / 5)) true) = true := by kernel_eval

theorem third {q y t} (hq : q < 60) (hy : y < 12) (ht : t < 60)
    (h : lab std t = q / 5 + 12 * (mate q / 5) + 144 * y) : y = mate (mate q) / 5 := by
  have h3 := below_iff.1 (below_iff.1 third_table q hq) y hy
  have ha : ((upto 60).any fun t => Nat.beq (lab std t) (q / 5 + 12 * (mate q / 5) + 144 * y)) = true :=
    List.any_eq_true.2 ⟨t, mem_upto.2 ht, beqN.2 h⟩
  revert h3
  generalize ((upto 60).any fun t => Nat.beq (lab std t) (q / 5 + 12 * (mate q / 5) + 144 * y)) = b at ha
  subst ha
  exact fun h3 => beqN.1 h3

def faceKnown (known : List Nat) : List Nat → List Nat
  | [] => known
  | q :: l => cond (known.any (Nat.beq (q / 5))) (cond (known.any (Nat.beq (mate q / 5)))
      (faceKnown (mate (mate q) / 5 :: known) l) known) known
theorem forced_all : below 12 (fun f => (faceKnown [0, mate 0 / 5, mate (mate 0) / 5] forced).any (Nat.beq f)) = true := by kernel_eval

theorem m0 : mate 0 < 60 := mate_lt (by decide)
theorem forced_lt : allB (fun q => Nat.blt q 60) forced = true := by kernel_eval
theorem spin_out {s p} (hp : 60 ≤ p) : spin s p = p := by unfold spin; rw [if_pos hp]
def start0 : List Nat := [0, mate 0 / 5, mate (mate 0) / 5]
theorem forced_all' : below 12 (fun f => (faceKnown start0 forced).any (Nat.beq f)) = true := forced_all
theorem start0_iff {f} (h : f ∈ start0) : f = 0 / 5 ∨ f = mate 0 / 5 ∨ f = mate (mate 0) / 5 := by
  unfold start0 at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_singleton.1 h))

theorem faceKnown_nil (known) : faceKnown known [] = known := rfl
theorem faceKnown_cons (known q l) : faceKnown known (q :: l) = cond (known.any (Nat.beq (q / 5)))
    (cond (known.any (Nat.beq (mate q / 5))) (faceKnown (mate (mate q) / 5 :: known) l) known) known := rfl

end Kilominx
