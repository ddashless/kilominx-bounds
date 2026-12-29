import Kilominx.Spin
import Kilominx.Class
import Kilominx.Upper
import Kilominx.Sound
/-! # The lower bound -/
namespace Kilominx
set_option compiler.extract_closed false

/-! ## Layers and their numbers -/
/-- Every layer has a number, with the right turns and the right cost, and the tables know which layers may follow. -/
def encOK (T : Tb) (G : List (List Bool × List (List Nat))) : Bool :=
  let E := layers.map fun l => (l, enc G l)
  E.all fun (l, i) => isLay T i && rd T.co i == lcost (layerOf l) faces && rd T.lk (69 * (i / 64) + 68) == 1 &&
    (below 60 fun q => rd T.im (60 * i + q) == ev (layerOf l) faces q) &&
    E.all fun (b, j) => !linked (layerOf l) (layerOf b) || rd T.lk (69 * (i / 64) + j / 64) == 1

section
variable {T : Tb} {P : Array Nat} {R : Reps} (G : Good T P R) {g : List (List Bool × List (List Nat))} (E : encOK T g = true)

theorem enc_facts {l} (h : l ∈ layers) : isLay T (enc g l) = true ∧ rd T.co (enc g l) = lcost (layerOf l) faces ∧
    rd T.lk (69 * (enc g l / 64) + 68) = 1 ∧ (∀ q, q < 60 → rd T.im (60 * enc g l + q) = ev (layerOf l) faces q) ∧
    ∀ b ∈ layers, linked (layerOf l) (layerOf b) = true → rd T.lk (69 * (enc g l / 64) + enc g b / 64) = 1 := by
  have m : ∀ b ∈ layers, (b, enc g b) ∈ layers.map fun l => (l, enc g l) := fun b hb => List.mem_map.2 ⟨b, hb, rfl⟩
  have := List.all_eq_true.1 E _ (m l h)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  refine ⟨h1, h2, h3, fun q hq => (beq_iff_eq _ _).1 (below_iff.1 h4 q hq), fun b hb k => ?_⟩
  have := List.all_eq_true.1 h5 _ (m b hb)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rw [k] at this
  exact this.resolve_left (by decide)

theorem cond_lays {H : List Nat → Prop} : ∀ {S b p x}, Cond H S b p x → ∀ l ∈ S, l ∈ layers
  | [], _, _, _, _, _, m => absurd m (List.not_mem_nil _)
  | _ :: _, _, _, _, h, i, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact cond_lays h.2.2.2 i m

/-- The set of faces of the layer before, as a number. -/
def before (g : List (List Bool × List (List Nat))) : Option (List Nat) → Nat
  | none => 68
  | some l => enc g l / 64

theorem cnd_of_cond : ∀ {S b p x}, (∀ q ∈ x, q < 60) → (∀ l, p = some l → l ∈ layers) → Cond (· ∈ goals) S b p x →
    Cnd T (S.map (enc g)) b (before g p) x
  | [], _, _, _, _, _, h => h
  | l :: S, b, p, x, hx, hp, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨e1, e2, e3, e4, e5⟩ := enc_facts E h1
    have ex : x.map (fun q => rd T.im (60 * enc g l + q)) = x.map (ev (layerOf l) faces) := List.map_congr_left fun q hq => e4 q (hx q hq)
    refine ⟨e1, by rw [e2]; exact h2, ?_, ?_⟩
    · cases p with
      | none => exact e3
      | some b => exact e5 b (hp b rfl) h3
    · have := cnd_of_cond (p := some l) (fun q hq => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (lay_facts G e1).2.2.1 r (hx r hr)) (fun k hk => by cases hk; exact h1) (ex ▸ h4)
      rw [e2]; exact this
end

/-- Where a counted object sends a sticker. -/
def evI (T : Tb) : List Nat → Nat → Nat
  | [], q => q
  | i :: S, q => evI T S (rd T.im (60 * i + q))
theorem evI_eq {T : Tb} {P : Array Nat} {R : Reps} (G : Good T P R) {g : List (List Bool × List (List Nat))} (E : encOK T g = true) :
    ∀ {S : List (List Nat)}, (∀ l ∈ S, l ∈ layers) → ∀ q, q < 60 → evI T (S.map (enc g)) q = evR S q
  | [], _, _, _ => rfl
  | l :: S, h, q, hq => by
    obtain ⟨e1, _, _, e4, _⟩ := enc_facts E (h l (List.mem_cons_self _ _))
    show evI T (S.map (enc g)) (rd T.im (60 * enc g l + q)) = _
    rw [evI_eq G E (fun k hk => h k (List.mem_cons_of_mem _ hk)) _ ((lay_facts G e1).2.2.1 q hq), e4 q hq]
    unfold evR
    rw [List.reverse_cons, List.map_append, evs_append]
    rfl

/-! ## Undoing maps of stickers -/
def findS (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if f n = v then n else findS f v n
theorem findS_ok {f : Nat → Nat} {q} : ∀ {n}, n ≤ 60 → q < n → (∀ a b, a < 60 → b < 60 → f a = f b → a = b) → findS f (f q) n = q
  | n + 1, hn, h, i => by
    unfold findS
    by_cases e : f n = f q
    · rw [if_pos e]; exact i _ _ (by omega) (by omega) e
    · rw [if_neg e]
      refine findS_ok (by omega) ?_ i
      have : n ≠ q := fun k => e (by rw [k])
      omega

theorem spin_inj_table : below 60 (fun s => below 60 fun p => below 60 fun q => !Nat.beq (spin s p) (spin s q) || Nat.beq p q) = true := by native_decide
theorem spin_inj {s} (hs : s < 60) (a b : Nat) (ha : a < 60) (hb : b < 60) (e : spin s a = spin s b) : a = b := by
  have := below_iff.1 (below_iff.1 (below_iff.1 spin_inj_table s hs) a ha) b hb
  rw [e, Nat.beq_refl] at this; exact beqN.1 this
theorem spin_home_table : below 60 (fun s => below 60 fun t => !Nat.beq (spin s home) (spin t home) || Nat.beq s t) = true := by native_decide
theorem spin_home (a b : Nat) (ha : a < 60) (hb : b < 60) (e : spin a home = spin b home) : a = b := by
  have := below_iff.1 (below_iff.1 spin_home_table a ha) b hb
  rw [e, Nat.beq_refl] at this; exact beqN.1 this
theorem spin_onto_table : below 60 (fun s => below 60 fun p => Nat.blt (findS (spin s) p 60) 60 && Nat.beq (spin s (findS (spin s) p 60)) p) = true := by native_decide
theorem spin_onto {s p} (hs : s < 60) (hp : p < 60) : findS (spin s) p 60 < 60 ∧ spin s (findS (spin s) p 60) = p := by
  have := below_iff.1 (below_iff.1 spin_onto_table s hs) p hp
  rw [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, beqN.1 this.2⟩

/-- `spin s` as a rotation of the puzzle. -/
def spinR {s} (hs : s < 60) : Rotation where
  r := spin s
  s := fun p => findS (spin s) p 60
  r_lt := fun _ hp => (spin_facts hs hp).1
  s_lt := fun _ hp => (spin_onto hs hp).1
  rs := fun _ hp => (spin_onto hs hp).2
  sr := fun _ hp => findS_ok (Nat.le_refl _) hp (spin_inj hs)
  r_rot := fun _ hp => (spin_facts hs hp).2.2.1
  r_mate := fun _ hp => (spin_facts hs hp).2.1

theorem key_inj {g : List Move} (hg : Legal g) (l : List Nat) (v v' : List Move)
    (e : l.map (actW (g ++ v)) = l.map (actW (g ++ v'))) : l.map (actW v) = l.map (actW v') := by
  apply map_inj (f := actW g) (fun a b => actW_inj hg)
  have : ∀ v, l.map (actW (g ++ v)) = (l.map (actW v)).map (actW g) := by
    intro v; rw [List.map_map]; exact List.map_congr_left (fun p _ => actW_append g v p)
  rw [← this, ← this]; exact e

/-- All tests of the tables, and the count. -/
def tests (d : Nat) (g : List (List Bool × List (List Nat))) (T : Tb) (P : Array Nat) (R : Reps) : Bool :=
  tbOK T P && spOK T P && cjOK T && lkOK T && goalOK T && repsOK T P R && encOK T g && fits5 P target5 && decide (total T R d < classSize)
def verify (d : Nat) : Bool :=
  let g := groups
  let T := Runtime.markPersistent (mkTb g)
  let P := Runtime.markPersistent (pieces ())
  let R := Runtime.markPersistent (mkReps T P)
  tests d g T P R
theorem verify_tests {d} (h : verify d = true) : ∃ g T P R, tests d g T P R = true := ⟨_, _, _, _, h⟩

theorem slots5_mem : ∀ p ∈ slots5, ∃ q ∈ slots, p = q ∨ p = mate q ∨ p = mate (mate q) := by decide
theorem setup5_ok : eqB (slots5.map (evalF setup)) target5 = true := by kernel_eval

/-- **Main theorem.** If the program says yes, some position needs more than `d` fifth turns. -/
theorem lower_bound {d : Nat} (hv : verify d = true) : GodsNumberAtLeast (d + 1) := by
  obtain ⟨g, T, P, R, hv⟩ := verify_tests hv
  unfold tests at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, E⟩, v8⟩, hcount⟩ := hv
  have G : Good T P R := ⟨v1, v2, v3, v4, v5, v6⟩
  have t60 : ∀ q ∈ target5, q < 60 := by decide
  have bound := total_ok G ⟨v8, t60⟩ d
  apply Classical.byContradiction
  intro hneg
  have hset := setup_ok
  rw [andB, eqB_iff] at hset
  have g1 := codes_legal hset.1
  have hplaces := allB_iff.1 places_ok
  have g2 : slots.map (actW (wd setup)) = target := by
    rw [← hset.2]
    exact List.map_congr_left fun p hp =>
      (evalF_eq hset.1 (Nat.le_of_ble_eq_true (hplaces p (List.mem_append_left _ hp)))).symm
  have s60 : ∀ p ∈ slots, p < 60 := fun p hp => Nat.le_of_ble_eq_true (hplaces p (List.mem_append_left _ hp))
  have t0 : ∀ p ∈ slots5, p < 60 := by decide
  have g3 : slots5.map (actW (wd setup)) = target5 := by
    rw [← eqB_iff.1 setup5_ok]
    exact List.map_congr_left fun p hp => (evalF_eq hset.1 (t0 p hp)).symm
  -- the class, listed without repetition
  let key (u : List Move) : List Nat := (theLevels.map Prod.fst).map (actW (wd setup ++ u))
  have hnd : Nodup ((chain theLevels).map key) := by
    have h0 := chain_nodup levels_ok
    refine nodup_map ?_ (nodup_of_map _ h0)
    intro v hv v' hv' e
    exact inj_of_nodup_map h0 v hv v' hv' (key_inj g1 _ v v' e)
  -- what is counted determines the position
  let keyR (S : List Nat) (_ : Unit) : List Nat :=
    (theLevels.map Prod.fst).map fun p => findS (evI T S) (spin (findS (fun s => spin s home) (evI T S (target5.headD 0)) 60) p) 60
  have hle := (bound.image [()] keyR).le hnd (by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
    obtain ⟨u1, u2⟩ := chain_facts levels_ok u hu
    have hg := legal_append g1 u1
    have hw : ∃ w, Legal w ∧ Solved (turns (turns std (wd setup ++ u)) w) ∧ w.length ≤ d := by
      apply Classical.byContradiction
      intro hno
      refine hneg ⟨wd setup ++ u, hg, fun w h1 h2 => ?_⟩
      apply Classical.byContradiction
      intro h3
      exact hno ⟨w, h1, h2, by omega⟩
    obtain ⟨w, w1, w2, w3⟩ := hw
    rw [← turns_append] at w2
    have hgw := legal_append hg w1
    obtain ⟨s, hs, es⟩ := solved_spin hgw w2
    have e1 : ∀ p, p < 60 → actW ((wd setup ++ u) ++ w) p = spin s p := by
      intro p hp
      have f0 := spin_facts hs hp
      have f1 := spin_facts hs (mate_lt hp)
      refine lab_std_inj (actW_lt hgw hp) f0.1 ?_
      rw [← lab_turns hgw hp, es]
      simp only [lab, f1.2.1, f0.2.1]
    -- the solution, seen after rotating the puzzle
    let w' := w.map (spinR hs).move
    have w1' : Legal w' := by
      intro m hm
      obtain ⟨m', h', rfl⟩ := List.mem_map.1 hm
      exact (spinR hs).face_lt (w1 m' h')
    have e2 : ∀ p, p < 60 → actW w' (actW (wd setup ++ u) p) = spin s p := by
      intro p hp
      have hn := actW_lt (legal_neg w1) hp
      have a : actW (wd setup ++ u) p = spin s (actW (negW w) p) := by
        rw [← e1 _ hn, actW_append (wd setup ++ u) w, actW_neg w1]
      rw [a]
      have := (spinR hs).actW_eq w1 hn
      rw [actW_neg w1] at this
      exact this
    have u3 : ∀ p ∈ slots5, actW u p = p := by
      intro p hp
      obtain ⟨q, hq, e | e | e⟩ := slots5_mem p hp <;> rw [e]
      · exact u2 q hq
      · rw [actW_mate u1 (s60 q hq), u2 q hq]
      · rw [actW_mate u1 (mate_lt (s60 q hq)), actW_mate u1 (s60 q hq), u2 q hq]
    have e3 : target5.map (actW w') = slots5.map (spin s) := by
      rw [← g3, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      show actW w' (actW (wd setup) p) = _
      rw [← e2 p (t0 p hp), actW_append, u3 p hp]
    have hgoal : target5.map (actW w') ∈ goals := by
      rw [e3]; exact List.mem_map.2 ⟨s, mem_range hs, rfl⟩
    obtain ⟨S, r1, r2⟩ := word_class (H := (· ∈ goals)) w' w1' (by rw [List.length_map]; exact w3) hgoal
    have r3 := cnd_of_cond G E t60 (fun _ h => by cases h) r1
    have r4 : ∀ q, q < 60 → evI T (S.map (enc g)) q = actW w' q := fun q hq => by rw [evI_eq G E (cond_lays r1) q hq, r2]
    refine ⟨_, r3, (), List.mem_singleton.2 rfl, ?_⟩
    have es : findS (fun s => spin s home) (evI T (S.map (enc g)) (target5.headD 0)) 60 = s := by
      rw [r4 _ (by decide)]
      have : actW w' (target5.headD 0) = spin s home := congrArg (fun l => l.headD 0) e3
      rw [this]
      exact findS_ok (f := fun s => spin s home) (Nat.le_refl _) hs spin_home
    refine List.map_congr_left fun p hp => ?_
    have hp60 := Nat.le_of_ble_eq_true (hplaces p (List.mem_append_right _ hp))
    have hq := actW_lt hg hp60
    rw [es, ← e2 p hp60, ← r4 _ hq]
    refine (findS_ok (Nat.le_refl _) hq fun a b ha hb e => ?_).symm
    rw [r4 a ha, r4 b hb] at e
    exact actW_inj w1' e)
  rw [List.length_map, chain_length, beqN.1 size_ok] at hle
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] at hle
  exact absurd hcount (Nat.not_lt.2 hle)
end Kilominx
