import Kilominx.Engine
/-! # The program counts what it should

The tables are checked by `tbOK`, `spOK`, `cjOK`, `lkOK`, `goalOK` and `repsOK`.
If these tests pass, `total` is an upper bound for the number of normal forms. -/
namespace Kilominx

/-- Is `i` the number of a layer? -/
def isLay (T : Tb) (i : Nat) : Bool := decide (i / 64 < 68) && decide (i % 64 < rd T.nk (i / 64))
/-- `f` keeps stickers of different pieces apart. -/
def apart (P : Array Nat) (f : Nat → Nat) : Bool := below 60 fun q => below 60 fun r => rd P q == rd P r || rd P (f q) != rd P (f r)
def tbOK (T : Tb) (P : Array Nat) : Bool := below 4352 fun i => !isLay T i ||
  (decide (1 ≤ rd T.co i) && decide (rd T.co i ≤ 6) && (below 60 fun q => decide (rd T.im (60 * i + q) < 60)) && apart P fun q => rd T.im (60 * i + q))
def spOK (T : Tb) (P : Array Nat) : Bool := below 60 fun g =>
  (below 60 fun q => decide (rd T.sp (60 * g + q) < 60) && rd T.sp (60 * g + q) == spin g q) && (apart P fun q => rd T.sp (60 * g + q)) &&
    rd T.sp (60 * g + g) == home
def cjOK (T : Tb) : Bool := below 60 fun g => below 4352 fun i => !isLay T i ||
  let i' := rd T.cj (4352 * g + i)
  isLay T i' && rd T.co i' == rd T.co i && i' / 64 == rd T.cs (69 * g + i / 64) && rd T.ci (4352 * g + i') == i &&
    below 60 fun q => rd T.im (60 * i' + rd T.sp (60 * g + q)) == rd T.sp (60 * g + rd T.im (60 * i + q))
def lkOK (T : Tb) : Bool := below 60 fun g => below 69 fun p => decide (rd T.cs (69 * g + p) < 69) &&
  below 68 fun s => rd T.lk (69 * s + p) != 1 || rd T.lk (69 * rd T.cs (69 * g + s) + rd T.cs (69 * g + p)) == 1
def goalOK (T : Tb) : Bool := goals.all fun x => goals.contains (rotl x) && below 60 fun g => goals.contains (x.map fun q => rd T.sp (60 * g + q))
def repsOK (T : Tb) (P : Array Nat) (R : Reps) : Bool := checkAll 12960000 12960 fun y => !fits5 P (of4 y) ||
  let v := rd R.nf y
  let c := five (rd R.rs (v / 64))
  decide (v / 64 < R.rs.size) && decide (v % 64 < 60) && fits5 P c && (c.all fun q => decide (q < 60)) &&
    (upto 5).any fun j => (rotN j (of4 y)).map (fun q => rd T.sp (60 * (v % 64) + q)) == c

/-- What the program counts: numbers of layers, in the order they are applied to the stickers `x`. -/
def Cnd (T : Tb) : List Nat → Nat → Nat → List Nat → Prop
  | [], _, _, x => x ∈ goals
  | i :: R, b, p, x => isLay T i = true ∧ rd T.co i ≤ b ∧ rd T.lk (69 * (i / 64) + p) = 1 ∧
      Cnd T R (b - rd T.co i) (i / 64) (x.map fun q => rd T.im (60 * i + q))

structure Good (T : Tb) (P : Array Nat) (R : Reps) : Prop where
  tb : tbOK T P = true
  sp : spOK T P = true
  cj : cjOK T = true
  lk : lkOK T = true
  go : goalOK T = true
  re : repsOK T P R = true

def Ok (P : Array Nat) (x : List Nat) : Prop := fits5 P x = true ∧ ∀ q ∈ x, q < 60

theorem fits_five {P x} (h : fits5 P x = true) : ∃ a b c d e, x = [a, b, c, d, e] := by
  match x, h with
  | [], h => cases h
  | [_], h => cases h
  | [_, _], h => cases h
  | [_, _, _], h => cases h
  | [_, _, _, _], h => cases h
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => cases h

theorem ok_map {P x f} (h : Ok P x) (lt : ∀ q, q < 60 → f q < 60) (a : apart P f = true) : Ok P (x.map f) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact lt r (h2 r hr)⟩
  have key : ∀ q r, q < 60 → r < 60 → (rd P q != rd P r) = true → (rd P (f q) != rd P (f r)) = true := by
    intro q r hq hr n
    have := below_iff.1 (below_iff.1 a q hq) r hr
    rw [Bool.or_eq_true, beq_iff_eq] at this
    exact this.resolve_left (bne_iff_ne _ _ |>.1 n)
  obtain ⟨a, b, c, d, e, rfl⟩ := fits_five h1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h2
  obtain ⟨ha, hb, hc, hd, he⟩ := h2
  simp only [fits5, List.map_cons, List.map_nil, Bool.and_eq_true] at h1 ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h1
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨key _ _ ha hb h1, key _ _ ha hc h2⟩, key _ _ ha hd h3⟩, key _ _ ha he h4⟩, key _ _ hb hc h5⟩, key _ _ hb hd h6⟩,
    key _ _ hb he h7⟩, key _ _ hc hd h8⟩, key _ _ hc he h9⟩, key _ _ hd he h10⟩

theorem cont_iff {x : List Nat} {l : List (List Nat)} : l.contains x = true ↔ x ∈ l :=
  ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩

theorem lay_lt {T i} (h : isLay T i = true) : i < 4352 ∧ i / 64 < 68 ∧ i % 64 < rd T.nk (i / 64) := by
  rw [isLay, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact ⟨by omega, h⟩

section
variable {T : Tb} {P : Array Nat} {R : Reps} (G : Good T P R)

theorem lay_facts {i} (h : isLay T i = true) : 1 ≤ rd T.co i ∧ rd T.co i ≤ 6 ∧ (∀ q, q < 60 → rd T.im (60 * i + q) < 60) ∧
    apart P (fun q => rd T.im (60 * i + q)) = true := by
  have := below_iff.1 G.tb i (lay_lt h).1
  rw [h, Bool.not_true, Bool.false_or] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, fun q hq => of_decide_eq_true (below_iff.1 this.1.2 q hq), this.2⟩
theorem sp_facts {g} (h : g < 60) : (∀ q, q < 60 → rd T.sp (60 * g + q) < 60) ∧ (∀ q, q < 60 → rd T.sp (60 * g + q) = spin g q) ∧
    apart P (fun q => rd T.sp (60 * g + q)) = true ∧ rd T.sp (60 * g + g) = home := by
  have := below_iff.1 G.sp g h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have k := fun q hq => below_iff.1 this.1.1 q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  exact ⟨fun q hq => (k q hq).1, fun q hq => (k q hq).2, this.1.2, this.2⟩
theorem cj_facts {g i} (hg : g < 60) (h : isLay T i = true) : isLay T (rd T.cj (4352 * g + i)) = true ∧ rd T.co (rd T.cj (4352 * g + i)) = rd T.co i ∧
    rd T.cj (4352 * g + i) / 64 = rd T.cs (69 * g + i / 64) ∧ rd T.ci (4352 * g + rd T.cj (4352 * g + i)) = i ∧
    ∀ q, q < 60 → rd T.im (60 * rd T.cj (4352 * g + i) + rd T.sp (60 * g + q)) = rd T.sp (60 * g + rd T.im (60 * i + q)) := by
  have := below_iff.1 (below_iff.1 G.cj g hg) i (lay_lt h).1
  rw [h, Bool.not_true, Bool.false_or] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, fun q hq => (beq_iff_eq _ _).1 (below_iff.1 h5 q hq)⟩
theorem lk_facts {g p} (hg : g < 60) (hp : p < 69) : rd T.cs (69 * g + p) < 69 ∧
    ∀ s, s < 68 → rd T.lk (69 * s + p) = 1 → rd T.lk (69 * rd T.cs (69 * g + s) + rd T.cs (69 * g + p)) = 1 := by
  have := below_iff.1 (below_iff.1 G.lk g hg) p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨this.1, fun s hs h => ?_⟩
  have := below_iff.1 this.2 s hs
  rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
  exact this.resolve_left (fun n => n h)
theorem goal_facts {x} (h : x ∈ goals) : rotl x ∈ goals ∧ ∀ g, g < 60 → x.map (fun q => rd T.sp (60 * g + q)) ∈ goals := by
  have := List.all_eq_true.1 G.go x h
  rw [Bool.and_eq_true] at this
  exact ⟨cont_iff.1 this.1, fun g hg => cont_iff.1 (below_iff.1 this.2 g hg)⟩

/-! ## Symmetry -/
theorem rotl_map (f : Nat → Nat) (x : List Nat) : (rotl x).map f = rotl (x.map f) := by
  cases x with
  | nil => rfl
  | cons a l => simp only [rotl, List.map_append, List.map_cons, List.map_nil]
theorem rotl_mem {q : Nat} {x : List Nat} (h : q ∈ rotl x) : q ∈ x := by
  cases x with
  | nil => exact h
  | cons a l =>
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_cons_self _ _

theorem cnd_rotl : ∀ {S b p x}, Cnd T S b p x → Cnd T S b p (rotl x)
  | [], _, _, _, h => (goal_facts G h).1
  | i :: S, b, p, x, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    rw [rotl_map]; exact cnd_rotl h4
theorem cnd_rotN {S b p} : ∀ {j x}, Cnd T S b p x → Cnd T S b p (rotN j x)
  | 0, _, h => h
  | j + 1, _, h => cnd_rotN (j := j) (cnd_rotl G h)
theorem rotN_mem {q : Nat} : ∀ {j} {x : List Nat}, q ∈ rotN j x → q ∈ x
  | 0, _, h => h
  | j + 1, _, h => rotl_mem (rotN_mem (j := j) h)

theorem cnd_spin {g} (hg : g < 60) : ∀ {S b p x}, (∀ q ∈ x, q < 60) → p < 69 → Cnd T S b p x →
    Cnd T (S.map fun i => rd T.cj (4352 * g + i)) b (rd T.cs (69 * g + p)) (x.map fun q => rd T.sp (60 * g + q))
  | [], _, _, _, _, _, h => (goal_facts G h).2 g hg
  | i :: S, b, p, x, hx, hp, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨c1, c2, c3, _, c5⟩ := cj_facts G hg h1
    have hs := (lay_lt h1).2.1
    refine ⟨c1, by rw [c2]; exact h2, by rw [c3]; exact (lk_facts G hg hp).2 _ hs h3, ?_⟩
    rw [c2, c3]
    have := cnd_spin hg (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (lay_facts G h1).2.2.1 r (hx r hr)) (Nat.lt_succ_of_lt hs) h4
    rw [List.map_map] at this ⊢
    rw [show x.map ((fun q => rd T.im (60 * rd T.cj (4352 * g + i) + q)) ∘ fun q => rd T.sp (60 * g + q)) =
      x.map ((fun q => rd T.sp (60 * g + q)) ∘ fun q => rd T.im (60 * i + q)) from List.map_congr_left fun q hq => c5 q (hx q hq)]
    exact this
theorem cnd_lay : ∀ {S b p x}, Cnd T S b p x → ∀ i ∈ S, isLay T i = true
  | [], _, _, _, _, _, m => absurd m (List.not_mem_nil _)
  | j :: S, _, _, _, h, i, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact cnd_lay h.2.2.2 i m
theorem back {g} (hg : g < 60) {S : List Nat} (h : ∀ i ∈ S, isLay T i = true) :
    (S.map fun i => rd T.cj (4352 * g + i)).map (fun i => rd T.ci (4352 * g + i)) = S := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    simp only [List.map_cons]
    rw [(cj_facts G hg (h i (List.mem_cons_self _ _))).2.2.2.1]
    exact congrArg _ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-! ## Reading a table -/
/-- `F (69 r + p)` bounds the count for representative `r` and set `p`. -/
def TabOK (T : Tb) (P : Array Nat) (R : Reps) (F : Nat → Nat) (b : Nat) : Prop := ∀ r, r < R.rs.size → Ok P (five (rd R.rs r)) → ∀ p, p < 69 →
  AtMost (fun S => Cnd T S b p (five (rd R.rs r))) (F (r * 69 + p))

theorem of4_code {a b c d} (hb : b < 60) (hc : c < 60) (hd : d < 60) : of4 (code4 a b c d) = [home, a, b, c, d] := by
  unfold of4 code4
  rw [show (((a * 60 + b) * 60 + c) * 60 + d) / 216000 = a by omega, show (((a * 60 + b) * 60 + c) * 60 + d) / 3600 % 60 = b by omega,
    show (((a * 60 + b) * 60 + c) * 60 + d) / 60 % 60 = c by omega, show (((a * 60 + b) * 60 + c) * 60 + d) % 60 = d by omega]

theorem look_ok {F b} (h : TabOK T P R F b) {a0 a1 a2 a3 a4 p} (o : Ok P [a0, a1, a2, a3, a4]) (hp : p < 69) :
    AtMost (fun S => Cnd T S b p [a0, a1, a2, a3, a4]) (F (place T R.nf p a0 a1 a2 a3 a4)) := by
  have h2 := o.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h2
  obtain ⟨h0, h1, h2, h3, h4⟩ := h2
  obtain ⟨s1, _, s3, s4⟩ := sp_facts G h0
  have oy := ok_map o s1 s3
  unfold place
  simp only [List.map_cons, List.map_nil] at oy
  rw [s4, ← of4_code (s1 _ h2) (s1 _ h3) (s1 _ h4)] at oy
  have cl : code4 (rd T.sp (60 * a0 + a1)) (rd T.sp (60 * a0 + a2)) (rd T.sp (60 * a0 + a3)) (rd T.sp (60 * a0 + a4)) < 12960000 := by
    have := s1 _ h1; have := s1 _ h2; have := s1 _ h3; have := s1 _ h4
    unfold code4; omega
  have re := checkAll_ok (by decide) G.re cl
  have ey := of4_code (a := rd T.sp (60 * a0 + a1)) (s1 _ h2) (s1 _ h3) (s1 _ h4)
  simp only
  generalize code4 (rd T.sp (60 * a0 + a1)) (rd T.sp (60 * a0 + a2)) (rd T.sp (60 * a0 + a3)) (rd T.sp (60 * a0 + a4)) = y at *
  rw [oy.1, Bool.not_true, Bool.false_or] at re
  generalize rd R.nf y = v at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at re
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := re
  obtain ⟨j, _, ej⟩ := List.any_eq_true.1 r5
  have ej := (beq_iff_eq _ _).1 ej
  have q1 := (lk_facts G h0 hp).1
  have q2 := (lk_facts G r2 q1).1
  have t := h (v / 64) r1 ⟨r3, fun q hq => of_decide_eq_true (List.all_eq_true.1 r4 q hq)⟩ _ q2
  have t := t.image [()] (fun S _ => (S.map fun i => rd T.ci (4352 * (v % 64) + i)).map fun i => rd T.ci (4352 * a0 + i))
  refine t.mono (by rw [List.length_singleton, Nat.one_mul]; exact Nat.le_refl _) ?_
  intro S hS
  have b1 := cnd_spin G h0 o.2 hp hS
  simp only [List.map_cons, List.map_nil] at b1
  rw [s4, ← ey] at b1
  have b2 := cnd_rotN G (j := j) b1
  have b3 := cnd_spin G r2 (fun q hq => oy.2 q (rotN_mem hq)) q1 b2
  rw [ej] at b3
  refine ⟨_, b3, (), List.mem_singleton.2 rfl, ?_⟩
  rw [back G r2 (cnd_lay b2), back G h0 (cnd_lay hS)]

/-! ## One row -/
theorem atMost_sum {α} {Q : Nat → α → Prop} {F : Nat → Nat} : ∀ {n}, (∀ k, k < n → AtMost (Q k) (F k)) →
    AtMost (fun y => ∃ k, k < n ∧ Q k y) (sumTo F n)
  | 0, _ => AtMost.none (by rintro y ⟨k, h, _⟩; omega)
  | n + 1, h => by
    refine ((atMost_sum fun k hk => h k (by omega)).or (h n (by omega))).mono (Nat.le_refl _) ?_
    rintro y ⟨k, hk, q⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact Or.inl ⟨k, hk, q⟩
    · exact Or.inr q

def HistOK (T : Tb) (P : Array Nat) (R : Reps) (H : Hist) (b : Nat) : Prop := ∀ c, 1 ≤ c → c ≤ 6 → c ≤ b → TabOK T P R (H.at c) (b - c)

theorem term_ok {H b} (h : HistOK T P R H b) {c0 c1 c2 c3 c4 i} (o : Ok P [c0, c1, c2, c3, c4]) (hi : isLay T i = true) :
    AtMost (fun S => rd T.co i ≤ b ∧ Cnd T S (b - rd T.co i) (i / 64) ([c0, c1, c2, c3, c4].map fun q => rd T.im (60 * i + q))) (term T R.nf H b c0 c1 c2 c3 c4 i) := by
  obtain ⟨f1, f2, f3, f4⟩ := lay_facts G hi
  unfold term
  simp only
  by_cases hb : rd T.co i ≤ b
  · rw [if_pos hb]
    have o' := ok_map o f3 f4
    exact (look_ok G (h _ f1 f2 hb) o' (Nat.lt_succ_of_lt (lay_lt hi).2.1)).mono (Nat.le_refl _) fun S h => h.2
  · rw [if_neg hb]; exact AtMost.none fun S h => hb h.1

theorem row_ok {H b} (h : HistOK T P R H b) {c p} (o : Ok P (five c)) (hp : p < 69) :
    AtMost (fun S => Cnd T S b p (five c)) (rd (row T R.nf H b c) p) := by
  obtain ⟨c0, c1, c2, c3, c4, ec⟩ := fits_five o.1
  unfold row
  simp only
  rw [ec] at o ⊢
  unfold rd
  rw [getD_ofFn 0 hp]
  show AtMost _ (cell T (sums T R.nf H b c0 c1 c2 c3 c4) (if goals.contains [c0, c1, c2, c3, c4] then 1 else 0) p)
  unfold cell
  have e0 : AtMost (fun S : List Nat => S = [] ∧ [c0, c1, c2, c3, c4] ∈ goals) (if goals.contains [c0, c1, c2, c3, c4] then 1 else 0) := by
    by_cases m : [c0, c1, c2, c3, c4] ∈ goals
    · rw [if_pos (cont_iff.2 m)]
      exact ⟨[[]], Nat.le_refl _, fun S hS => by rw [hS.1]; exact List.mem_singleton.2 rfl⟩
    · exact (AtMost.none (P := fun S : List Nat => S = [] ∧ [c0, c1, c2, c3, c4] ∈ goals) fun S hS => m hS.2).mono (Nat.zero_le _) fun _ h => h
  have e1 : AtMost (fun S => ∃ s, s < 68 ∧ (rd T.lk (69 * s + p) = 1 ∧ ∃ k, k < rd T.nk s ∧ k < 64 ∧ ∃ S', S = (64 * s + k) :: S' ∧
      rd T.co (64 * s + k) ≤ b ∧ Cnd T S' (b - rd T.co (64 * s + k)) s ([c0, c1, c2, c3, c4].map fun q => rd T.im (60 * (64 * s + k) + q))))
      (sumTo (fun s => if rd T.lk (69 * s + p) = 1 then rd (sums T R.nf H b c0 c1 c2 c3 c4) s else 0) 68) := by
    apply atMost_sum
    intro s hs
    by_cases l : rd T.lk (69 * s + p) = 1
    · rw [if_pos l]
      unfold sums
      unfold rd
      rw [getD_ofFn 0 hs]
      refine (atMost_sum (Q := fun k S => k < 64 ∧ ∃ S', S = (64 * s + k) :: S' ∧
        rd T.co (64 * s + k) ≤ b ∧ Cnd T S' (b - rd T.co (64 * s + k)) s ([c0, c1, c2, c3, c4].map fun q => rd T.im (60 * (64 * s + k) + q)))
        (F := fun k => term T R.nf H b c0 c1 c2 c3 c4 (64 * s + k)) (n := rd T.nk s) ?_).mono (Nat.le_refl _) fun S h => h.2
      intro k hk
      by_cases k64 : k < 64
      · have d1 : (64 * s + k) / 64 = s := by omega
        have d2 : (64 * s + k) % 64 = k := by omega
        have hi : isLay T (64 * s + k) = true := by
          unfold isLay; rw [d1, d2, decide_eq_true hs, decide_eq_true hk]; rfl
        have t := (term_ok G h o hi).image [()] (fun S _ => (64 * s + k) :: S)
        rw [d1] at t
        refine t.mono (by simp) ?_
        rintro S ⟨_, S', rfl, a, b⟩
        exact ⟨S', ⟨a, b⟩, (), List.mem_singleton.2 rfl, rfl⟩
      · exact (AtMost.none fun S h => k64 h.1).mono (Nat.zero_le _) fun _ h => h
    · rw [if_neg l]; exact AtMost.none fun S h => l h.1
  refine (e1.or e0).mono (Nat.le_refl _) ?_
  intro S hS
  cases S with
  | nil => exact Or.inr ⟨rfl, hS⟩
  | cons i S =>
    obtain ⟨a1, a2, a3, a4⟩ := hS
    obtain ⟨_, l1, l2⟩ := lay_lt a1
    have d : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
    refine Or.inl ⟨i / 64, l1, a3, i % 64, l2, Nat.mod_lt _ (by decide), S, ?_, ?_, ?_⟩
    · rw [d]
    · rw [d]; exact a2
    · rw [d]; exact a4

theorem table_ok {H b} (h : HistOK T P R H b) : TabOK T P R (rd (table T R H b)) b := by
  intro r hr o p hp
  unfold table
  simp only
  have e1 : (r * 69 + p) / 69 = r := by omega
  have e2 : (r * 69 + p) % 69 = p := by omega
  show AtMost _ (Array.getD _ _ _)
  rw [getD_buildA 0 (by omega), e1, e2, getD_buildA #[] hr]
  exact row_ok G h o hp

theorem hist_ok : ∀ b, HistOK T P R (hist T R b) b
  | 0 => fun c h1 _ h3 => by omega
  | b + 1 => by
    have ih := hist_ok b
    intro c h1 h2 h3
    match c, h1, h2 with
    | 1, _, _ => exact table_ok G ih
    | 2, _, _ => exact (show b + 1 - 2 = b - 1 by omega) ▸ ih 1 (by omega) (by omega) (by omega)
    | 3, _, _ => exact (show b + 1 - 3 = b - 2 by omega) ▸ ih 2 (by omega) (by omega) (by omega)
    | 4, _, _ => exact (show b + 1 - 4 = b - 3 by omega) ▸ ih 3 (by omega) (by omega) (by omega)
    | 5, _, _ => exact (show b + 1 - 5 = b - 4 by omega) ▸ ih 4 (by omega) (by omega) (by omega)
    | 6, _, _ => exact (show b + 1 - 6 = b - 5 by omega) ▸ ih 5 (by omega) (by omega) (by omega)

/-- `total` is an upper bound. -/
theorem total_ok (o : Ok P target5) (b : Nat) : AtMost (fun S => Cnd T S b 68 target5) (total T R b) := by
  have e : five (pack target5) = target5 := by decide
  have := row_ok G (hist_ok G b) (c := pack target5) (p := 68) (by rw [e]; exact o) (by decide)
  rw [e] at this
  exact this
end
end Kilominx
