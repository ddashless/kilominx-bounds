/-! Small list facts that are not in core Lean 4.10. -/
namespace Kilominx

theorem mem_split {α} {a : α} {l : List α} (h : a ∈ l) : ∃ s t, l = s ++ a :: t := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, rfl⟩ := ih h
      exact ⟨b :: s, t, rfl⟩

/-- No repeated entries. -/
def Nodup {α} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ Nodup l

theorem nodup_cons {α} {a : α} {l : List α} : Nodup (a :: l) ↔ a ∉ l ∧ Nodup l := Iff.rfl

theorem nodup_append {α} {l r : List α} :
    Nodup (l ++ r) ↔ Nodup l ∧ Nodup r ∧ ∀ x ∈ l, x ∉ r := by
  induction l with
  | nil => simp [Nodup]
  | cons a l ih =>
    simp only [List.cons_append, nodup_cons, ih, List.mem_append, List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      refine ⟨⟨h1, h3⟩, h4, ?_⟩
      rintro x (rfl | hx)
      · exact h2
      · exact h5 x hx
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h4 a (Or.inl rfl)⟩, h2, h3, fun x hx => h4 x (Or.inr hx)⟩

/-- Pigeonhole. -/
theorem nodup_length_le {α} : ∀ {l r : List α}, Nodup l → (∀ x ∈ l, x ∈ r) → l.length ≤ r.length := by
  intro l
  induction l with
  | nil => intros; exact Nat.zero_le _
  | cons a l ih =>
    intro r hn hs
    obtain ⟨h1, h2⟩ := nodup_cons.1 hn
    obtain ⟨s, t, rfl⟩ := mem_split (hs a (List.mem_cons_self _ _))
    have : l.length ≤ (s ++ t).length := by
      apply ih h2
      intro x hx
      have := hs x (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | rfl | h
      · exact Or.inl h
      · exact absurd hx h1
      · exact Or.inr h
    simp only [List.length_cons, List.length_append] at *
    omega

theorem nodup_map {α β} {f : α → β} {l : List α} (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    (h : Nodup l) : Nodup (l.map f) := by
  induction l with
  | nil => simp [Nodup]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := nodup_cons.1 h
    rw [List.map_cons, nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h2⟩
    intro hm
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self _ _) e
    exact h1 (this ▸ hb)

theorem nodup_of_map {α β} (f : α → β) {l : List α} (h : Nodup (l.map f)) : Nodup l := by
  induction l with
  | nil => simp [Nodup]
  | cons a l ih =>
    rw [List.map_cons, nodup_cons] at h
    exact nodup_cons.2 ⟨fun hm => h.1 (List.mem_map_of_mem f hm), ih h.2⟩

theorem inj_of_nodup_map {α β} {f : α → β} {l : List α} (h : Nodup (l.map f)) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    rw [List.map_cons, nodup_cons] at h
    intro x hx y hy e
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem f hy') h.1
    · exact absurd (e ▸ List.mem_map_of_mem f hx') h.1
    · exact ih h.2 x hx' y hy' e

/-- Lists whose blocks are separated by a key have no repeats. -/
theorem nodup_bind {α β γ} (k : β → γ) (key : α → γ) (f : α → List β) {l : List α}
    (hk : ∀ a ∈ l, ∀ b ∈ f a, k b = key a) (hl : Nodup (l.map key))
    (hf : ∀ a ∈ l, Nodup (f a)) : Nodup (l.bind f) := by
  induction l with
  | nil => simp [Nodup]
  | cons a l ih =>
    rw [List.map_cons, nodup_cons] at hl
    rw [List.bind_cons, nodup_append]
    refine ⟨hf a (List.mem_cons_self _ _),
      ih (fun a' h => hk a' (List.mem_cons_of_mem _ h)) hl.2 (fun a' h => hf a' (List.mem_cons_of_mem _ h)), ?_⟩
    intro x hx hx'
    obtain ⟨a', ha', hx'⟩ := List.mem_bind.1 hx'
    have e1 := hk a (List.mem_cons_self _ _) x hx
    have e2 := hk a' (List.mem_cons_of_mem _ ha') x hx'
    exact hl.1 (e1 ▸ e2 ▸ List.mem_map_of_mem key ha')

theorem length_bind_const {α β} (f : α → List β) (N : Nat) {l : List α}
    (h : ∀ a ∈ l, (f a).length = N) : (l.bind f).length = l.length * N := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.bind_cons, List.length_append, h a (List.mem_cons_self _ _),
      ih (fun a' h' => h a' (List.mem_cons_of_mem _ h')), List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- `P` holds for at most `m` things. -/
def AtMost {α} (P : α → Prop) (m : Nat) : Prop := ∃ l : List α, l.length ≤ m ∧ ∀ x, P x → x ∈ l

theorem AtMost.mono {α} {P Q : α → Prop} {m k} (h : AtMost P m) (hk : m ≤ k) (hq : ∀ x, Q x → P x) :
    AtMost Q k := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, Nat.le_trans h1 hk, fun x hx => h2 x (hq x hx)⟩

theorem AtMost.or {α} {P Q : α → Prop} {m k} (h : AtMost P m) (h' : AtMost Q k) :
    AtMost (fun x => P x ∨ Q x) (m + k) := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h1', h2'⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun x hx => List.mem_append.2 ?_⟩
  exact hx.elim (fun h => Or.inl (h2 x h)) (fun h => Or.inr (h2' x h))

theorem AtMost.none {α} {P : α → Prop} (h : ∀ x, ¬ P x) : AtMost P 0 :=
  ⟨[], Nat.le_refl _, fun x hx => absurd hx (h x)⟩

theorem AtMost.image {α β γ} {P : α → Prop} {m} (h : AtMost P m) (L : List β) (f : α → β → γ) :
    AtMost (fun y => ∃ x, P x ∧ ∃ v ∈ L, y = f x v) (L.length * m) := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.bind (fun x => L.map (f x)), ?_, ?_⟩
  · rw [length_bind_const _ L.length (fun a _ => by simp), Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h1
  · rintro y ⟨x, hx, v, hv, rfl⟩
    exact List.mem_bind.2 ⟨x, h2 x hx, List.mem_map_of_mem _ hv⟩

theorem AtMost.le {α} {P : α → Prop} {m} (h : AtMost P m) {l : List α} (hn : Nodup l)
    (hl : ∀ x ∈ l, P x) : l.length ≤ m := by
  obtain ⟨r, h1, h2⟩ := h
  exact Nat.le_trans (nodup_length_le hn (fun x hx => h2 x (hl x hx))) h1

end Kilominx
