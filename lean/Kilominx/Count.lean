import Kilominx.Layers
import Kilominx.Data
/-! # Short sequences that end in one class -/
namespace Kilominx

/-- The whole-puzzle rotation that carries sticker `s` to sticker `target[0]`. -/
def spin (s p : Nat) : Nat := if 60 ≤ p then p else (spins.getD s 0 / 64 ^ p) % 64

def layerOf (l : List Nat) : Layer := fun f => l.getD f 0

/-- Can face `f` (with a non-zero power) join a layer that uses powers `t` on faces `f+1, ..`? -/
def fits (f : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | g, i :: t => cond (cond (Nat.beq i 0) true (!touch f g)) (fits f (g + 1) t) false

/-- Powers of the last `j` faces that commute with each other. -/
def lays : Nat → List (List Nat)
  | 0 => [[]]
  | j + 1 => (lays j).bind fun t => ([0,1,2,3,4].filter fun i => cond (Nat.beq i 0) true (fits (11 - j) (12 - j) t)).map (· :: t)

/-- Every layer that uses at least one face. -/
def layers : List (List Nat) := (lays 12).filter fun l => isUsed (layerOf l)

def okNext (l : List Nat) : Option (List Nat) → Bool
  | none => true
  | some b => linked (layerOf l) (layerOf b)

/-- Layers of cost at most `b` in all, in the order they are applied to the tracked pieces `x`, that end in `H`. -/
def Cond (H : List Nat → Prop) : List (List Nat) → Nat → Option (List Nat) → List Nat → Prop
  | [], _, _, x => H x
  | l :: R, b, prev, x => l ∈ layers ∧ lcost (layerOf l) faces ≤ b ∧ okNext l prev = true ∧
      Cond H R (b - lcost (layerOf l) faces) (some l) (x.map (ev (layerOf l) faces))

/-! ## Every normal form is counted -/

/-- the faces `12 - j .. 11` -/
def lastFaces : Nat → List Nat
  | 0 => []
  | j + 1 => (11 - j) :: lastFaces j

theorem fits_ok {A : Layer} (hA : Valid A) {f} (hf : f < 12) (h0 : A f ≠ 0) : ∀ j, j ≤ 12 →
    fits f (12 - j) ((lastFaces j).map A) = true := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e : 12 - (j + 1) = 11 - j := by omega
    have e' : 11 - j + 1 = 12 - j := by omega
    simp only [lastFaces, List.map_cons, fits, e, e', andB]
    refine ⟨?_, ih (by omega)⟩
    cases hz : Nat.beq (A (11 - j)) 0 with
    | true => rfl
    | false =>
      have : A (11 - j) ≠ 0 := fun e => by rw [e] at hz; cases hz
      simp [hA.2 f (11 - j) hf (by omega) h0 this]

theorem lays_mem {A : Layer} (hA : Valid A) : ∀ j, j ≤ 12 → (lastFaces j).map A ∈ lays j := by
  intro j
  induction j with
  | zero => intro _; exact List.mem_singleton.2 rfl
  | succ j ih =>
    intro hj
    simp only [lays, List.mem_bind, List.mem_map, List.mem_filter]
    refine ⟨_, ih (by omega), A (11 - j), ⟨?_, ?_⟩, rfl⟩
    · have := hA.1 (11 - j)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
    · cases hz : Nat.beq (A (11 - j)) 0 with
      | true => rfl
      | false =>
        have : A (11 - j) ≠ 0 := fun e => by rw [e] at hz; cases hz
        exact fits_ok hA (by omega) this j (by omega)

def code (A : Layer) : List Nat := faces.map A

theorem layerOf_code (A : Layer) {f} (hf : f < 12) : layerOf (code A) f = A f := by
  match f, hf with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
  | k + 12, h => omega

theorem ev_congr {A B : Layer} : ∀ l : List Nat, (∀ f ∈ l, A f = B f) → ∀ p, ev A l p = ev B l p := by
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons f l ih =>
    intro h p
    simp only [ev, h f (List.mem_cons_self _ _), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
theorem lcost_congr {A B : Layer} : ∀ l : List Nat, (∀ f ∈ l, A f = B f) → lcost A l = lcost B l := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons f l ih =>
    intro h
    simp only [lcost, h f (List.mem_cons_self _ _), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem code_eq (A : Layer) : ∀ f ∈ faces, layerOf (code A) f = A f := fun _ hf => layerOf_code A (mem_faces.1 hf)
theorem ev_code (A p) : ev (layerOf (code A)) faces p = ev A faces p := ev_congr _ (code_eq A) p
theorem lcost_code (A) : lcost (layerOf (code A)) faces = lcost A faces := lcost_congr _ (code_eq A)
theorem isUsed_code (A) : isUsed (layerOf (code A)) = isUsed A := by
  simp only [isUsed, faces, List.any_cons, List.any_nil]
  rfl
theorem linked_code (A B) : linked (layerOf (code A)) (layerOf (code B)) = linked A B := rfl

theorem code_mem {A : Layer} (hA : Valid A) (hu : isUsed A = true) : code A ∈ layers :=
  List.mem_filter.2 ⟨lays_mem hA 12 (Nat.le_refl _), by rw [isUsed_code]; exact hu⟩

theorem normal_tail {U V : List Layer} (h : Normal (U ++ V)) : Normal V := by
  induction U with
  | nil => exact h
  | cons A U ih =>
    apply ih
    revert h
    show Normal (A :: (U ++ V)) → _
    cases U ++ V with
    | nil => intro _; trivial
    | cons B W => intro h; exact h.2.2

theorem cond_of_normal {H : List Nat → Prop} (x : List Nat) (b : Nat) : ∀ (R T : List Layer), Normal (R.reverse ++ T) →
    (∀ A ∈ R, Valid A) → costs R ≤ b → H (x.map (evs (R.reverse ++ T))) →
    Cond H (R.map code) b (T.head?.map code) (x.map (evs T)) := by
  intro R
  induction R generalizing b with
  | nil => intro T _ _ _ h; exact h
  | cons A R ih =>
    intro T hn hv hc hh
    rw [List.reverse_cons, List.append_assoc] at hn hh
    have hn : Normal (R.reverse ++ (A :: T)) := hn
    have hh : H (x.map (evs (R.reverse ++ (A :: T)))) := hh
    have h1 := normal_tail hn
    have hu : isUsed A = true := by cases T with
      | nil => exact h1
      | cons B T => exact h1.1
    have hl : okNext (code A) (T.head?.map code) = true := by cases T with
      | nil => rfl
      | cons B T => exact h1.2.1
    simp only [costs] at hc
    have := ih (b - lcost A faces) (A :: T) hn (fun X hX => hv X (List.mem_cons_of_mem _ hX)) (by omega) hh
    refine ⟨code_mem (hv A (List.mem_cons_self _ _)) hu, by rw [lcost_code]; omega, hl, ?_⟩
    rw [lcost_code]
    have e : (x.map (evs T)).map (ev (layerOf (code A)) faces) = x.map (evs (A :: T)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun p _ => ev_code A _)
    rw [e]; exact this

theorem costs_reverse (W : List Layer) : costs W.reverse = costs W := by
  induction W with
  | nil => rfl
  | cons A W ih => rw [List.reverse_cons, costs_append, ih]; simp only [costs]; omega

/-- Read a counted object as a map of stickers. -/
def evR (R : List (List Nat)) (p : Nat) : Nat := evs (R.reverse.map layerOf) p

theorem evs_code (W : List Layer) (p) : evs ((W.map code).map layerOf) p = evs W p := by
  induction W with
  | nil => rfl
  | cons A W ih => simp only [List.map_cons, evs, ih, ev_code]

/-- A word gives a counted object with the same sticker map. -/
theorem word_class {H : List Nat → Prop} {x : List Nat} {d} (w : List Move) (hw : Legal w) (hd : w.length ≤ d) (hh : H (x.map (actW w))) :
    ∃ R, Cond H R d none x ∧ ∀ p, evR R p = actW w p := by
  obtain ⟨W, h1, h2, h3, h4⟩ := normal_form w hw
  refine ⟨W.reverse.map code, ?_, ?_⟩
  · have := cond_of_normal (H := H) x d W.reverse [] (by simpa using h2)
      (fun A hA => h1 A (List.mem_reverse.1 hA)) (by rw [costs_reverse]; omega) (by
        have e : x.map (evs (W.reverse.reverse ++ [])) = x.map (actW w) := by
          rw [List.reverse_reverse, List.append_nil]; exact List.map_congr_left (fun p _ => h4 p)
        rw [e]; exact hh)
    have e : x.map (evs []) = x := by
      have : (evs [] : Nat → Nat) = id := rfl
      rw [this, List.map_id]
    rw [e] at this; exact this
  · intro p
    show evs ((W.reverse.map code).reverse.map layerOf) p = _
    rw [← List.map_reverse, List.reverse_reverse, evs_code, h4]

end Kilominx
