import Kilominx.Fast
import Kilominx.Count
/-! # The count, as a program

Positions of the five tracked pieces are counted up to rotating the puzzle and up to turning the goal face,
which leaves about 1.5 million of them. For each, for each set of faces `p` used by the layer before
and for each cost `b`, the table holds the number of normal forms of cost at most `b` that end in a goal. -/
namespace Kilominx
set_option compiler.extract_closed false

/-- Sets of commuting faces are numbered `0 .. 67`, and `68` stands for "no layer before".
Layer `64 s + k` is the `k`-th layer that uses the faces of set `s`. -/
structure Tb where
  /-- where layer `i` sends sticker `q`: entry `60 i + q` -/
  im : Array Nat
  /-- cost of a layer -/
  co : Array Nat
  /-- number of layers of a set -/
  nk : Array Nat
  /-- entry `69 s + p` is 1 if a layer of set `s` may follow one of set `p` -/
  lk : Array Nat
  /-- `spin g q`: entry `60 g + q` -/
  sp : Array Nat
  /-- what a rotation of the puzzle does to sets: entry `69 g + s` -/
  cs : Array Nat
  /-- what it does to layers: entry `4352 g + i`, and back -/
  cj : Array Nat
  ci : Array Nat

def supOf (l : List Nat) : List Bool := l.map fun i => !Nat.beq i 0
def idxOf {α : Type} [BEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: l => if a == b then 0 else idxOf a l + 1

/-- The sets of faces, and the layers of each. -/
def groups : List (List Bool × List (List Nat)) :=
  let sets := layers.foldl (fun L l => if L.contains (supOf l) then L else L ++ [supOf l]) []
  sets.map fun s => (s, layers.filter fun l => supOf l == s)
/-- The number of a layer. -/
def enc (G : List (List Bool × List (List Nat))) (l : List Nat) : Nat :=
  let s := idxOf (supOf l) (G.map Prod.fst)
  64 * s + idxOf l (G.getD s ([], [])).2

def piece (q : Nat) : Nat := min q (min (mate q) (mate (mate q)))

def mkTb (G : List (List Bool × List (List Nat))) : Tb :=
  let none := List.replicate 12 0
  let lay := Array.ofFn (n := 4352) fun i => ((G.getD (i.val / 64) ([], [])).2.getD (i.val % 64) none)
  let im := buildA (4352 * 60) fun i => ev (layerOf (lay.getD (i / 60) none)) faces (i % 60)
  let co := buildA 4352 fun i => lcost (layerOf (lay.getD i none)) faces
  let nk := buildA 68 fun s => (G.getD s ([], [])).2.length
  let lk := buildA (68 * 69) fun i => if i % 69 = 68 then 1 else
    if linked (layerOf (lay.getD (64 * (i / 69)) none)) (layerOf (lay.getD (64 * (i % 69)) none)) then 1 else 0
  let sp := buildA 3600 fun i => spin (i / 60) (i % 60)
  -- where a rotation sends a face
  let fc := fun g f => rd sp (60 * g + 5 * f) / 5
  let mv := fun g (l : List Nat) => faces.map fun f => l.getD (idxOf f (faces.map (fc g))) 0
  let cj := buildA (60 * 4352) fun i => let j := i % 4352
    if j % 64 < rd nk (j / 64) then enc G (mv (i / 4352) (lay.getD j none)) else 0
  let cs := buildA (60 * 69) fun i => if i % 69 = 68 then 68 else rd cj (4352 * (i / 69) + 64 * (i % 69)) / 64
  let ci := up (fun i A => let j := i % 4352
    if j % 64 < rd nk (j / 64) then A.setD (4352 * (i / 4352) + rd cj i) j else A) (60 * 4352) 0 (mkArray (60 * 4352) 0)
  { im, co, nk, lk, sp, cs, cj, ci }

/-- The five tracked pieces again, each seen by its sticker on the goal face, and where the hardest class wants them. -/
def slots5 : List Nat := [4, 0, 1, 2, 3]
def target5 : List Nat := [4, 25, 19, 51, 44]
/-- Where the tracked pieces have to arrive: the five places of the goal face, in any orientation of the puzzle. -/
def goals : List (List Nat) := (List.range 60).map fun g => slots5.map (spin g)
def rotl : List Nat → List Nat
  | [] => []
  | a :: l => l ++ [a]
def rotN : Nat → List Nat → List Nat
  | 0, x => x
  | j + 1, x => rotN j (rotl x)

/-! ## Representatives -/
structure Reps where
  /-- `64 r + g`: rotation `g` and some shift lead to representative `r` -/
  nf : Array Nat
  /-- the five stickers, base 64 -/
  rs : Array Nat
def five (c : Nat) : List Nat := [c / 16777216, c / 262144 % 64, c / 4096 % 64, c / 64 % 64, c % 64]
def pack (x : List Nat) : Nat := x.foldl (fun s q => 64 * s + q) 0
def code4 (a b c d : Nat) : Nat := ((a * 60 + b) * 60 + c) * 60 + d
def home : Nat := 4
def of4 (y : Nat) : List Nat := [home, y / 216000, y / 3600 % 60, y / 60 % 60, y % 60]
/-- Five stickers of five different pieces. -/
def fits5 (P : Array Nat) (x : List Nat) : Bool := match x.map (rd P) with
  | [a, b, c, d, e] => a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e
  | _ => false
def pieces (_ : Unit) : Array Nat := buildA 60 piece
def mkReps (T : Tb) (P : Array Nat) : Reps := up (fun y ⟨nf, rs⟩ =>
    if rd nf y = 0 && fits5 P (of4 y) then
      let r := rs.size
      let z := Runtime.markPersistent (of4 y)
      ⟨up (fun j A =>
        let x := rotN j z
        let g := x.getD 0 0
        let u := fun i => rd T.sp (60 * g + x.getD i 0)
        A.setD (code4 (u 1) (u 2) (u 3) (u 4)) (64 * r + u ((5 - j) % 5))) 5 0 nf, rs.push (pack z)⟩
    else ⟨nf, rs⟩) 12960000 0 ⟨mkArray 12960000 0, #[0]⟩

/-! ## The count -/
/-- Where the table keeps the value for the stickers `a0 .. a4` and the set `p`. -/
@[inline] def place (T : Tb) (nf : Array Nat) (p a0 a1 a2 a3 a4 : Nat) : Nat :=
  let u := 60 * a0
  let v := rd nf (code4 (rd T.sp (u + a1)) (rd T.sp (u + a2)) (rd T.sp (u + a3)) (rd T.sp (u + a4)))
  v / 64 * 69 + rd T.cs (69 * (v % 64) + rd T.cs (69 * a0 + p))
/-- Tables for the costs `b - 1 .. b - 6`. -/
structure Hist where
  h1 : Array Nat
  h2 : Array Nat
  h3 : Array Nat
  h4 : Array Nat
  h5 : Array Nat
  h6 : Array Nat
@[inline] def Hist.at (H : Hist) (c j : Nat) : Nat := match c with
  | 1 => rd H.h1 j
  | 2 => rd H.h2 j
  | 3 => rd H.h3 j
  | 4 => rd H.h4 j
  | 5 => rd H.h5 j
  | 6 => rd H.h6 j
  | _ => 0
/-- Normal forms that start with layer `i`. -/
@[inline] def term (T : Tb) (nf : Array Nat) (H : Hist) (b c0 c1 c2 c3 c4 i : Nat) : Nat :=
  let c := rd T.co i
  if c ≤ b then
    let j := 60 * i
    H.at c (place T nf (i / 64) (rd T.im (j + c0)) (rd T.im (j + c1)) (rd T.im (j + c2)) (rd T.im (j + c3)) (rd T.im (j + c4)))
  else 0
def sums (T : Tb) (nf : Array Nat) (H : Hist) (b c0 c1 c2 c3 c4 : Nat) : Array Nat :=
  Array.ofFn (n := 68) fun s => sumTo (fun k => term T nf H b c0 c1 c2 c3 c4 (64 * s.val + k)) (rd T.nk s.val)
def cell (T : Tb) (S : Array Nat) (h p : Nat) : Nat := sumTo (fun s => if rd T.lk (69 * s + p) = 1 then rd S s else 0) 68 + h
def row (T : Tb) (nf : Array Nat) (H : Hist) (b c : Nat) : Array Nat :=
  let x := five c
  let S := sums T nf H b (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0) (x.getD 4 0)
  let h := if goals.contains x then 1 else 0
  Array.ofFn (n := 69) fun p => cell T S h p.val
def table (T : Tb) (R : Reps) (H : Hist) (b : Nat) : Array Nat :=
  let rows := buildA R.rs.size fun r => row T R.nf H b (rd R.rs r)
  buildA (R.rs.size * 69) fun i => rd (rows.getD (i / 69) #[]) (i % 69)
def Hist.next (H : Hist) (A : Array Nat) : Hist := ⟨A, H.h1, H.h2, H.h3, H.h4, H.h5⟩
/-- Tables for the costs below `b`. -/
def hist (T : Tb) (R : Reps) : Nat → Hist
  | 0 => ⟨#[], #[], #[], #[], #[], #[]⟩
  | b + 1 => let H := hist T R b; H.next (table T R H b)
/-- The number of normal forms of cost at most `b` from `target5`. -/
def total (T : Tb) (R : Reps) (b : Nat) : Nat := rd (row T R.nf (hist T R b) b (pack target5)) 68
end Kilominx
