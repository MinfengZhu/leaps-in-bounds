module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.LargeSat
inductive Var where
  | e (i j c : Nat)
open Var SatKernel
def preset (m : Nat) (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 10 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else if 6 ≤ i && j ≤ 10 then (if Nat.testBit 51842713862 (8*(i-6)+(j-6)) then 2 else 0)
  else if 11 ≤ i then (if m.testBit (8*(i-11)+(j-11)) then 0 else 1)
  else 3

def code (n b : Nat) : Nat :=
  if n = 15 then (if b = 0 then 2283708097155360788376772958973826102629385229632557781784076144723193067640442704549152359226260670593514692277059771499783693489824359 else 2458951888757321580878346229086541086568517150556493491724209929957308684735370038297310763914715699655133684921099399159648775571919259)
  else (if b = 0 then 10587424210128970322379345905517885106909051895092941486591597663590565084418401888212660250691541341315022007936726917211507391870450248978681616057147395 else 10506409291041896193629711975054224143330251199863793483410978613603350910859717762622149019818803534428731174339131995931730889329155548054983682359468035)

def template (n b i j : Nat) := (code n b >>> (2*(n*i+j))) % 4

def tint (k a : Nat) : Nat :=
  if a == 3 then 3 else if k < 3 then (k+a)%3 else (k+3-a)%3

def label (n p i : Nat) := ((p >>> (4*i)) % 16) % n

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (fun j => i < j)).map (i, ·)

def forbid (n b p k : Nat) := (pairs n).map fun (i,j) =>
  (false, e i j (tint k (template n b (label n p i) (label n p j))))

structure Inputs (n m : Nat) (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < n) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < n && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < n && preset m i j < 3) = true →
    ¬ V (e i j (preset m i j)) → False
  dis : ∀ i j c d, (c < d && d < 3) = true → V (e i j c) → V (e i j d) → False
  reject : ∀ b p k, Refutes V (forbid n b p k)
abbrev In0 := Inputs 15 101255430
abbrev In1 := Inputs 15 33622278
abbrev In2 := Inputs 15 67633410
abbrev In3 := Inputs 16 51842713862
end LeapsInBounds.Proofs.LargeSat
end
