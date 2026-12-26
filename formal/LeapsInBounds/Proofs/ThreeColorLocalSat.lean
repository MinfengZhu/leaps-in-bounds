module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.BatchLocalSat
inductive Var where
  | e (i j c : Nat)
open Var

/-- A vertex, two five-cycles and a four-cycle in its last neighborhood.
The value 3 means that the edge is unconstrained. -/
def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 10 then 1 else 2)
  else if j ≤ 5 then (if j-i == 1 || j-i == 4 then 2 else 1)
  else if 6 ≤ i && j ≤ 10 then (if j-i == 1 || j-i == 4 then 2 else 0)
  else if 11 ≤ i then (if j-i == 2 then 1 else 0)
  else 3

structure Inputs (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < 15) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < 15 && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < 15 && preset i j < 3) = true →
    ¬ V (e i j (preset i j)) → False
end LeapsInBounds.Proofs.BatchLocalSat
end
