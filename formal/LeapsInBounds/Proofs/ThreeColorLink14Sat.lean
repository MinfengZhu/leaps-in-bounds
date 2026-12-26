module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.Link14Sat
inductive Var where
  | e (i j c : Nat)
open Var

/-- A root with color degrees 5, 4, 4. The last two parts induce
a matching in color 2 and a square in color 0 respectively. -/
def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 9 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else if 6 ≤ i && j ≤ 9 then (if Nat.testBit 67633410 (8*(i-6)+(j-6)) then 2 else 0)
  else if 10 ≤ i then (if Nat.testBit 101255430 (8*(i-10)+(j-10)) then 0 else 1)
  else 3

structure Inputs (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < 14) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < 14 && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < 14 && preset i j < 3) = true →
    ¬ V (e i j (preset i j)) → False
end LeapsInBounds.Proofs.Link14Sat
end
