module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.Link13Sat
inductive Var where
  | e (i j c : Nat)
  | low (x c : Nat)
open Var
def edge (x y c : Nat) := e (min x y) (max x y) c

def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 10 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else if 6 ≤ i && j ≤ 10 then (if Nat.testBit 51842713862 (8*(i-6)+(j-6)) then 2 else 0)
  else 3

structure Inputs (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < 13) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < 13 && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < 13 && preset i j < 3) = true →
    ¬ V (e i j (preset i j)) → False
  pick : ∀ x, ¬ V (low x 0) → ¬ V (low x 1) → ¬ V (low x 2) → False
  cap : ∀ x c i j k l, (x < 13 && i < j && j < k && k < l && l < 13 &&
      x != i && x != j && x != k && x != l) = true →
    V (low x c) → V (edge x i c) → V (edge x j c) → V (edge x k c) → V (edge x l c) → False
end LeapsInBounds.Proofs.Link13Sat
end
