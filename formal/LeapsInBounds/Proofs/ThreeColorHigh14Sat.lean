module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.High14Sat
inductive Var where
  | e (i j c : Nat)
  | arm (x c d : Nat)
  | cnt (x c i k : Nat)
  | high (c i k : Nat)
open Var

def edge (x y c : Nat) := e (min x y) (max x y) c
def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 10 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else if 6 ≤ i && j ≤ 10 then (if Nat.testBit 51842713862 (8*(i-6)+(j-6)) then 2 else 0)
  else if 11 ≤ i then (if Nat.testBit 258 (8*(i-11)+(j-11)) then 0 else 1)
  else 3

structure Inputs (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < 14) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < 14 && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < 14 && preset i j < 3) = true →
    ¬ V (e i j (preset i j)) → False
  dis : ∀ i j c d, (c < d && d < 3) = true → V (e i j c) → V (e i j d) → False
  select : ∀ x, decide (x < 14) = true →
    ¬ V (arm x 0 1) → ¬ V (arm x 0 2) → ¬ V (arm x 1 0) → ¬ V (arm x 1 2) →
    ¬ V (arm x 2 0) → ¬ V (arm x 2 1) → False
  fork : ∀ x c d i j k, (x < 14 && c < 3 && d < 3 && i < 14 && j < k && k < 14 &&
      i != j && i != k && x != i && x != j && x != k) = true →
    V (arm x c d) → V (edge x i c) → V (edge x j c) → V (edge x k c) →
    V (edge i j d) → V (edge i k d) → False
  cnt0 : ∀ x c k, V (cnt x c 0 (k+1)) → False
  prev : ∀ x c i k, V (cnt x c (i+1) (k+1)) → ¬ V (cnt x c i k) → False
  add : ∀ x c i k, V (cnt x c (i+1) (k+1)) → ¬ V (cnt x c i (k+1)) →
    ¬ V (edge x i c) → False
  skip : ∀ x c k, V (cnt x c (x+1) (k+1)) → ¬ V (cnt x c x (k+1)) → False
  high0 : ∀ c k, V (high c 0 (k+1)) → False
  back : ∀ c i k, V (high c (i+1) (k+1)) → ¬ V (high c i k) → False
  step : ∀ c i k, V (high c (i+1) (k+1)) → ¬ V (high c i (k+1)) →
    ¬ V (cnt i c 14 5) → False
  goal : ¬ V (high 0 14 7) → ¬ V (high 1 14 7) → ¬ V (high 2 14 7) → False
end LeapsInBounds.Proofs.High14Sat
end
