module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.Target13Sat
inductive Var where
  | e (i j c : Nat)
  | low (x c : Nat)
  | mask (s k : Nat)
open Var
def edge (x y c : Nat) := e (min x y) (max x y) c

def start (s : Nat) := if s == 1 then 6 else 10
def matrix (s k : Nat) :=
  if s == 1 then (if k == 0 then 101255430 else if k == 1 then 33622278 else 67633410)
  else (if k == 0 then 65798 else 258)
def entry (s k i j : Nat) :=
  if (matrix s k).testBit (8*i+j) then (if s == 1 then 2 else 0) else (if s == 1 then 0 else 1)

def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 9 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else 3

structure Inputs (V : Var → Prop) : Prop where
  cover : ∀ i j, (i < j && j < 13) = true →
    ¬ V (e i j 0) → ¬ V (e i j 1) → ¬ V (e i j 2) → False
  tri : ∀ i j k c, (i < j && j < k && k < 13 && c < 3) = true →
    V (e i j c) → V (e i k c) → V (e j k c) → False
  fix : ∀ i j, (i < j && j < 13 && preset i j < 3) = true →
    ¬ V (e i j (preset i j)) → False
  dis : ∀ i j c d, (c < d && d < 3) = true → V (e i j c) → V (e i j d) → False
  pick : ∀ s, (1 ≤ s && s ≤ 2) = true →
    ¬ V (mask s 0) → ¬ V (mask s 1) → ¬ V (mask s 2) → False
  useMask : ∀ s k i j, (1 ≤ s && s ≤ 2 && k < 3 && i < j && j < (if s == 1 then 4 else 3)) = true →
    V (mask s k) → ¬ V (e (start s+i) (start s+j) (entry s k i j)) → False
  choose : ∀ x, ¬ V (low x 1) → ¬ V (low x 2) → False
  cap : ∀ x c i j k l, (x < 13 && i < j && j < k && k < l && l < 13 &&
      x != i && x != j && x != k && x != l) = true →
    V (low x c) → V (edge x i c) → V (edge x j c) → V (edge x k c) → V (edge x l c) → False
end LeapsInBounds.Proofs.Target13Sat
end
