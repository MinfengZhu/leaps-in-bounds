module
public import LeapsInBounds.Proofs.SatSolve
public meta import LeapsInBounds.Proofs.SatSolve
@[expose] public section
namespace LeapsInBounds.Proofs.Catalog14Sat
inductive Var where
  | e (i j c : Nat)
  | arm (x c d : Nat)
open Var SatKernel
def edge (x y c : Nat) := e (min x y) (max x y) c
def preset (i j : Nat) : Nat :=
  if i == 0 then (if j ≤ 5 then 0 else if j ≤ 10 then 1 else 2)
  else if j ≤ 5 then (if Nat.testBit 51842713862 (8*(i-1)+(j-1)) then 1 else 2)
  else if 6 ≤ i && j ≤ 10 then (if Nat.testBit 51842713862 (8*(i-6)+(j-6)) then 2 else 0)
  else if 11 ≤ i then (if Nat.testBit 258 (8*(i-11)+(j-11)) then 0 else 1)
  else 3

/-- The remaining graph, packed in two bits per entry. Diagonal entries
are 3, so any labeling matching real edges has distinct images. -/
def template (i j : Nat) : Nat := (8359096310990939606153442657350470506750369809127954536117279097993105875211559590436302840499685004079473095553165355 >>> (2*(14*i+j))) % 4

def tint (k a : Nat) : Nat :=
  if a == 3 then 3 else if k < 3 then (k+a)%3 else (k+3-a)%3

def label (p i : Nat) : Nat := ((p >>> (4*i)) % 16) % 14

def pairs : List (Nat × Nat) :=
  (List.range 14).flatMap fun i => ((List.range 14).filter (fun j => i < j)).map (i, ·)

def forbid (p k : Nat) := pairs.map fun (i,j) =>
  (false, e i j (tint k (template (label p i) (label p j))))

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
  reject : ∀ p k, Refutes V (forbid p k)
end LeapsInBounds.Proofs.Catalog14Sat
end
