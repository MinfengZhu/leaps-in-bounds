module
public import LeapsInBounds.Proofs.ThreeColorFlagCount
import all LeapsInBounds.Proofs.ThreeColorFlagCount
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag

@[expose] public def upTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k+1 => upTo f k + f (k+1)

lemma sumRange (f : ℕ → ℤ) (k : ℕ) :
    upTo f k = ∑ i ∈ range (k+1), f i := by
  induction k with
  | zero => simp [upTo]
  | succ k ih => rw [upTo,ih,sum_range_succ _ (k+1)]

@[expose] public def quick (m key : ℕ → ℕ) (f : ℕ → ℤ) : List ℕ → ℕ → ℕ → ℤ
  | [], k, s => if k = 0 then f s else 0
  | t :: ts, k, s =>
    if k = 0 then f s else
    if m t = 0 then quick m key f ts k s else
    upTo (fun j => if j > m t then 0 else ((m t).choose j : ℤ) *
      quick m key f ts (k-j) (s + j * key t)) k

lemma quickZero (m key : ℕ → ℕ) (f : ℕ → ℤ) (ts : List ℕ) (s) :
    quick m key f ts 0 s = f s := by cases ts <;> simp [quick]

public theorem quickEq (m key : ℕ → ℕ) (f : ℕ → ℤ) (ts : List ℕ) (k s : ℕ) :
    quick m key f ts k s = countEval m key f ts k s := by
  induction ts generalizing k s with
  | nil => rfl
  | cons t ts ih =>
    rw [quick,countEval]
    split
    next h =>
      subst k
      simp [← ih,quickZero]
    split
    next h =>
      rw [ih,sum_eq_single 0]
      · simp
      · intro j _ ne
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · simp
    rw [sumRange]
    apply sum_congr rfl
    intro j _
    split
    next a =>
      rw [Nat.choose_eq_zero_of_lt a]
      simp
    next => rw [ih]

end LeapsInBounds.Proofs.ThreeColorFlag
