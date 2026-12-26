module
public import LeapsInBounds.Proofs.ThreeColorSixTransport
public import LeapsInBounds.Proofs.ThreeColorSixOrders
import all LeapsInBounds.Proofs.ThreeColorSixTransport
import all LeapsInBounds.Proofs.ThreeColorSixOrders
import all LeapsInBounds.Proofs.ThreeColorSixOrderFacts
import all LeapsInBounds.Proofs.ThreeColorSixEval
import all LeapsInBounds.Proofs.ThreeColorSixFactor
import all LeapsInBounds.Proofs.ThreeColorLocalSix
import Mathlib.Tactic.Ring
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six

lemma dot_eq (a b n : ℕ) : dot a b n = ∑ k ∈ range n, coeff a k * coeff b k := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,sum_range_succ,ih]

lemma pair_eq (r i j : ℕ) :
    26 * gram factor r i j + gram factor r i i +
    (26 * gram factor r j i + gram factor r j j) = pair r i j := by
  have sym : gram factor r j i = gram factor r i j := by
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [sym]
  by_cases h : index r = 0
  · simp only [pair,gram,factor,h,ite_true,mul_zero,sum_const_zero,add_zero]
  simp only [pair,gram,factor,ite_eq_right h,dot_eq]
  ring

variable {C : Coloring} {e : Fin 6 ↪ V} {g : Graph}

lemma one (h : Agrees C e g) (t : Order) (ht : t ∈ orders) :
    contribution factor C (univ.map e) (lift4 e (front t)) = term g t := by
  obtain ⟨hd,hn,hr⟩ := orderFacts t ht
  have xy := e.injective.ne hn
  unfold contribution
  rw [rest_eq e t ht,sum_pair xy]
  simp only [erase_insert (notMem_singleton.mpr xy), erase_insert_of_ne xy,
    erase_singleton,insert_empty_eq,sum_singleton]
  rw [pair_eq]
  rcases t with ⟨a,b,c,d,x,y⟩
  simp only [last,front,distinct] at hd hr
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hd
  obtain ⟨xa,xb,xc,xd⟩ := (hr x).mpr (.inl rfl)
  obtain ⟨ya,yb,yc,yd⟩ := (hr y).mpr (.inr rfl)
  simp only [lift4,front,last,rootCode,tagCode,term,h _ _ ab,h _ _ ac,h _ _ ad,
    h _ _ bc,h _ _ bd,h _ _ cd,h _ _ xa.symm,h _ _ xb.symm,h _ _ xc.symm,h _ _ xd.symm,
    h _ _ ya.symm,h _ _ yb.symm,h _ _ yc.symm,h _ _ yd.symm]

public theorem totalEq (h : Agrees C e g) :
    (∑ p ∈ roots (univ.map e), contribution factor C (univ.map e) p) = total g := by
  rw [roots_eq,List.sum_toFinset _ (orderNodup.map (liftInj e)),List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t ht => one h t ht)

end LeapsInBounds.Proofs.ThreeColorFlag.Six
