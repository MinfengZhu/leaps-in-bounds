module
public import LeapsInBounds.Proofs.ThreeColor30
import all LeapsInBounds.Proofs.ThreeColor30
import all LeapsInBounds.Proofs.ThreeColor31Cut
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.ThreeColor31
import Mathlib.Tactic.Ring
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} [DecidableEq W] {G H K : SimpleGraph W} {S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

lemma linear78 (n d : ℤ) (h : n = 7 ∨ n = 8) :
    3*d-6 ≤ (n-1)*(n-2)-3*d*(n-1-d) := by
  have a : 0 ≤ (d-3)*(d-4) := by
    rcases le_or_gt d 3 with l|l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have b := sq_nonneg (d-4)
  rcases h with rfl|rfl <;> ring_nf at a b ⊢ <;> omega

lemma side78 (p : Paint G H K S) (k : Avoid K S 4) {w} (hw : w ∈ S)
    (h : D G S w = 7 ∨ D G S w = 8) :
    3*M K (N G S w) - 6*D G S w ≤ side G H K S w ∧
    3*M K (N G S w) + 6*(∑ x ∈ N G S w, D K (N H S w) x) - 18*D G S w ≤
      side G H K S w := by
  have a : N G S w ⊆ S := filter_subset _ _
  have base := internalLinear 3 6 (p.sub a).h
    (fun _ _ i j ne => (p.cov (a i) (a j) ne).resolve_left
      (p.g hw (a i) (a j) (mem_filter.mp i).2 (mem_filter.mp j).2)) p.hk
    (fun d => linear78 _ d h)
  have low := sum_le_sum (s := N G S w) (fun x hx => (sideVertex p k hw hx).2)
  have pos : 0 ≤ ∑ x ∈ N G S w, M K (N K (N H S w) x) :=
    sum_nonneg (fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at low
  unfold side
  rw [sum_add_distrib,← mul_sum]
  change 2 * _ - D G S w * 4 ≤ _ at low
  change 3 * _ - 6 * D G S w ≤ _ at base
  omega

lemma sideCut78 (p : Paint G H K S) (k : Avoid K S 4) {w} (hw : w ∈ S)
    (a : D G S w = 7) (b : D H S w = 8) :
    3*(M K S - 2*(∑ z ∈ N K S w, D K S z) + M K (N K S w)) - 174 ≤
      side G H K S w + side H G K S w := by
  have l := (side78 p k hw (.inl a)).2
  have r := (side78 p.flip k hw (.inr b)).1
  have line {G H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
      (q : Paint G H K S) : (∑ x ∈ N G S w, (D K S x - B K S w x)) =
      M K (N G S w) + ∑ x ∈ N G S w, D K (N H S w) x := by
    unfold M
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => by have := (sideVertex q k hw hx).1; omega
  have cross : (∑ x ∈ N G S w, D K (N H S w) x) = ∑ x ∈ N H S w, D K (N G S w) x := by
    simp only [ds]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Es K _ _
  rw [← cut p hw,line p,line p.flip,← cross]
  omega

def full14 (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) :=
  (N K S x).filter fun y => 5 ≤ B K S x y


lemma sparse14 (p : Paint G H K S) (k : Avoid K S 4) {x} (hx : x ∈ S)
    (d : D K S x = 14) (few : #(full14 K S x) ≤ 6) :
    credit30 K S x ≤ 0 ∧ M K (N K S x) ≤ 62 := by
  have sub := p.sub (filter_subset (K.Adj x) S)
  have line (y) (hy : y ∈ N K S x) :
      B K S x y * B K S x y - 6 * D K (N K S x) y ≤
        (if 5 ≤ B K S x y then (3:ℤ) else 0) - 8 ∧
      D K (N K S x) y ≤ (if 5 ≤ B K S x y then (1:ℤ) else 0) + 4 := by
    have r : D K S x - 11 ≤ B K S x y ∧ B K S x y ≤ 5 := size3 sub (totN k hx) hy
    change B K S x y * B K S x y - 6 * B K S x y ≤ _ ∧ B K S x y ≤ _
    rcases (show B K S x y = 3 ∨ B K S x y = 4 ∨ B K S x y = 5 by omega) with h|h|h <;>
      rw [h] <;> decide
  have l := sum_le_sum fun y hy => (line y hy).1
  have r := sum_le_sum fun y hy => (line y hy).2
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at l r
  unfold full14 at few
  unfold credit30
  dsimp only
  rw [d]
  unfold M
  change (#(N K S x) : ℤ) = 14 at d
  omega

variable [Fintype W]

/-- If no vertex has green degree 13, some green 14-link has at least
seven vertices of internal green degree five. -/
lemma dense14 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 30)
    (lo : ∀ w ∈ S, 14 ≤ D K S w) :
    ∃ w ∈ S, D K S w = 14 ∧ 7 ≤ #(full14 K S w) := by
  by_contra! few
  have nonpos (x) (hx : x ∈ S) : credit30 K S x ≤ 0 := by
    by_cases h : D K S x = 14
    · exact (sparse14 p k hx h (Nat.le_of_lt_succ (few x hx h))).1
    have := (creditCap30 p k sz hx).1
    have := lo x hx
    omega
  have reg (x) (hx : x ∈ S) : D K S x = 14 := by
    by_contra ne
    have neg : credit30 K S x < 0 := by
      have := (creditCap30 p k sz hx).1
      have := lo x hx
      omega
    have lt : ∑ y ∈ S, credit30 K S y < ∑ _y ∈ S, (0:ℤ) :=
      sum_lt_sum nonpos ⟨x,hx,neg⟩
    simp only [sum_const_zero] at lt
    exact (credit30Sum p k sz).not_gt lt
  have total : M K S = 420 := by
    unfold M
    rw [sum_congr rfl reg,sum_const,sz]
    decide
  have strict (x) (hx : x ∈ S) :
      M K (N K S x) * 30 - 3*(M K (N K S x)*D K S x) +
        3*(∑ y ∈ N K S x, B K S x y * B K S x y) <
      side G H K S x + side H G K S x := by
    have h := reg x hx
    obtain ⟨cr,cap⟩ := sparse14 p k hx h (Nat.le_of_lt_succ (few x hx h))
    have neighbors : (∑ z ∈ N K S x, D K S z) = 196 := by
      rw [sum_congr (rfl : N K S x = N K S x) (fun z hz => reg z (mem_filter.mp hz).1),sum_const,nsmul_eq_mul]
      change D K S x * 14 = _
      rw [h]
      decide
    have a := (degreeBounds30 p k sz hx).2
    have b := (degreeBounds30 p.flip k sz hx).2
    have t : D G S x + D H S x + D K S x = 29 := by
      have := p.total hx
      unfold D
      omega
    have lower : 3*(M K S - 2*(∑ z ∈ N K S x, D K S z) + M K (N K S x)) - 174 ≤
        side G H K S x + side H G K S x := by
      by_cases g : D G S x = 7
      · exact sideCut78 p k hx g (by omega)
      rw [add_comm (side G H K S x)]
      exact sideCut78 p.flip k hx (by omega) (by omega)
    unfold credit30 at cr
    dsimp only at cr
    rw [h] at cr ⊢
    omega
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < #S)) strict
  have hi := (totalSides p).trans (upperMiss (K := K) (S := S))
  rw [zfirst,zfirst,zpair,sz] at hi
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at lt hi
  exact hi.not_gt lt

open ThreeColorRamsey

public def manyFive (C : Fin 30 → Fin 30 → Fin 3) (x : Fin 30) :=
  7 ≤ #((nbr30 C 2 x).filter fun y => 5 ≤ #((nbr30 C 2 x) ∩ (nbr30 C 2 y)))

public theorem denseNecessary30 (C : Fin 30 → Fin 30 → Fin 3)
    (r : ¬ HasMonoClique 30 C 0 3) (b : ¬ HasMonoClique 30 C 1 3)
    (g : ¬ HasMonoClique 30 C 2 4) :
    ∃ x, (#(nbr30 C 0 x) = 8 ∧ #(nbr30 C 1 x) = 8 ∧ #(nbr30 C 2 x) = 13) ∨
      (#(nbr30 C 2 x) = 14 ∧ manyFive C x ∧
        ((#(nbr30 C 0 x) = 7 ∧ #(nbr30 C 1 x) = 8) ∨
         (#(nbr30 C 0 x) = 8 ∧ #(nbr30 C 1 x) = 7))) := by
  let inst (i : Fin 3) : DecidableRel (colorGraph C i).Adj :=
    fun x y => inferInstanceAs (Decidable (x ≠ y ∧ C (min x y) (max x y) = i))
  have avoid (i : Fin 3) (m : ℕ) (hm : ¬ HasMonoClique 30 C i m) :
      Avoid (colorGraph C i) univ m := by
    intro T _ cl
    apply hm
    refine ⟨T, cl.2, ?_⟩
    intro x hx y hy lt
    have e : C (min x y) (max x y) = i := (cl.1 hx hy lt.ne).2
    rwa [min_eq_left lt.le, max_eq_right lt.le] at e
  have p : Paint (colorGraph C 0) (colorGraph C 1) (colorGraph C 2) univ := by
    refine ⟨?_,?_,?_,?_,NoTri.ofAvoid (avoid _ _ r),NoTri.ofAvoid (avoid _ _ b)⟩
    · intro x y _ _ ne
      have e : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      exact (e (C (min x y) (max x y))).imp (And.intro ne)
        (Or.imp (And.intro ne) (And.intro ne))
    all_goals
      intro x y h j
      have z := h.2.symm.trans j.2
      revert z
      decide
  have sz : #(univ : Finset (Fin 30)) = 30 := by simp
  have bounds (x) : #(nbr30 C 0 x) ≤ 8 ∧ #(nbr30 C 1 x) ≤ 8 ∧
      #(nbr30 C 0 x) + #(nbr30 C 1 x) + #(nbr30 C 2 x) = 29 := by
    have t := p.total (mem_univ x)
    have a := (degreeBounds30 p (avoid _ _ g) sz (mem_univ x)).2
    have u := (degreeBounds30 p.flip (avoid _ _ g) sz (mem_univ x)).2
    change (#(nbr30 C 0 x) : ℤ) ≤ 8 at a
    change (#(nbr30 C 1 x) : ℤ) ≤ 8 at u
    change #(nbr30 C 0 x) + #(nbr30 C 1 x) + #(nbr30 C 2 x) = _ at t
    omega
  by_cases low : ∃ x, #(nbr30 C 2 x) = 13
  · obtain ⟨x,e⟩ := low
    have := bounds x
    exact ⟨x,.inl (by omega)⟩
  push Not at low
  obtain ⟨x,_,d,f⟩ := dense14 p (avoid _ _ g) sz (by
    intro x _
    change 14 ≤ (#(nbr30 C 2 x) : ℤ)
    have := bounds x
    have := low x
    omega)
  change (#(nbr30 C 2 x) : ℤ) = 14 at d
  have := bounds x
  refine ⟨x,.inr ⟨by omega,?_,by omega⟩⟩
  have line (y) : B (colorGraph C 2) univ x y =
      (#((nbr30 C 2 x) ∩ (nbr30 C 2 y)) : ℤ) := by
    unfold B D
    congr 2
    ext z
    simp only [N,nbr30,mem_filter,mem_inter,mem_univ,true_and]; rfl
  unfold full14 at f
  simp only [line,show ∀ z : ℕ, (5 ≤ (z : ℤ)) ↔ 5 ≤ z from fun z => by omega] at f
  exact f

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
