module
public import LeapsInBounds.Proofs.ThreeColorLeanBase31
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
## Four distinguished vertices and two extensions

For each ordered choice of four vertices, a flag vector assigns one integer
to each possible fifth vertex. Its squared sum can be distributed over the
six-element subsets containing the four vertices. The diagonal term has
multiplicity n - 5, since the sixth vertex is distinct from the fifth.
-/

open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag

variable {W : Type} [DecidableEq W] {S : Finset W}

/-- Weights of ordered distinct pairs, with the diagonal spread over partners. -/
public def pairWeight (a : ℤ) (v : W → ℤ) (x y : W) : ℤ :=
  a * v x * v y + v x * v x

theorem pairSum (U : Finset W) (v : W → ℤ) :
    (∑ x ∈ U, ∑ y ∈ U.erase x, pairWeight ((#U : ℤ) - 1) v x y) =
    ((#U : ℤ) - 1) * (∑ x ∈ U, v x)^2 := by
  have row (x) (hx : x ∈ U) :
      (∑ y ∈ U.erase x, pairWeight ((#U : ℤ) - 1) v x y) =
      ((#U : ℤ) - 1) * v x * ∑ y ∈ U, v y := by
    have c : (#(U.erase x) : ℤ) = (#U : ℤ) - 1 := by
      have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
      rw [card_erase_of_mem hx]
      omega
    unfold pairWeight
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,c,sum_erase_eq_sub hx]
    ring
  rw [sum_congr rfl row,← sum_mul,← mul_sum]
  ring

/-- Contribution from one fixed ordered root and one coordinate. The root
is stored as a set, since the order is already encoded in the vector. -/
public def onSix (S A : Finset W) (v : W → ℤ) (T : Finset W) : ℤ :=
  ∑ x ∈ S \ A, ∑ y ∈ (S \ A).erase x,
    if insert x (insert y A) = T then pairWeight ((#S : ℤ)-5) v x y else 0

public theorem totalOnSix {A : Finset W} (ha : A ⊆ S) (sz : #A = 4) (v : W → ℤ) :
    (∑ T ∈ S.powersetCard 6, onSix S A v T) =
      ((#S : ℤ)-5) * (∑ x ∈ S \ A, v x)^2 := by
  have c : (#S : ℤ) - 5 = (#(S \ A) : ℤ) - 1 := by
    have := card_le_card ha
    rw [card_sdiff_of_subset ha]
    omega
  unfold onSix
  rw [c,← pairSum,sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
  obtain ⟨ne,yu⟩ := mem_erase.mp hy
  obtain ⟨ys,ya⟩ := mem_sdiff.mp yu
  have good : insert x (insert y A) ∈ S.powersetCard 6 := by
    refine mem_powersetCard.mpr ⟨insert_subset xs (insert_subset ys ha),?_⟩
    rw [card_insert_of_notMem (by simp [ne.symm,xa]),card_insert_of_notMem ya,sz]
  rw [sum_ite_eq,ite_eq_left good]

public theorem flagNonnegative {ι : Type} (I : Finset ι) (A : ι → Finset W)
    (v : ι → W → ℤ) (hs : 5 ≤ #S) (h : ∀ i ∈ I, A i ⊆ S ∧ #(A i) = 4) :
    0 ≤ ∑ T ∈ S.powersetCard 6, ∑ i ∈ I, onSix S (A i) (v i) T := by
  rw [sum_comm]
  apply sum_nonneg
  intro i hi
  rw [totalOnSix (h i hi).1 (h i hi).2]
  exact Int.mul_nonneg (by omega) (sq_nonneg _)

/-- The four kinds of terms transferred between vertices, their links,
edges, and six-element sets. In an application, terms on vertices outside
the given six-set are zero. -/
public structure Prices (W : Type) where
  vertex : W → ℤ
  arc : W → W → ℤ
  shape : Finset W → W → ℤ
  pattern : Finset W → W → W → ℤ

namespace Prices

variable (p : Prices W)

public def link (S : Finset W) (x : W) : ℤ :=
  p.vertex x - (∑ y ∈ S.erase x, p.arc x y) -
    ∑ T ∈ S.powersetCard 6, p.shape T x

public def directed (S : Finset W) (x y : W) : ℤ :=
  p.arc x y - ∑ T ∈ S.powersetCard 6, p.pattern T x y

public def six (S T : Finset W) : ℤ :=
  (∑ x ∈ S, p.shape T x) + ∑ x ∈ S, ∑ y ∈ S.erase x, p.pattern T x y

lemma reverse (S : Finset W) (f : W → W → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, f y x = ∑ x ∈ S, ∑ y ∈ S.erase x, f x y := by
  simp_rw [← filter_ne',sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _ => by simp [ne_comm]

public theorem cancel (S : Finset W) :
    2 * (∑ x ∈ S, -p.vertex x) + 2 * (∑ x ∈ S, p.link S x) +
    (∑ x ∈ S, ∑ y ∈ S.erase x, (p.directed S x y + p.directed S y x)) +
    2 * (∑ T ∈ S.powersetCard 6, p.six S T) = 0 := by
  simp only [sum_add_distrib]
  rw [reverse S (p.directed S)]
  unfold directed link six
  simp only [sum_neg_distrib,sum_sub_distrib,sum_add_distrib]
  have swap :
      (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ T ∈ S.powersetCard 6, p.pattern T x y) =
      ∑ T ∈ S.powersetCard 6, ∑ x ∈ S, ∑ y ∈ S.erase x, p.pattern T x y := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap,sum_comm (s := S) (t := S.powersetCard 6)]
  ring

end Prices
end LeapsInBounds.Proofs.ThreeColorFlag
