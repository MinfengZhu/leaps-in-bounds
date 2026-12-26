module
import all LeapsInBounds.Proofs.ThreeColorLeanBase31
public import LeapsInBounds.Proofs.ThreeColorFlagReduction
import all LeapsInBounds.Proofs.ThreeColorFlagReduction
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlag
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag

public abbrev Root := V × V × V × V

public def support (p : Root) : Finset V :=
  {p.1,p.2.1,p.2.2.1,p.2.2.2}

public def roots (S : Finset V) : Finset Root :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter fun p => #(support p) = 4

public def rootCode (C : Coloring) (p : Root) : ℕ :=
  let (a,b,c,d) := p
  (edgeColor C a b).val + 3*(edgeColor C a c).val + 9*(edgeColor C a d).val +
  27*(edgeColor C b c).val + 81*(edgeColor C b d).val + 243*(edgeColor C c d).val

public def tagCode (C : Coloring) (p : Root) (x : V) : ℕ :=
  let (a,b,c,d) := p
  (edgeColor C a x).val + 3*(edgeColor C b x).val +
  9*(edgeColor C c x).val + 27*(edgeColor C d x).val

public abbrev Factor := ℕ → ℕ → ℕ → ℤ

public def component (F : Factor) (C : Coloring) (q : Root × ℕ) (x : V) : ℤ :=
  F (rootCode C q.1) (tagCode C q.1 x) q.2

public def gram (F : Factor) (r i j : ℕ) : ℤ :=
  ∑ k ∈ range 18, F r i k * F r j k

public def contribution (F : Factor) (C : Coloring) (T : Finset V) (p : Root) : ℤ :=
  ∑ x ∈ T \ support p, ∑ y ∈ (T \ support p).erase x,
    (26 * gram F (rootCode C p) (tagCode C p x) (tagCode C p y) +
      gram F (rootCode C p) (tagCode C p x) (tagCode C p x))

lemma inRoots (T : Finset V) (p : Root) :
    p ∈ roots T ↔ support p ⊆ T ∧ #(support p) = 4 := by
  rw [roots,mem_filter]
  simp only [mem_product,support,insert_subset_iff,singleton_subset_iff]

lemma within (T A : Finset V) (ht : #T = 6) (ha : #A = 4) (v : V → ℤ) :
    onSix univ A v T = if A ⊆ T then
      ∑ x ∈ T \ A, ∑ y ∈ (T \ A).erase x, pairWeight 26 v x y else 0 := by
  unfold onSix
  have size : (#(univ : Finset V) : ℤ) - 5 = 26 := by simp [V]
  rw [size]
  by_cases s : A ⊆ T
  · rw [ite_eq_left s]
    have sub : T \ A ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    rw [← sum_subset sub]
    · apply sum_congr rfl
      intro x hx
      rw [← sum_subset (erase_subset_erase x sub)]
      · apply sum_congr rfl
        intro y hy
        obtain ⟨xt,xa⟩ := mem_sdiff.mp hx
        obtain ⟨ne,t⟩ := mem_erase.mp hy
        obtain ⟨yt,ya⟩ := mem_sdiff.mp t
        have e : insert x (insert y A) = T := by
          apply eq_of_subset_of_card_le (insert_subset xt (insert_subset yt s))
          rw [card_insert_of_notMem (by simp [ne.symm,xa]),card_insert_of_notMem ya,ht,ha]
        rw [ite_eq_left e]
      · intro y i j
        rw [ite_eq_right]
        intro e
        apply j
        exact mem_erase.mpr ⟨(mem_erase.mp i).1,mem_sdiff.mpr
          ⟨by rw [← e];simp,(mem_sdiff.mp (mem_erase.mp i).2).2⟩⟩
    · intro x i j
      apply sum_eq_zero
      intro y _
      rw [ite_eq_right]
      intro e
      exact j (mem_sdiff.mpr ⟨by rw [← e];simp,(mem_sdiff.mp i).2⟩)
  · rw [ite_eq_right s]
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    rw [ite_eq_right]
    intro e
    exact s (by rw [← e];exact (subset_insert _ _).trans (subset_insert _ _))

lemma gramTotal (F : Factor) (C : Coloring) (T : Finset V) (ht : #T = 6) :
    (∑ q ∈ roots univ ×ˢ range 18, onSix univ (support q.1) (component F C q) T) =
    ∑ p ∈ roots T, contribution F C T p := by
  rw [sum_product]
  have mono (A B : Finset V) (ab : A ⊆ B) : roots A ⊆ roots B := by
    intro p hp
    rw [inRoots] at hp ⊢
    exact ⟨hp.1.trans ab,hp.2⟩
  have sub := mono T univ (subset_univ _)
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨s,h⟩ := (inRoots T p).mp hp
    simp only [within _ _ ht h,ite_eq_left s]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [pairWeight,component,gram,sum_add_distrib,mul_sum,mul_assoc]
  · intro p hp out
    have h := ((inRoots univ p).mp hp).2
    have s : ¬support p ⊆ T := fun j => out ((inRoots T p).mpr ⟨j,h⟩)
    simp [within _ _ ht h,s]

public def localTotal (C : Coloring) (T : Finset V) : ℤ :=
  (∑ x ∈ T, if ∀ y ∈ T.erase x, edgeColor C x y = 2 then greenShape C (T.erase x) else 0) +
  ∑ x ∈ T, ∑ y ∈ T.erase x, tablePattern weight31 C ((T.erase x).erase y) x y

lemma totalEq (C : Coloring) (T : Finset V) :
    (charges C (greenShape C) (tablePattern weight31 C)).six univ T = localTotal C T := by
  unfold Prices.six localTotal
  simp only [charges]
  apply congrArg₂ (· + ·)
  · rw [← sum_subset (subset_univ T)]
    · apply sum_congr rfl
      intro x hx
      have eq : T.erase x ⊆ ThreeColorRamseyRecurrence.nbr31 C 2 x ↔
          ∀ y ∈ T.erase x, edgeColor C x y = 2 :=
        ⟨fun h _ hy => (mem_filter.mp (h hy)).2.2,
          fun h _ hy => mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hy).1.symm,h _ hy⟩⟩
      simp [hx,eq]
    · intro x _ out
      simp [out]
  · rw [← sum_subset (subset_univ T)]
    · apply sum_congr rfl
      intro x hx
      rw [← sum_subset (erase_subset_erase x (subset_univ T))]
      · exact sum_congr rfl fun y hy => ite_eq_left ⟨hx,(mem_erase.mp hy).2⟩
      · intro y i j
        exact ite_eq_right fun h => j (mem_erase.mpr ⟨(mem_erase.mp i).1,h.2⟩)
    · intro x _ out
      simp [out]

public def SixEstimate (F : Factor) : Prop :=
  ∀ C, Avoids31 C → ∀ T : Finset V, #T = 6 →
    -9000000000000 + (∑ p ∈ roots T, contribution F C T p) ≤ localTotal C T

public theorem upperOfChecks (F : Factor) (h : LinkEstimate) (k : SixEstimate F) :
    LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 4 31 := by
  have size (T : Finset V) : ∀ q ∈ roots T ×ˢ range 18, #(support q.1) = 4 := by
    intro q hq
    exact ((inRoots T q.1).mp (mem_product.mp hq).1).2
  refine fromLocalEstimates (roots univ ×ˢ range 18) (fun q => support q.1)
    (component F) (size univ) h ?_
  intro C hC T ht
  rw [gramTotal F C T ht,totalEq]
  exact k C hC T ht

end LeapsInBounds.Proofs.ThreeColorFlag
