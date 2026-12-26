module
import all LeapsInBounds.Proofs.ThreeColorLeanBase31
public import LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlag31
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
## Four-subset sums from the nine color-pair counts

The powers of five encode multiplicities up to four. Splitting by one
category at a time replaces sums over actual vertices by binomial factors.
-/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag

variable {W : Type} [DecidableEq W]

lemma splitSubset (S A : Finset W) (a : A ⊆ S) (k : ℕ) (f : Finset W → ℤ) :
    ∑ T ∈ S.powersetCard k, f T =
    ∑ j ∈ range (k+1), ∑ U ∈ A.powersetCard j,
      ∑ V ∈ (S \ A).powersetCard (k-j), f (U ∪ V) := by
  have into : ∀ T ∈ S.powersetCard k, #(T ∩ A) ∈ range (k+1) := by
    intro T h
    have b := card_le_card (inter_subset_left (s₁ := T) (s₂ := A))
    have := (mem_powersetCard.mp h).2
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun T => #(T ∩ A)) into f]
  apply sum_congr rfl
  intro j hj
  let P := (A.powersetCard j) ×ˢ ((S \ A).powersetCard (k-j))
  have left {T : Finset W} : (T ∩ A) ∪ (T \ A) = T := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    by_cases e : x ∈ A <;> simp [e]
  have right {u : Finset W × Finset W} (h : u ∈ P) :
      ((u.1 ∪ u.2) ∩ A, (u.1 ∪ u.2) \ A) = u := by
    obtain ⟨i,l⟩ := mem_product.mp h
    have a1 := (mem_powersetCard.mp i).1
    have a2 := (mem_powersetCard.mp l).1
    apply Prod.ext <;> ext x <;> simp only [mem_union,mem_inter,mem_sdiff]
    · exact ⟨fun ⟨r,t⟩ => r.resolve_right (fun m => (mem_sdiff.mp (a2 m)).2 t),
        fun r => ⟨.inl r,a1 r⟩⟩
    · exact ⟨fun ⟨r,t⟩ => r.resolve_left (fun m => t (a1 m)),
        fun r => ⟨.inr r,(mem_sdiff.mp (a2 r)).2⟩⟩
  trans ∑ u ∈ P, f (u.1 ∪ u.2)
  · refine sum_bij' (fun T _ => (T ∩ A,T \ A)) (fun u _ => u.1 ∪ u.2) ?_ ?_
      (fun _ _ => left) (fun _ h => right h) (fun _ _ => congrArg f left.symm)
    · intro T h
      obtain ⟨i,c⟩ := mem_filter.mp h
      obtain ⟨t,sz⟩ := mem_powersetCard.mp i
      have v := card_sdiff_add_card_inter T A
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,c⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff t (Subset.refl _),by dsimp;omega⟩⟩
    · intro u h
      obtain ⟨i,l⟩ := mem_product.mp h
      obtain ⟨a1,c1⟩ := mem_powersetCard.mp i
      obtain ⟨a2,c2⟩ := mem_powersetCard.mp l
      have d : Disjoint u.1 u.2 := disjoint_left.mpr fun _ r t => (mem_sdiff.mp (a2 t)).2 (a1 r)
      have m : (u.1 ∪ u.2) ∩ A = u.1 := congrArg Prod.fst (right h)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (a1.trans a)
        (a2.trans sdiff_subset),?_⟩,by rw [m,c1]⟩
      rw [card_union_of_disjoint d,c1,c2]
      rw [mem_range] at hj
      omega
  · exact sum_product _ _ _

/-- Sum over prescribed numbers selected from each category. -/
@[expose]
public def countEval (m key : ℕ → ℕ) (f : ℕ → ℤ) : List ℕ → ℕ → ℕ → ℤ
  | [], k, s => if k = 0 then f s else 0
  | t :: ts, k, s =>
    ∑ j ∈ range (k+1), ((m t).choose j : ℤ) * countEval m key f ts (k-j) (s + j * key t)

public theorem countByTags (S : Finset W) (tag : W → ℕ) (m key : ℕ → ℕ) (f : ℕ → ℤ)
    (ts : List ℕ) (nodup : ts.Nodup) (cover : ∀ x ∈ S, tag x ∈ ts)
    (size : ∀ t ∈ ts, #(S.filter fun x => tag x = t) = m t) (k s : ℕ) :
    (∑ T ∈ S.powersetCard k, f (s + ∑ x ∈ T, key (tag x))) =
    countEval m key f ts k s := by
  induction ts generalizing S k s with
  | nil =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using cover x hx
    subst S
    cases k with
    | zero => simp [countEval]
    | succ k =>
      have h : powersetCard (k+1) (∅ : Finset W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨u,c⟩ := mem_powersetCard.mp ht
        simp [subset_empty.mp u] at c
      simp [h,countEval]
  | cons t ts ih =>
    let A := S.filter (fun x => tag x = t)
    have a : A ⊆ S := filter_subset _ _
    have sz : #A = m t := size _ (by simp)
    have n := List.nodup_cons.mp nodup
    have cov : ∀ x ∈ S \ A, tag x ∈ ts := by
      intro x hx
      obtain ⟨i,j⟩ := mem_sdiff.mp hx
      exact (List.mem_cons.mp (cover x i)).resolve_left (fun h => j (mem_filter.mpr ⟨i,h⟩))
    have mass : ∀ u ∈ ts, #((S \ A).filter fun x => tag x = u) = m u := by
      intro u hu
      have e : (S \ A).filter (fun x => tag x = u) = S.filter (fun x => tag x = u) := by
        ext x
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun ⟨⟨i,_⟩,j⟩ => ⟨i,j⟩,fun ⟨i,j⟩ =>
          ⟨⟨i, fun h => n.1 ((j.symm.trans (mem_filter.mp h).2) ▸ hu)⟩,j⟩⟩
      rw [e,size u (by simp [hu])]
    rw [splitSubset S A a,countEval]
    apply sum_congr rfl
    intro j _
    have row (U) (hU : U ∈ A.powersetCard j) :
        (∑ V ∈ (S \ A).powersetCard (k-j), f (s + ∑ x ∈ U ∪ V, key (tag x))) =
        countEval m key f ts (k-j) (s+j*key t) := by
      rw [← ih _ n.2 cov mass]
      obtain ⟨u,c⟩ := mem_powersetCard.mp hU
      have val : ∑ x ∈ U, key (tag x) = j * key t := by
        rw [sum_congr rfl (fun x hx => congrArg key (mem_filter.mp (u hx)).2),
          sum_const,c,smul_eq_mul]
      apply sum_congr rfl
      intro V hV
      have d : Disjoint U V := disjoint_left.mpr fun _ i l =>
        (mem_sdiff.mp ((mem_powersetCard.mp hV).1 l)).2 (u i)
      rw [sum_union d,val,add_assoc]
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul,card_powersetCard,sz]

@[expose]
public def pairTag (C : Coloring) (x y z : V) : ℕ :=
  3 * (edgeColor C x z).val + (edgeColor C y z).val

@[expose]
public def matrix (C : Coloring) (x y : V) (i : ℕ) : ℕ :=
  #(((univ.erase x).erase y).filter fun z => pairTag C x y z = i)

@[expose]
public def key (t : ℕ) : ℕ := 5^t

@[expose]
public def tablePattern (w : Fin 3 → ℕ → ℤ) (C : Coloring) (U : Finset V) (x y : V) : ℤ :=
  w (edgeColor C x y) (∑ z ∈ U, key (pairTag C x y z))

@[expose]
public def evalMatrix (w : Fin 3 → ℕ → ℤ) (c : Fin 3) (m : ℕ → ℕ) :=
  countEval m key (w c) (List.range 9) 4 0

lemma evalOne (w : Fin 3 → ℕ → ℤ) (C : Coloring) (x y : V) :
    (∑ U ∈ ((univ.erase x).erase y).powersetCard 4, tablePattern w C U x y) =
      evalMatrix w (edgeColor C x y) (matrix C x y) := by
  have h := countByTags ((univ.erase x).erase y) (pairTag C x y) (matrix C x y)
    key (w (edgeColor C x y)) (List.range 9) List.nodup_range
    (fun z _ => List.mem_range.mpr (by unfold pairTag; omega)) (fun _ _ => rfl) 4 0
  simpa only [Nat.zero_add,tablePattern,evalMatrix] using h

public theorem evalBoth (w : Fin 3 → ℕ → ℤ) (C : Coloring) (x y : V) :
    edgeSum x y (tablePattern w C) =
      evalMatrix w (edgeColor C x y) (matrix C x y) +
      evalMatrix w (edgeColor C x y) (matrix C y x) := by
  have eq : edgeColor C y x = edgeColor C x y := by unfold edgeColor;rw [min_comm,max_comm]
  have b := evalOne w C y x
  rw [eq,show ((univ.erase y).erase x) = (univ.erase x).erase y from erase_right_comm] at b
  rw [edgeSum,sum_add_distrib,evalOne,b]

end LeapsInBounds.Proofs.ThreeColorFlag
