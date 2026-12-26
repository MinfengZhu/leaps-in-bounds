module
public import LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
public import LeapsInBounds.Proofs.ThreeColorHigh14
import all LeapsInBounds.Proofs.ThreeColorHigh14
public import LeapsInBounds.Proofs.ThreeColorCatalogCommon
import all LeapsInBounds.Proofs.ThreeColorCatalogCommon
public import LeapsInBounds.Proofs.ThreeColorGreen14Sat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Green14Sat SmallLinks Finset


variable {F : Fin 14 → Fin 14 → Fin 3}

public def FixedCopy (M : ℕ → ℕ → ℕ) (F : Fin 14 → Fin 14 → Fin 3) : Prop :=
  ∃ e : Fin 14 ↪ Fin 14, ∀ i j, i ≠ j → F (e i) (e j) = codedColor M i j

set_option maxHeartbeats 0 in
lemma matrixFacts (k : ℕ) (hk : k < 93) :
    (∀ i : Fin 14, template k i.val i.val = 3) ∧
    ∀ i j : Fin 14, i ≠ j → template k i.val j.val < 3 ∧
      template k i.val j.val = template k j.val i.val := by
  have all : ∀ k : Fin 93, (∀ i : Fin 14, template k.val i.val i.val = 3) ∧
      ∀ i j : Fin 14, i ≠ j → template k.val i.val j.val < 3 ∧
        template k.val i.val j.val = template k.val j.val i.val := by decide +kernel
  exact all ⟨k,hk⟩

lemma fixedMatch (sy : ∀ i j, F i j = F j i) (f : ℕ → Fin 14)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (p k : ℕ) (hk : k < 93)
    (all : ∀ i j, i < j → j < 14 →
      let t := template k (label p i) (label p j)
      t < 3 ∧ F (f i) (f j) = rot 0 t) : FixedCopy (template k) F := by
  have facts := matrixFacts k hk
  have bounded : ∀ p i, label p i < 14 := fun _ _ => Nat.mod_lt _ (by decide)
  let l (i : Fin 14) : Fin 14 := ⟨label p i.val,bounded _ _⟩
  have ordered (i j : Fin 14) (h : i < j) :
      l i ≠ l j ∧ F (f i.val) (f j.val) = (codedColor (template k) (l i) (l j)) := by
    have r := all i.val j.val h j.isLt
    change (template k (l i).val (l j).val) < 3 ∧
      F (f i.val) (f j.val) = rot 0 ((template k (l i).val (l j).val)) at r
    have ne : l i ≠ l j := by
      intro e
      rw [e,facts.1] at r
      exact absurd r.1 (by decide)
    refine ⟨ne,?_⟩
    simp only [codedColor,Nat.mod_eq_of_lt (facts.2 _ _ ne).1]
    have idrot : ∀ t : Fin 3, rot 0 t.val = t := by decide
    exact r.2.trans (idrot ⟨_,(facts.2 _ _ ne).1⟩)
  have li : Function.Injective l := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact ((ordered i j h).1 e).elim
    · exact h
    exact ((ordered j i h).1 e.symm).elim
  let q := Equiv.ofBijective l ⟨li,Finite.surjective_of_injective li⟩
  have fi : Function.Injective (fun i : Fin 14 => f i.val) := by
    intro i j h
    rcases lt_trichotomy i j with u|u|u
    · exact (inj _ _ u j.isLt h).elim
    · exact u
    exact (inj _ _ u i.isLt h.symm).elim
  refine ⟨⟨_,fi.comp q.symm.injective⟩,?_⟩
  intro i j ne
  obtain ⟨u,rfl⟩ := q.surjective i
  obtain ⟨v,rfl⟩ := q.surjective j
  change F (f (q.symm (q u)).val) (f (q.symm (q v)).val) =
    (codedColor (template k) (q u) (q v))
  rw [q.symm_apply_apply,q.symm_apply_apply]
  rcases lt_or_gt_of_ne (fun e => ne (congrArg q e)) with h|h
  · exact (ordered u v h).2
  rw [sy]
  have e : codedColor (template k) (q u) (q v) = codedColor (template k) (q v) (q u) := by
    simp only [codedColor,(facts.2 _ _ ne).2]
  rw [e]
  exact (ordered v u h).2

def SparseAt (F : Fin 14 → Fin 14 → Fin 3) (x : Fin 14) :=
  #(part F x 2) < 5 ∨ ∃ i b, i ≠ 2 ∧ i ≠ b ∧ ForkFree F x i b

set_option maxHeartbeats 1500000 in
lemma greenTransfer (refute : ∀ V, ¬ Inputs V)
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (fork : ∀ x, SparseAt F x) (f : ℕ → Fin 14)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot 0 (preset i j)) :
    ∃ k, k < 93 ∧ FixedCopy (template k) F := by
  by_contra bad
  let V : Var → Prop := fun
    | .e i j k => k < 3 ∧ F (f i) (f j) = rot 0 k
    | .arm x i b => if i = 2 then #(part F (f x) 2) < 5 else ForkFree F (f x) (rot 0 i) (rot 0 b)
  have eq (i j b) : V (edge i j b) ↔ b < 3 ∧ F (f i) (f j) = rot 0 b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 14) (hj : j < 14) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 14) (hi : i < 14) (h : x ≠ i) (a : V (edge x i b)) :
      f i ∈ part F (f x) (rot 0 b) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(ne hx hi h).symm,mem_univ _⟩,((eq _ _ _).mp a).2⟩
  apply refute V
  constructor
  · intro i j _ r b g
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    rcases all (F (f i) (f j)) 0 with h|h|h
    · exact r ⟨by decide,h⟩
    · exact b ⟨by decide,h⟩
    · exact g ⟨by decide,h⟩
  · intro i j k a h r b g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change a < 3 ∧ F (f i) (f j) = rot 0 a at r
    change a < 3 ∧ F (f i) (f k) = rot 0 a at b
    change a < 3 ∧ F (f j) (f k) = rot 0 a at g
    exact nt _ _ _ (inj i j (by omega) (by omega)) (inj i k (by omega) (by omega))
      (inj j k (by omega) (by omega)) (r.2.trans b.2.symm) (r.2.trans g.2.symm)
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no ⟨h.2,fixed i j h.1.1 h.1.2 h.2⟩
  · intro i j a b h r t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have diff : ∀ v : Fin 3, rot v 0 ≠ rot v 1 ∧ rot v 0 ≠ rot v 2 ∧ rot v 1 ≠ rot v 2 := by decide
    have e : rot 0 a = rot 0 b := Eq.trans (Eq.symm r.2) t.2
    have := diff 0
    rcases (show (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all only [ne_eq,not_true_eq_false,and_false,false_and]
  · intro x _ a b d e g
    rcases fork (f x) with u|⟨i,j,ne,ij,q⟩
    · exact g u
    have all : ∀ i j : Fin 3, i ≠ 2 → i ≠ j →
        (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) := by decide
    rcases all i j ne ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a q
    · exact b q
    · exact d q
    exact e q
  · intro x a b i j k h q u v w r t
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    simp only [V,show a ≠ 2 by omega,ite_false] at q
    exact q _ (mem (by omega) (by omega) (by omega) u)
      _ (mem (by omega) (by omega) (by omega) v) _ (mem (by omega) (by omega) (by omega) w)
      (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega))
      (ne (by omega) (by omega) (by omega)) ((eq _ _ _).mp r).2 ((eq _ _ _).mp t).2
  · intro x i j k l u h q a b z w t
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    have sub : ({f i,f j,f k,f l,f u} : Finset _) ⊆ part F (f x) 2 := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem (by omega) (by omega) (by omega) a,mem (by omega) (by omega) (by omega) b,
        mem (by omega) (by omega) (by omega) z,mem (by omega) (by omega) (by omega) w,
        mem (by omega) (by omega) (by omega) t⟩
    have small := (card_le_card sub).trans_lt (show #(part F (f x) 2) < 5 from q)
    simp [inj i j (by omega) (by omega),
      inj i k (by omega) (by omega),
      inj i l (by omega) (by omega),
      inj i u (by omega) (by omega),
      inj j k (by omega) (by omega),
      inj j l (by omega) (by omega),
      inj j u (by omega) (by omega),
      inj k l (by omega) (by omega),
      inj k u (by omega) (by omega),
      inj l u (by omega) (by omega)] at small
  · intro p k hk
    unfold forbid
    apply refuteNeg (fun t => Var.e t.1 t.2 (template k (label p t.1) (label p t.2)))
    intro all
    have lt := of_decide_eq_true hk
    apply bad
    refine ⟨k,lt,fixedMatch sy f inj p k lt ?_⟩
    intro i j ij hj
    exact all (i,j) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [ij]⟩,rfl⟩⟩)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
