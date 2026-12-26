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
public import LeapsInBounds.Proofs.ThreeColorCatalog14Sat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Catalog14Sat SmallLinks Finset


variable {F : Fin 14 → Fin 14 → Fin 3}

public def Exceptional14 (F : Fin 14 → Fin 14 → Fin 3) : Prop := Represents template F

lemma templateFacts14 : (∀ i : Fin 14, template i.val i.val = 3) ∧
    ∀ i j : Fin 14, i ≠ j → template i.val j.val < 3 ∧
      template i.val j.val = template j.val i.val := by decide +kernel

variable (refute : ∀ V, ¬ Inputs V)
include refute

set_option maxHeartbeats 1000000 in
lemma transfer14 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (fork : ∀ x, ∃ i b, i ≠ b ∧ ForkFree F x i b)
    (c : Fin 3) (f : ℕ → Fin 14)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot c (preset i j)) :
    Exceptional14 F := by
  by_contra bad
  let V : Var → Prop := fun
    | .e i j k => k < 3 ∧ F (f i) (f j) = rot c k
    | .arm x i b => ForkFree F (f x) (rot c i) (rot c b)
  have eq (i j b) : V (edge i j b) ↔ b < 3 ∧ F (f i) (f j) = rot c b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 14) (hj : j < 14) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 14) (hi : i < 14) (h : x ≠ i) (a : V (edge x i b)) :
      f i ∈ part F (f x) (rot c b) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(ne hx hi h).symm,mem_univ _⟩,((eq _ _ _).mp a).2⟩
  apply refute V
  constructor
  · intro i j _ r b g
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    rcases all (F (f i) (f j)) c with h|h|h
    · exact r ⟨by decide,h⟩
    · exact b ⟨by decide,h⟩
    · exact g ⟨by decide,h⟩
  · intro i j k a h r b g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change a < 3 ∧ F (f i) (f j) = rot c a at r
    change a < 3 ∧ F (f i) (f k) = rot c a at b
    change a < 3 ∧ F (f j) (f k) = rot c a at g
    exact nt _ _ _ (inj i j (by omega) (by omega)) (inj i k (by omega) (by omega))
      (inj j k (by omega) (by omega)) (r.2.trans b.2.symm) (r.2.trans g.2.symm)
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no ⟨h.2,fixed i j h.1.1 h.1.2 h.2⟩
  · intro i j a b h r t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have diff : ∀ v : Fin 3, rot v 0 ≠ rot v 1 ∧ rot v 0 ≠ rot v 2 ∧ rot v 1 ≠ rot v 2 := by decide
    have e : rot c a = rot c b := Eq.trans (Eq.symm r.2) t.2
    have := diff c
    rcases (show (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all only [ne_eq,not_true_eq_false,and_false,false_and]
  · intro x _ a b d e g h
    obtain ⟨i,j,ij,q⟩ := fork (f x)
    have all : ∀ v i j : Fin 3, i ≠ j →
        (i=rot v 0 ∧ j=rot v 1) ∨ (i=rot v 0 ∧ j=rot v 2) ∨
        (i=rot v 1 ∧ j=rot v 0) ∨ (i=rot v 1 ∧ j=rot v 2) ∨
        (i=rot v 2 ∧ j=rot v 0) ∨ (i=rot v 2 ∧ j=rot v 1) := by decide
    rcases all c i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a q
    · exact b q
    · exact d q
    · exact e q
    · exact g q
    · exact h q
  · intro x a b i j k h q u v w r t
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    change ForkFree F (f x) (rot c a) (rot c b) at q
    exact q _ (mem (by omega) (by omega) (by omega) u)
      _ (mem (by omega) (by omega) (by omega) v) _ (mem (by omega) (by omega) (by omega) w)
      (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega))
      (ne (by omega) (by omega) (by omega)) ((eq _ _ _).mp r).2 ((eq _ _ _).mp t).2
  · intro p k
    unfold forbid
    apply refuteNeg (fun t => Var.e t.1 t.2 (tint k (template (label p t.1) (label p t.2))))
    intro all
    apply bad
    apply matchCatalog c template label (fun _ _ => Nat.mod_lt _ (by decide : 0 < 14)) templateFacts14 sy f inj p k
    intro i j ij hj
    exact all (i,j) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [ij]⟩,rfl⟩⟩)

lemma classify14With (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    (∃ x d m p, Star30 F x d m p ∧ PathArms d m ∧ ∀ i, 4 ≤ d i) ∨ Exceptional14 F := by
  by_cases h : Exceptional14 F
  · exact .inr h
  exact .inl (forcePath sy nt fun fork c f inj fixed =>
    h (transfer14 refute sy nt fork c f inj fixed))

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
