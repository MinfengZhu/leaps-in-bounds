module
public import LeapsInBounds.Proofs.ThreeColorCatalogCommon
import all LeapsInBounds.Proofs.ThreeColorCatalogCommon
public import LeapsInBounds.Proofs.ThreeColorTarget13
import all LeapsInBounds.Proofs.ThreeColorTarget13
import all LeapsInBounds.Proofs.ThreeColorRoot13
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
public import LeapsInBounds.Proofs.ThreeColorCatalog13Sat
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Catalog13Sat SmallLinks Finset
variable {F : Fin 13 → Fin 13 → Fin 3}


public def exceptionalColor (i j : Fin 13) : Fin 3 :=
  ⟨template i.val j.val % 3, Nat.mod_lt _ (by decide)⟩

public def Exceptional13 (F : Fin 13 → Fin 13 → Fin 3) : Prop :=
  ∃ (e : Fin 13 ↪ Fin 13) (σ : Fin 3 ↪ Fin 3), ∀ i j, i ≠ j →
    F (e i) (e j) = σ (exceptionalColor i j)

lemma templateFacts : (∀ i : Fin 13, template i.val i.val = 3) ∧
    ∀ i j : Fin 13, i ≠ j → template i.val j.val < 3 ∧
      template i.val j.val = template j.val i.val := by decide +kernel

variable (refute : ∀ V, ¬ Inputs V)
include refute
set_option maxHeartbeats 1000000 in
lemma catalogTransfer (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, ∃ i, #(part F x i) < 4)
    (f : ℕ → Fin 13) (m : Fin 3 → ℕ)
    (inj : ∀ i j, i < j → j < 13 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 13 → preset i j < 3 →
      F (f i) (f j) = rot 2 (preset i j))
    (hm : m 0 ∈ masks4 ∧ m 1 ∈ masks3)
    (useM : ∀ s k i j, 1 ≤ s → s ≤ 2 → i < j → j < (if s == 1 then 4 else 3) →
      m (rot 2 s) = matrix s k → F (f (start s+i)) (f (start s+j)) = rot 2 (entry s k i j)) :
    Exceptional13 F := by
  by_contra bad
  let V : Var → Prop := fun
    | .e i j k => k < 3 ∧ F (f i) (f j) = rot 2 k
    | .mask s k => m (rot 2 s) = matrix s k
    | .low x i => #(part F (f x) (rot 2 i)) < 4
  have eq (i j b) : V (edge i j b) ↔ b < 3 ∧ F (f i) (f j) = rot 2 b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 13) (hj : j < 13) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 13) (hi : i < 13) (h : x ≠ i) (a : V (edge x i b)) :
      f i ∈ part F (f x) (rot 2 b) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(ne hx hi h).symm,mem_univ _⟩,((eq _ _ _).mp a).2⟩
  apply refute V
  constructor
  · intro i j _ r b g
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    rcases all (F (f i) (f j)) 2 with h|h|h
    · exact r ⟨by decide,h⟩
    · exact b ⟨by decide,h⟩
    · exact g ⟨by decide,h⟩
  · intro i j k a h r b g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change a < 3 ∧ F (f i) (f j) = rot 2 a at r
    change a < 3 ∧ F (f i) (f k) = rot 2 a at b
    change a < 3 ∧ F (f j) (f k) = rot 2 a at g
    exact nt _ _ _ (inj i j (by omega) (by omega)) (inj i k (by omega) (by omega))
      (inj j k (by omega) (by omega)) (r.2.trans b.2.symm) (r.2.trans g.2.symm)
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no ⟨h.2,fixed i j h.1.1 h.1.2 h.2⟩
  · intro i j a b h r t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have diff : ∀ v : Fin 3, rot v 0 ≠ rot v 1 ∧ rot v 0 ≠ rot v 2 ∧ rot v 1 ≠ rot v 2 := by decide
    have e : rot 2 a = rot 2 b := Eq.trans (Eq.symm r.2) t.2
    have := diff 2
    rcases (show (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all only [ne_eq,not_true_eq_false,and_false,false_and]
  · intro s h a b z
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases (show s = 1 ∨ s = 2 by omega) with rfl|rfl
    · have r := hm.1
      simp [masks4] at r
      exact r.elim a (fun t => t.elim b z)
    · have r := hm.2
      simp [masks3] at r
      exact r.elim a b
  · intro s k i j h a no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no ⟨by unfold entry; split_ifs <;> decide,useM s k i j h.1.1.1.1 h.1.1.1.2 h.1.2 h.2 a⟩
  · intro x z a b
    obtain ⟨i,h⟩ := low (f x)
    have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cs i with rfl|rfl|rfl
    · exact a h
    · exact b h
    exact z h
  · intro x u i j k l h q a b z w
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    have sub : ({f i,f j,f k,f l} : Finset _) ⊆ part F (f x) (rot 2 u) := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem (by omega) (by omega) (by omega) a,mem (by omega) (by omega) (by omega) b,
        mem (by omega) (by omega) (by omega) z,mem (by omega) (by omega) (by omega) w⟩
    have small := card_le_card sub
    change #(part F (f x) (rot 2 u)) < 4 at q
    simp [inj i j (by omega) (by omega),inj i k (by omega) (by omega),
      inj i l (by omega) (by omega),inj j k (by omega) (by omega),inj j l (by omega) (by omega),
      inj k l (by omega) (by omega)] at small
    omega

  · intro p k
    unfold forbid
    apply refuteNeg (fun t => Var.e t.1 t.2 (tint k (template (label p t.1) (label p t.2))))
    intro all
    apply bad
    apply matchCatalog 2 template label (fun _ _ => Nat.mod_lt _ (by decide : 0 < 13)) templateFacts sy f inj p k
    intro i j ij hj
    exact all (i,j) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [ij]⟩,rfl⟩⟩)

lemma catalog543 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, ∃ i, #(part F x i) < 4)
    {x d m p} (s : Star30 F x d m p) (d0 : d 2 = 5) (d1 : d 0 = 4) (d2 : d 1 = 3) : Exceptional13 F := by
  have m0 := s.mask 2
  simp [d0,twoColorMasks,masks5] at m0
  let f := fun i => if i = 0 then x else p (group543 i) (slot543 i)
  have bd {i} (lo : 0 < i) (hi : i < 13) : slot543 i < d (group543 i) := by
    unfold slot543 group543
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < 13) : x ≠ f i ∧ F x (f i) = group543 i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply catalogTransfer refute sy nt low f m
  · intro i j ij hj
    by_cases iz : i = 0
    · subst i
      exact (edge ij hj).1
    intro eq
    have ge : group543 i = group543 j :=
      (edge (by omega : 0 < i) (by omega)).2.symm.trans
        ((congrArg (F x) eq).trans (edge (by omega) hj).2)
    have sn : slot543 i ≠ slot543 j := by
      have a : ∀ v, v ≠ nextColor v ∧ v ≠ nextColor (nextColor v) ∧
          nextColor v ≠ nextColor (nextColor v) := by decide
      have := a 2
      unfold group543 at ge
      unfold slot543
      split_ifs at ge ⊢ <;> omega
    have hi := bd (by omega : 0 < i) (by omega)
    rw [ge] at hi
    simp only [f,ite_eq_right iz,ite_eq_right (by omega : j ≠ 0),ge] at eq
    exact s.inj _ _ _ hi (bd (by omega) hj) sn eq
  · intro i j ij hj k
    by_cases iz : i = 0
    · subst i
      change F x (f j) = _
      rw [(edge ij hj).2]
      simp only [group543,preset,beq_self_eq_true,ite_true]
      split_ifs <;> rfl
    have hi := bd (by omega : 0 < i) (by omega)
    have h := bd (by omega : 0 < j) hj
    simp only [f,ite_eq_right iz,ite_eq_right (by omega : j ≠ 0)]
    simp only [preset,beq_iff_eq,iz,ite_false] at k ⊢
    unfold slot543 group543 at hi h ⊢
    split_ifs at k hi h ⊢ <;> try omega
    all_goals
      rw [s.inside _ _ _ hi h (by omega)]
      simp only [m0]
      split <;> first | contradiction | simp [rot]
  · have h := s.mask 0
    have k := s.mask 1
    rw [d1] at h
    rw [d2] at k
    exact ⟨h,k⟩
  · intro a k i j lo hi ij hj mk
    rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
    · change j < 4 at hj
      have at1 (u : ℕ) (hu : u < 4) : f (start 1+u) = p (0) u := by
        change f (6+u) = _
        simp [f,group543,slot543,show ¬6+u ≤ 5 by omega,show 6+u ≤ 9 by omega]
      change m (0) = _ at mk
      rw [at1 i (by omega),at1 j hj,s.inside _ _ _ (by omega) (by omega) ij.ne,mk]
      cases e : (matrix 1 k).testBit (8*i+j) <;> simp [entry,e,rot,nextColor]
    · change j < 3 at hj
      have at2 (u : ℕ) (_hu : u < 3) : f (start 2+u) = p (1) u := by
        change f (10+u) = _
        simp [f,group543,slot543,show ¬10+u ≤ 5 by omega,show ¬10+u ≤ 9 by omega]
      change m (1) = _ at mk
      rw [at2 i (by omega),at2 j hj,s.inside _ _ _ (by omega) (by omega) ij.ne,mk]
      cases e : (matrix 2 k).testBit (8*i+j) <;> simp [entry,e,rot,nextColor]


omit refute in
lemma partRecolor (σ : Fin 3 ≃ Fin 3) (x : Fin 13) (i : Fin 3) :
    part (fun x y => σ (F x y)) x (σ i) = part F x i := by
  ext y
  simp [part]

lemma exceptionalAt (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, ∃ i, #(part F x i) < 4) (x : Fin 13) (σ : Fin 3 ≃ Fin 3)
    (degrees : #(part F x (σ.symm 2)) = 5 ∧ #(part F x (σ.symm 0)) = 4 ∧
      #(part F x (σ.symm 1)) = 3) : Exceptional13 F := by
  let G := fun x y => σ (F x y)
  have sym : ∀ i j, G i j = G j i := fun i j => congrArg σ (sy i j)
  have no : NoMonoTri30 G := fun i j k a b c h g =>
    nt i j k a b c (σ.injective h) (σ.injective g)
  have minor (u) : ∃ i, #(part G u i) < 4 := by
    obtain ⟨i,h⟩ := low u
    exact ⟨σ i,by unfold G; rw [partRecolor]; exact h⟩
  obtain ⟨d,m,p,s⟩ := greenStar (by decide) sym no x
  have size (i) : d i = #(part F x (σ.symm i)) := by
    rw [← s.card,← partRecolor (F := F) σ x (σ.symm i),σ.apply_symm_apply]
  obtain ⟨e,t,eq⟩ := catalog543 refute sym no minor s
    ((size 2).trans degrees.1) ((size 0).trans degrees.2.1) ((size 1).trans degrees.2.2)
  refine ⟨e,t.trans σ.symm.toEmbedding,?_⟩
  intro i j ne
  exact (σ.symm_apply_eq.mpr (eq i j ne).symm).symm

lemma classifyWith (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    (∃ x d m p, Star30 F x d m p ∧ ∀ i, d i = 4) ∨ Exceptional13 F := by
  by_cases low : ∀ x, ∃ i, #(part F x i) < 4
  · right
    obtain ⟨x,d,m,p,s,a,b,c⟩ := target13 sy nt
    have sum := s.sizes
    obtain ⟨i,sm⟩ := low x
    rw [s.card] at sm
    have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have v : d 2 = 3 := by rcases cs i with rfl|rfl|rfl <;> omega
    by_cases u : d 0 = 5
    · let σ : Fin 3 ≃ Fin 3 :=
        ⟨fun i => nextColor (nextColor i),nextColor,by intro i; revert i; decide,
          by intro i; revert i; decide⟩
      apply exceptionalAt refute sy nt low x σ
      change #(part F x 0) = 5 ∧ #(part F x 1) = 4 ∧ #(part F x 2) = 3
      simp only [s.card]
      omega
    · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
      apply exceptionalAt refute sy nt low x σ
      have h : σ.symm 2 = 1 ∧ σ.symm 0 = 0 ∧ σ.symm 1 = 2 := by decide +revert
      simp only [h.1,h.2.1,h.2.2,s.card]
      omega
  push Not at low
  obtain ⟨x,h⟩ := low
  obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
  simp_rw [s.card] at h
  refine .inl ⟨x,d,m,p,s,?_⟩
  intro i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have sum := s.sizes
  have cs : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cs i with rfl|rfl|rfl <;> omega

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
