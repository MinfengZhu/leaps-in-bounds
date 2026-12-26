module
public import LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorLink13Check
import all LeapsInBounds.Proofs.ThreeColorLink13Sat
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Link13Sat SmallLinks Finset
variable {F : Fin 13 → Fin 13 → Fin 3}

lemma sat13 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, ∃ i, #(part F x i) < 4) (c : Fin 3) (f : ℕ → Fin 13)
    (inj : ∀ i j, i < j → j < 13 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 13 → preset i j < 3 →
      F (f i) (f j) = rot c (preset i j)) : False := by
  let V : Var → Prop := fun
    | .e i j k => F (f i) (f j) = rot c k
    | .low x i => #(part F (f x) (rot c i)) < 4
  have eq (i j b) : V (edge i j b) ↔ F (f i) (f j) = rot c b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 13) (hj : j < 13) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 13) (hi : i < 13) (h : x ≠ i) (a : V (edge x i b)) :
      f i ∈ part F (f x) (rot c b) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(ne hx hi h).symm,mem_univ _⟩,(eq _ _ _).mp a⟩
  apply impossible V
  constructor
  · intro i j _ r b g
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    exact (all (F (f i) (f j)) c).elim r (fun h => h.elim b g)
  · intro i j k a h r b g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change F (f i) (f j) = rot c a at r
    change F (f i) (f k) = rot c a at b
    change F (f j) (f k) = rot c a at g
    exact nt _ _ _ (inj i j (by omega) (by omega)) (inj i k (by omega) (by omega))
      (inj j k (by omega) (by omega)) (r.trans b.symm) (r.trans g.symm)
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no (fixed i j h.1.1 h.1.2 h.2)
  · intro x a b z
    obtain ⟨i,h⟩ := low (f x)
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    rcases all i c with rfl|rfl|rfl
    · exact a h
    · exact b h
    · exact z h
  · intro x u i j k l h q a b z w
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    have sub : ({f i,f j,f k,f l} : Finset _) ⊆ part F (f x) (rot c u) := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem (by omega) (by omega) (by omega) a,mem (by omega) (by omega) (by omega) b,
        mem (by omega) (by omega) (by omega) z,mem (by omega) (by omega) (by omega) w⟩
    have small := card_le_card sub
    change #(part F (f x) (rot c u)) < 4 at q
    simp [inj i j (by omega) (by omega),inj i k (by omega) (by omega),
      inj i l (by omega) (by omega),inj j k (by omega) (by omega),inj j l (by omega) (by omega),
      inj k l (by omega) (by omega)] at small
    omega

def group13 (c : Fin 3) (i : ℕ) : Fin 3 :=
  if i ≤ 5 then c else if i ≤ 10 then nextColor c else nextColor (nextColor c)
def slot13 (i : ℕ) := if i ≤ 5 then i-1 else if i ≤ 10 then i-6 else i-11

lemma cut552 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, ∃ i, #(part F x i) < 4)
    {x d m p} (s : Star30 F x d m p) (c : Fin 3) (d0 : d c = 5)
    (d1 : d (nextColor c) = 5) (d2 : d (nextColor (nextColor c)) = 2) : False := by
  have m1 := s.mask (nextColor c)
  simp [d1,twoColorMasks,masks5] at m1
  have m0 := s.mask c
  simp [d0,twoColorMasks,masks5] at m0
  have cyc : nextColor (nextColor (nextColor c)) = c := by
    have : ∀ a, nextColor (nextColor (nextColor a)) = a := by decide
    exact this c
  let f := fun i => if i = 0 then x else p (group13 c i) (slot13 i)
  have bd {i} (lo : 0 < i) (hi : i < 13) : slot13 i < d (group13 c i) := by
    unfold slot13 group13
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < 13) : x ≠ f i ∧ F x (f i) = group13 c i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply sat13 sy nt low c f
  · intro i j ij hj
    by_cases iz : i = 0
    · subst i
      exact (edge ij hj).1
    intro eq
    have ge : group13 c i = group13 c j :=
      (edge (by omega : 0 < i) (by omega)).2.symm.trans
        ((congrArg (F x) eq).trans (edge (by omega) hj).2)
    have sn : slot13 i ≠ slot13 j := by
      have a : ∀ v, v ≠ nextColor v ∧ v ≠ nextColor (nextColor v) ∧
          nextColor v ≠ nextColor (nextColor v) := by decide
      have := a c
      unfold group13 at ge
      unfold slot13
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
      simp only [group13,preset,beq_self_eq_true,ite_true]
      split_ifs <;> rfl
    have hi := bd (by omega : 0 < i) (by omega)
    have h := bd (by omega : 0 < j) hj
    simp only [f,ite_eq_right iz,ite_eq_right (by omega : j ≠ 0)]
    simp only [preset,beq_iff_eq,iz,ite_false,Bool.and_eq_true,decide_eq_true_eq] at k ⊢
    unfold slot13 group13 at hi h ⊢
    split_ifs at k hi h ⊢ <;> try omega
    all_goals
      rw [s.inside _ _ _ hi h (by omega)]
      simp only [m0,m1]
      split <;> first | contradiction | simp [rot,cyc]

/-- A 13-point link admits a root with every degree at least three. -/
public theorem root13 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ x d m p, Star30 F x d m p ∧ ∀ i, 3 ≤ d i := by
  by_cases low : ∀ x, ∃ i, #(part F x i) < 4
  · obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt 0
    refine ⟨0,d,m,p,s,?_⟩
    intro i
    by_contra! h
    have a := s.range 0
    have b := s.range 1
    have e := s.range 2
    have t := s.sizes
    have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases split3 i with rfl|rfl|rfl
    · exact cut552 sy nt low s 1 (by omega) (show d 2 = 5 by omega) (show d 0 = 2 by omega)
    · exact cut552 sy nt low s 2 (by omega) (show d 0 = 5 by omega) (show d 1 = 2 by omega)
    · exact cut552 sy nt low s 0 (by omega) (show d 1 = 5 by omega) (show d 2 = 2 by omega)
  push Not at low
  obtain ⟨x,h⟩ := low
  obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
  exact ⟨x,d,m,p,s,fun i => by rw [← s.card]; exact le_trans (by decide : 3 ≤ 4) (h i)⟩

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
