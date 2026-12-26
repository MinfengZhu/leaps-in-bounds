module
public import LeapsInBounds.Proofs.ThreeColorRoot13
import all LeapsInBounds.Proofs.ThreeColorRoot13
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorTarget13Check
import all LeapsInBounds.Proofs.ThreeColorTarget13Sat
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Target13Sat SmallLinks Finset
variable {F : Fin 13 → Fin 13 → Fin 3}

set_option maxHeartbeats 1000000 in
lemma targetTransfer (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, #(part F x 0) < 4 ∨ #(part F x 1) < 4)
    (f : ℕ → Fin 13) (m : Fin 3 → ℕ)
    (inj : ∀ i j, i < j → j < 13 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 13 → preset i j < 3 →
      F (f i) (f j) = rot 2 (preset i j))
    (hm : m 0 ∈ masks4 ∧ m 1 ∈ masks3)
    (useM : ∀ s k i j, 1 ≤ s → s ≤ 2 → i < j → j < (if s == 1 then 4 else 3) →
      m (rot 2 s) = matrix s k → F (f (start s+i)) (f (start s+j)) = rot 2 (entry s k i j)) :
    False := by
  let V : Var → Prop := fun
    | .e i j k => F (f i) (f j) = rot 2 k
    | .mask s k => m (rot 2 s) = matrix s k
    | .low x i => #(part F (f x) (rot 2 i)) < 4
  have eq (i j b) : V (edge i j b) ↔ F (f i) (f j) = rot 2 b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 13) (hj : j < 13) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 13) (hi : i < 13) (h : x ≠ i) (a : V (edge x i b)) :
      f i ∈ part F (f x) (rot 2 b) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(ne hx hi h).symm,mem_univ _⟩,(eq _ _ _).mp a⟩
  apply impossible V
  constructor
  · intro i j _ r b g
    have all : ∀ u v : Fin 3, u = rot v 0 ∨ u = rot v 1 ∨ u = rot v 2 := by decide
    exact (all (F (f i) (f j)) 2).elim r (fun h => h.elim b g)
  · intro i j k a h r b g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change F (f i) (f j) = rot 2 a at r
    change F (f i) (f k) = rot 2 a at b
    change F (f j) (f k) = rot 2 a at g
    exact nt _ _ _ (inj i j (by omega) (by omega)) (inj i k (by omega) (by omega))
      (inj j k (by omega) (by omega)) (r.trans b.symm) (r.trans g.symm)
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no (fixed i j h.1.1 h.1.2 h.2)
  · intro i j a b h r t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have diff : ∀ v : Fin 3, rot v 0 ≠ rot v 1 ∧ rot v 0 ≠ rot v 2 ∧ rot v 1 ≠ rot v 2 := by decide
    have e : rot 2 a = rot 2 b := Eq.trans (Eq.symm r) t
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
    exact no (useM s k i j h.1.1.1.1 h.1.1.1.2 h.1.2 h.2 a)
  · intro x a b
    exact (low (f x)).elim a b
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

def group543 (i : ℕ) : Fin 3 := if i ≤ 5 then 2 else if i ≤ 9 then 0 else 1
def slot543 (i : ℕ) := if i ≤ 5 then i-1 else if i ≤ 9 then i-6 else i-10

lemma cut543 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (low : ∀ x, #(part F x 0) < 4 ∨ #(part F x 1) < 4)
    {x d m p} (s : Star30 F x d m p) (d0 : d 2 = 5) (d1 : d 0 = 4) (d2 : d 1 = 3) : False := by
  have m0 := s.mask 2
  simp [d0,twoColorMasks,masks5] at m0
  let f := fun i => if i = 0 then x else p (group543 i) (slot543 i)
  have bd {i} (lo : 0 < i) (hi : i < 13) : slot543 i < d (group543 i) := by
    unfold slot543 group543
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < 13) : x ≠ f i ∧ F x (f i) = group543 i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply targetTransfer sy nt low f m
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


lemma evenPart (sy : ∀ i j, F i j = F j i) (c : Fin 3) :
    2 ∣ ∑ x, #(part F x c) := by
  let e := fun x y => if x < y ∧ F x y = c then 1 else 0
  have row (x) : #(part F x c) = ∑ y, (e x y + e y x) := by
    have same : part F x c = univ.filter (fun y => y ≠ x ∧ F x y = c) := by
      ext y
      simp [part]
    rw [same,← Nat.mul_one (#(_ : Finset (Fin 13))),← Nat.nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro y _
    unfold e
    rw [sy y x]
    split_ifs <;> omega
  simp_rw [row,sum_add_distrib]
  rw [sum_comm (f := fun x y => e y x)]
  exact ⟨_,(two_mul _).symm⟩

lemma redBlueHigh (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ x, 4 ≤ #(part F x 0) ∧ 4 ≤ #(part F x 1) := by
  by_contra! bad
  have low (x) : #(part F x 0) < 4 ∨ #(part F x 1) < 4 := by
    have := bad x
    omega
  have anyLow (x) : ∃ i, #(part F x i) < 4 := (low x).elim
    (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have odd (x) : #(part F x 0) = 3 ∨ #(part F x 0) = 5 := by
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    have a := s.range 0
    have b := s.range 1
    have e := s.range 2
    have t := s.sizes
    have l := low x
    rw [s.card,s.card] at l
    rw [s.card]
    by_cases u : d 0 = 2
    · exact (cut552 sy nt anyLow s 1 (by omega) (show d 2 = 5 by omega) u).elim
    by_cases v : d 0 = 4
    · exact (cut543 sy nt low s (by omega) v (by omega)).elim
    omega
  have oddSum (A : Finset (Fin 13)) : ∃ k : ℕ, ∑ x ∈ A, #(part F x 0) = 2*k + #A := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x A hx ih =>
      obtain ⟨k,h⟩ := ih
      rw [sum_insert hx,card_insert_of_notMem hx,h]
      rcases odd x with u|u
      · exact ⟨k+1,by omega⟩
      · exact ⟨k+2,by omega⟩
  obtain ⟨k,h⟩ := oddSum univ
  have e := evenPart sy 0
  rw [card_univ,Fintype.card_fin] at h
  omega

public theorem target13 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ x d m p, Star30 F x d m p ∧ 4 ≤ d 0 ∧ 4 ≤ d 1 ∧ 3 ≤ d 2 := by
  by_cases low : ∀ x, ∃ i, #(part F x i) < 4
  · obtain ⟨x,a,b⟩ := redBlueHigh sy nt
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    rw [s.card] at a b
    refine ⟨x,d,m,p,s,a,b,?_⟩
    have h := s.range 0
    have j := s.range 1
    have l := s.range 2
    have t := s.sizes
    by_contra! u
    exact cut552 sy nt low s 0 (by omega) (show d 1 = 5 by omega) (show d 2 = 2 by omega)
  push Not at low
  obtain ⟨x,h⟩ := low
  obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
  simp_rw [s.card] at h
  exact ⟨x,d,m,p,s,h 0,h 1,le_trans (by decide : 3 ≤ 4) (h 2)⟩

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
