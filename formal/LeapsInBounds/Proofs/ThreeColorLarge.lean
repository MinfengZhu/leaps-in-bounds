module
public import LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
public import LeapsInBounds.Proofs.ThreeColorCatalogCommon
import all LeapsInBounds.Proofs.ThreeColorCatalogCommon
public import LeapsInBounds.Proofs.ThreeColorLargeSat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open LargeSat SmallLinks Finset

variable {n : ℕ} {F : Fin n → Fin n → Fin 3}

public def LargeLink (F : Fin n → Fin n → Fin 3) : Prop :=
  Represents (template n 0) F ∨ Represents (template n 1) F

lemma largeFacts (sz : n = 15 ∨ n = 16) (b : ℕ) :
    (∀ i : Fin n, template n b i.val i.val = 3) ∧
    ∀ i j : Fin n, i ≠ j → template n b i.val j.val < 3 ∧
      template n b i.val j.val = template n b j.val i.val := by
  rcases sz with rfl|rfl <;> by_cases z : b = 0 <;> simp only [template,LargeSat.code,z,ite_true,ite_false] <;> decide +kernel

lemma largeTransfer (sz : n = 15 ∨ n = 16) (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (c : Fin 3) (f : ℕ → Fin n) (m : ℕ) (refute : ∀ V, ¬ Inputs n m V)
    (inj : ∀ i j, i < j → j < n → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < n → preset m i j < 3 →
      F (f i) (f j) = rot c (preset m i j)) : LargeLink F := by
  by_contra bad
  let V : Var → Prop := fun | .e i j k => k < 3 ∧ F (f i) (f j) = rot c k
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
  · intro b p k
    unfold forbid
    apply refuteNeg (fun t => Var.e t.1 t.2 (tint k (template n b (label n p t.1) (label n p t.2))))
    intro all
    apply bad
    have out : Represents (template n b) F := by
      apply matchCatalog c (template n b) (label n) (fun _ _ => Nat.mod_lt _ (by omega : 0 < n))
        (largeFacts sz b) sy f inj p k
      intro i j ij hj
      exact all (i,j) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [ij]⟩,rfl⟩⟩)
    by_cases z : b = 0
    · exact .inl (z ▸ out)
    right
    have e : template n b = template n 1 := by
      funext i j
      simp [template,LargeSat.code,z]
    rwa [← e]

set_option maxHeartbeats 1500000 in
lemma largeWith (sz : n = 15 ∨ n = 16) (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (refute : ∀ m ∈ twoColorMasks (n-11), ∀ V, ¬ Inputs n m V) : LargeLink F := by
  obtain ⟨d,m,p,s⟩ := greenStar (by omega) sy nt ⟨0,by omega⟩
  let x : Fin n := ⟨0,by omega⟩
  have shape : ∃ c, d c = 5 ∧ d (nextColor c) = 5 ∧ d (nextColor (nextColor c)) = n-11 := by
    have a := s.range 0
    have b := s.range 1
    have e := s.range 2
    have t := s.sizes
    by_cases q : d 0 = 5
    · by_cases w : d 1 = 5
      · exact ⟨0,q,w,show d 2 = n-11 by omega⟩
      exact ⟨2,by omega,q,show d 1 = n-11 by omega⟩
    exact ⟨1,by omega,show d 2 = 5 by omega,show d 0 = n-11 by omega⟩
  obtain ⟨c,d0,d1,d2⟩ := shape
  have m2 := s.mask (nextColor (nextColor c))
  rw [d2] at m2
  have m1 := s.mask (nextColor c)
  simp [d1,twoColorMasks,masks5] at m1
  have m0 := s.mask c
  simp [d0,twoColorMasks,masks5] at m0
  have cyc : nextColor (nextColor (nextColor c)) = c := by
    have : ∀ a, nextColor (nextColor (nextColor a)) = a := by decide
    exact this c
  let f := fun i => if i = 0 then x else p (group553 c i) (slot553 i)
  have bd {i} (lo : 0 < i) (hi : i < n) : slot553 i < d (group553 c i) := by
    unfold slot553 group553
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < n) : x ≠ f i ∧ F x (f i) = group553 c i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply largeTransfer sz sy nt c f _ (refute _ m2)
  · intro i j ij hj
    by_cases iz : i = 0
    · subst i
      exact (edge ij hj).1
    intro eq
    have ge : group553 c i = group553 c j :=
      (edge (by omega : 0 < i) (by omega)).2.symm.trans
        ((congrArg (F x) eq).trans (edge (by omega) hj).2)
    have sn : slot553 i ≠ slot553 j := by
      have a : ∀ v, v ≠ nextColor v ∧ v ≠ nextColor (nextColor v) ∧
          nextColor v ≠ nextColor (nextColor v) := by decide
      have := a c
      unfold group553 at ge
      unfold slot553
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
      simp only [group553,preset,beq_self_eq_true,ite_true]
      split_ifs <;> rfl
    have hi := bd (by omega : 0 < i) (by omega)
    have h := bd (by omega : 0 < j) hj
    simp only [f,ite_eq_right iz,ite_eq_right (by omega : j ≠ 0)]
    simp only [preset,beq_iff_eq,iz,ite_false,Bool.and_eq_true,decide_eq_true_eq] at k ⊢
    unfold slot553 group553 at hi h ⊢
    split_ifs at k hi h ⊢ <;> try omega
    all_goals
      rw [s.inside _ _ _ hi h (by omega)]
      try simp only [m0,m1]
      split <;> first | contradiction | simp [rot,cyc]

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
