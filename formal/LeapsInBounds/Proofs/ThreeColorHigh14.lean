module
public import LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorHigh14Sat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open High14Sat SmallLinks Finset


variable {F : Fin 14 → Fin 14 → Fin 3}

def edgeThin (i : Fin 3) (u v : Fin 3) :=
  if bit 258 u v then nextColor i else nextColor (nextColor i)

lemma forkThin {x d m p} (s : Star30 F x d m p) (i : Fin 3) (di : d i = 3)
    (mi : m i = 258) : ForkFree F x i (nextColor i) := by
  have mat : ∀ j u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w →
      edgeThin j u v = nextColor j → edgeThin j u w ≠ nextColor j := by decide
  intro a ha b hb c hc ab ac bc
  obtain ⟨u,rfl⟩ := s.onto ha
  obtain ⟨v,rfl⟩ := s.onto hb
  obtain ⟨w,rfl⟩ := s.onto hc
  have uv : u.val ≠ v.val := fun eq => ab (congrArg (p i) eq)
  have uw : u.val ≠ w.val := fun eq => ac (congrArg (p i) eq)
  have vw : v.val ≠ w.val := fun eq => bc (congrArg (p i) eq)
  rw [s.inside i _ _ u.isLt v.isLt uv,s.inside i _ _ u.isLt w.isLt uw,mi]
  exact mat i (Fin.cast di u) (Fin.cast di v) (Fin.cast di w)
    (fun e => uv (congrArg (fun t : Fin 3 => t.val) e)) (fun e => uw (congrArg (fun t : Fin 3 => t.val) e))
    (fun e => vw (congrArg (fun t : Fin 3 => t.val) e))

lemma forcePath (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (close : (∀ x, ∃ i b, i ≠ b ∧ ForkFree F x i b) → ∀ (c : Fin 3) (f : ℕ → Fin 14),
      (∀ i j, i < j → j < 14 → f i ≠ f j) →
      (∀ i j, i < j → j < 14 → preset i j < 3 →
        F (f i) (f j) = rot c (preset i j)) → False) :
    ∃ x d m p, Star30 F x d m p ∧ PathArms d m ∧ ∀ i, 4 ≤ d i := by
  by_contra! bad
  have fork (x) : ∃ i b, i ≠ b ∧ ForkFree F x i b := by
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    by_cases h : OrientedArms d m
    · obtain ⟨i,di⟩ := bad x d m p s h.1
      have e : d i = 3 := by
        have a := s.range 0
        have b := s.range 1
        have u := s.range 2
        have t := s.sizes
        have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
        rcases split3 i with rfl|rfl|rfl <;> omega
      have ne : ∀ j, j ≠ nextColor j := by decide
      exact ⟨i,_,ne i,forkThin s i e (h.2 i e)⟩
    obtain ⟨i,b,ne,u⟩ := forkOfBad s h
    exact ⟨i,b,ne,u.1⟩
  obtain ⟨x,d,m,p,s,h⟩ := orient14 sy nt
  obtain ⟨i,lt⟩ := bad x d m p s h.1
  have di : d i = 3 := by
    have a := s.range 0
    have b := s.range 1
    have u := s.range 2
    have t := s.sizes
    have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases split3 i with rfl|rfl|rfl <;> omega
  have r := h.2 i di
  have shape : ∃ c, d c = 5 ∧ d (nextColor c) = 5 ∧ d (nextColor (nextColor c)) = 3 ∧
      m (nextColor (nextColor c)) = 258 := by
    have a := s.range 0
    have b := s.range 1
    have e := s.range 2
    have t := s.sizes
    have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases split3 i with rfl|rfl|rfl
    · exact ⟨1,by omega,show d 2 = 5 by omega,di,r⟩
    · exact ⟨2,by omega,show d 0 = 5 by omega,di,r⟩
    · exact ⟨0,by omega,show d 1 = 5 by omega,di,r⟩
  obtain ⟨c,d0,d1,d2,m2⟩ := shape
  have m1 := s.mask (nextColor c)
  simp [d1,twoColorMasks,masks5] at m1
  have m0 := s.mask c
  simp [d0,twoColorMasks,masks5] at m0
  have cyc : nextColor (nextColor (nextColor c)) = c := by
    have : ∀ a, nextColor (nextColor (nextColor a)) = a := by decide
    exact this c
  let f := fun i => if i = 0 then x else p (group553 c i) (slot553 i)
  have bd {i} (lo : 0 < i) (hi : i < 14) : slot553 i < d (group553 c i) := by
    unfold slot553 group553
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < 14) : x ≠ f i ∧ F x (f i) = group553 c i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply close fork c f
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
      simp only [m0,m1,m2]
      split <;> first | contradiction | simp [rot,cyc]

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
