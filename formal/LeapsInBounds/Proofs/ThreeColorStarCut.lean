module
public import LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorLink14Check
import all LeapsInBounds.Proofs.ThreeColorLink14Sat
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

/-! Exclude a rooted 5,4,4 partition in which both four-sets induce a
square in the color of the five-set. -/
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Link14Sat SmallLinks
variable {n : ℕ} {F : Fin n → Fin n → Fin 3} {x : Fin n}
  {d m : Fin 3 → ℕ} {p : Fin 3 → ℕ → Fin n}

def rot (c : Fin 3) (a : ℕ) : Fin 3 :=
  if a = 0 then c else if a = 1 then nextColor c else nextColor (nextColor c)

lemma sat14 (nt : NoMonoTri30 F) (c : Fin 3) (f : ℕ → Fin n)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot c (preset i j)) : False := by
  let V : Var → Prop := fun | .e i j k => F (f i) (f j) = rot c k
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

def group14 (c : Fin 3) (i : ℕ) : Fin 3 :=
  if i ≤ 5 then c else if i ≤ 9 then nextColor c else nextColor (nextColor c)
def slot14 (i : ℕ) := if i ≤ 5 then i-1 else if i ≤ 9 then i-6 else i-10

public def AdmissibleStar (d m : Fin 3 → ℕ) : Prop :=
  ∀ c, d c = 5 → d (nextColor c) = 4 → d (nextColor (nextColor c)) = 4 →
    m (nextColor c) = 67633410 → m (nextColor (nextColor c)) ≠ 101255430

public theorem starCut (nt : NoMonoTri30 F) (s : Star30 F x d m p) :
    AdmissibleStar d m := by
  intro c d0 d1 d2 m1 m2
  have m0 := s.mask c
  simp [d0,twoColorMasks,masks5] at m0
  have cyc : nextColor (nextColor (nextColor c)) = c := by
    have : ∀ a, nextColor (nextColor (nextColor a)) = a := by decide
    exact this c
  let f := fun i => if i = 0 then x else p (group14 c i) (slot14 i)
  have bd {i} (lo : 0 < i) (hi : i < 14) : slot14 i < d (group14 c i) := by
    unfold slot14 group14
    split_ifs <;> omega
  have edge {i} (lo : 0 < i) (hi : i < 14) : x ≠ f i ∧ F x (f i) = group14 c i := by
    simp only [f,ite_eq_right lo.ne']
    exact s.spoke _ _ (bd lo hi)
  apply sat14 nt c f
  · intro i j ij hj
    by_cases iz : i = 0
    · subst i
      exact (edge ij hj).1
    intro eq
    have ge : group14 c i = group14 c j :=
      (edge (by omega : 0 < i) (by omega)).2.symm.trans
        ((congrArg (F x) eq).trans (edge (by omega) hj).2)
    have sn : slot14 i ≠ slot14 j := by
      have a : ∀ v, v ≠ nextColor v ∧ v ≠ nextColor (nextColor v) ∧
          nextColor v ≠ nextColor (nextColor v) := by decide
      have := a c
      unfold group14 at ge
      unfold slot14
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
      simp only [group14,preset,beq_self_eq_true,ite_true]
      split_ifs <;> rfl
    have hi := bd (by omega : 0 < i) (by omega)
    have h := bd (by omega : 0 < j) hj
    simp only [f,ite_eq_right iz,ite_eq_right (by omega : j ≠ 0)]
    simp only [preset,beq_iff_eq,iz,ite_false,Bool.and_eq_true,decide_eq_true_eq] at k ⊢
    unfold slot14 group14 at hi h ⊢
    split_ifs at k hi h ⊢ <;> try omega
    all_goals
      rw [s.inside _ _ _ hi h (by omega)]
      simp only [m0,m1,m2]
      split <;> first | contradiction | simp [rot,cyc]

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
