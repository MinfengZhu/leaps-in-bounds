module
import Mathlib.Tactic.FinCases
public import LeapsInBounds.Proofs.ThreeColorCatalogRoots
public import LeapsInBounds.Proofs.ThreeColorLargeLinks
public import LeapsInBounds.Proofs.ThreeColorFull14
public import LeapsInBounds.Proofs.ThreeColorFull14Order
import LeapsInBounds.Proofs.ThreeColorFull14Check
import all LeapsInBounds.Proofs.ThreeColorFull14
import all LeapsInBounds.Proofs.ThreeColorFull14Order
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorCatalogCommon
import all LeapsInBounds.Proofs.ThreeColorGreen14
import all LeapsInBounds.Proofs.ThreeColorCatalog14

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.Catalog31
open Full14Sat SmallLinks

def arm (i : ℕ) : Fin 3 := if i ≤ 4 then 0 else if i ≤ 8 then 1 else 2
def off (i : ℕ) := if i ≤ 4 then i-1 else if i ≤ 8 then i-5 else i-9
def len (a : Fin 3) := if a = 2 then 5 else 4
def mask (a : Fin 3) : ℕ := if a = 2 then 51842713862 else 33622278

set_option maxHeartbeats 0 in
lemma facts : ∀ i j : Fin 14, i < j →
    off j < len (arm j) ∧ (i.val = 0 → arm j = rot 0 (preset i j)) ∧
    (0 < i.val → arm i = arm j → off i ≠ off j) ∧
    (0 < i.val → preset i j < 3 → arm i = arm j ∧
      (if (mask (arm i)).testBit (8*off i+off j) then nextColor (arm i)
       else nextColor (nextColor (arm i))) = rot 0 (preset i j)) := by decide +kernel

variable {F : Fin 14 → Fin 14 → Fin 3}
lemma full (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    {x d m p} (s : Star30 F x d m p) (q : PathArms d m) (l : ∀ i, 4 ≤ d i) :
    ∃ k, k < 527 ∧ Represents (template k) F := by
  obtain ⟨c,hc⟩ : ∃ c : Fin 3, ∀ a : Fin 3, d (rot c a.val) = len a := by
    have sz := s.sizes
    have a := l 0
    have b := l 1
    have g := l 2
    rcases (show d 0 = 5 ∨ d 1 = 5 ∨ d 2 = 5 by omega) with h|h|h
    · refine ⟨1,?_⟩
      intro i; fin_cases i <;> simp [rot,nextColor,len] <;> omega
    · refine ⟨2,?_⟩
      intro i; fin_cases i <;> simp [rot,nextColor,len] <;> omega
    · refine ⟨0,?_⟩
      intro i; fin_cases i <;> simp [rot,nextColor,len] <;> omega
  have inj : ∀ c : Fin 3, ∀ a b : Fin 3, rot c a.val = rot c b.val → a = b := by decide
  let R := Equiv.ofBijective (fun a : Fin 3 => rot c a.val)
    (Finite.injective_iff_bijective.mp (fun _ _ => inj c _ _))
  have dl : ∀ a, d (R a) = len a := hc
  have ml : ∀ a, m (R a) = mask a := by
    intro a
    by_cases e : a = 2
    · have h := s.mask (R a)
      simpa [dl,len,e,twoColorMasks,masks5,mask] using h
    simpa [mask,e] using q (R a) (by simp [dl,len,e])
  have next (a) : nextColor (R a) = R (nextColor a) := by
    have t : ∀ u v : Fin 3, nextColor (rot u v.val) = rot u (nextColor v).val := by decide
    exact t c a
  let G := fun i j => R.symm (F i j)
  have sym : ∀ i j, G i j = G j i := fun i j => congrArg R.symm (sy i j)
  have no : NoMonoTri30 G := fun i j k ij ik jk h e =>
    nt i j k ij ik jk (R.symm.injective h) (R.symm.injective e)
  let f := fun i => if i = 0 then x else p (R (arm i)) (off i)
  have bound (i : ℕ) (hi : 0 < i) (hu : i < 14) : off i < d (R (arm i)) := by
    rw [dl]; exact (facts 0 ⟨i,hu⟩ hi).1
  have good : FullCover.Good G f := by
    constructor
    · intro i j ij hj
      have u := s.spoke _ _ (bound j (by omega) hj)
      by_cases z : i = 0
      · simpa [f,z,show j ≠ 0 by omega] using u.1
      simp only [f,ite_eq_right z,ite_eq_right (show j ≠ 0 by omega)]
      intro e
      have v := s.spoke _ _ (bound i (by omega) (by omega))
      rw [e] at v
      have same := R.injective (v.2.symm.trans u.2)
      have ne := (facts ⟨i,by omega⟩ ⟨j,hj⟩ ij).2.2.1 (by exact Nat.pos_of_ne_zero z) same
      rw [← same] at e
      exact s.inj _ _ _ (bound i (by omega) (by omega)) (by rw [same]; exact bound j (by omega) hj) ne e
    intro i j ij hj lt
    have t := (facts ⟨i,by omega⟩ ⟨j,hj⟩ ij).2
    have u := bound j (by omega) hj
    apply R.symm_apply_eq.mpr
    by_cases z : i = 0
    · simp only [f,z,ite_true,ite_eq_right (show j ≠ 0 by omega)]
      subst i
      exact (s.spoke _ _ u).2.trans (congrArg R (t.1 rfl))
    obtain ⟨same,eq⟩ := t.2.2 (Nat.pos_of_ne_zero z) lt
    change arm i = arm j at same
    simp only [f,ite_eq_right z,ite_eq_right (show j ≠ 0 by omega),← same]
    rw [s.inside _ _ _ (bound i (by omega) (by omega)) (by rw [same]; exact u)
      (t.2.1 (Nat.pos_of_ne_zero z) same),ml,next,next,← eq]
    simp only [apply_ite R]
  obtain ⟨g,h,least⟩ := FullCover.minimize sym good
  obtain ⟨k,hk,e,he⟩ := FullCover.transfer impossible sym no g least h.1 h.2
  exact ⟨k,hk,e,R.toEmbedding,fun i j ne => R.symm_apply_eq.mp (he i j ne)⟩

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.Catalog31
