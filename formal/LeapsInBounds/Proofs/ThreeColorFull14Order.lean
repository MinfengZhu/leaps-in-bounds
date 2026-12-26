module
public import LeapsInBounds.Proofs.ThreeColorFull14Sat
public import LeapsInBounds.Proofs.ThreeColorGreen14
import all LeapsInBounds.Proofs.ThreeColorStarCut

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
open Full14Sat
variable {F : Fin 14 → Fin 14 → Fin 3}

def move (r i : ℕ) := if i < 9 then i else 9 + shift r (i-9)

def Good (F : Fin 14 → Fin 14 → Fin 3) (f : ℕ → Fin 14) :=
  (∀ i j, i < j → j < 14 → f i ≠ f j) ∧
  ∀ i j, i < j → j < 14 → preset i j < 3 → F (f i) (f j) = rot 0 (preset i j)

set_option maxHeartbeats 0 in
lemma moveGood (sy : ∀ i j, F i j = F j i) {f} (h : Good F f) {r : ℕ} (hr : r < 10) :
    Good F (f ∘ move r) := by
  have all : ∀ r : Fin 10, ∀ i j : Fin 14, i < j →
      let a := move r.val i.val
      let b := move r.val j.val
      a ≠ b ∧ max a b < 14 ∧ preset (min a b) (max a b) = preset i.val j.val :=
    by decide +kernel
  have aux (i j : ℕ) (ij : i < j) (hj : j < 14) :=
    all ⟨r,hr⟩ ⟨i,by omega⟩ ⟨j,hj⟩ ij
  constructor
  · intro i j ij hj
    obtain ⟨ne,lt,_⟩ := aux i j ij hj
    change move r i ≠ move r j at ne
    change max (move r i) (move r j) < 14 at lt
    rcases lt_or_gt_of_ne ne with l|l
    · exact h.1 _ _ l (by omega)
    exact (h.1 _ _ l (by omega)).symm
  intro i j ij hj c
  have t : move r i ≠ move r j ∧ max (move r i) (move r j) < 14 ∧
      preset (min (move r i) (move r j)) (max (move r i) (move r j)) = preset i j :=
    aux i j ij hj
  obtain ⟨ne,lt,e⟩ := t
  simp only [Function.comp_apply]
  rw [← e] at c ⊢
  rcases lt_or_gt_of_ne ne with l|l
  · rw [min_eq_left l.le,max_eq_right l.le] at c ⊢
    exact h.2 _ _ l (by omega) c
  rw [min_eq_right l.le,max_eq_left l.le] at c ⊢
  rw [sy]
  exact h.2 _ _ l (by omega) c

def rowCost (F : Fin 14 → Fin 14 → Fin 3) (f : ℕ → Fin 14) :=
  Full14Sat.score (fun i => (F (f 1) (f (9+i))).val)

lemma minimize (sy : ∀ i j, F i j = F j i) {g} (h : Good F g) :
    ∃ f, Good F f ∧ ∀ r, r < 10 →
      rowCost F f ≤ Full14Sat.score (fun i => (F (f 1) (f (9+shift r i))).val) := by
  classical
  have ex : ∃ n : ℕ, ∃ f, Good F f ∧ rowCost F f = n := ⟨_,g,h,rfl⟩
  obtain ⟨f,hf,e⟩ := Nat.find_spec ex
  refine ⟨f,hf,fun r hr => ?_⟩
  have m : rowCost F f ≤ rowCost F (f ∘ move r) :=
    e.le.trans (Nat.find_min' ex ⟨_,moveGood sy hf hr,rfl⟩)
  exact m

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
