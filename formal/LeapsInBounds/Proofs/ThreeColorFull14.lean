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
public import LeapsInBounds.Proofs.ThreeColorFull14Sat

public import LeapsInBounds.Proofs.ThreeColorGreen14
import all LeapsInBounds.Proofs.ThreeColorGreen14
public import LeapsInBounds.Proofs.ThreeColorFull14Facts
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
open Full14Sat SmallLinks Finset


variable {F : Fin 14 → Fin 14 → Fin 3}

lemma fixedMatch (sy : ∀ i j, F i j = F j i) (f : ℕ → Fin 14)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (p k : ℕ) (hk : k < 527)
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

set_option maxHeartbeats 1500000 in
lemma transfer (refute : ∀ V, ¬ Inputs V)
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (f : ℕ → Fin 14)
    (least : ∀ r, r < 10 →
      Full14Sat.score (fun i => (F (f 1) (f (9+i))).val) ≤
      Full14Sat.score (fun i => (F (f 1) (f (9+shift r i))).val))
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot 0 (preset i j)) :
    ∃ k, k < 527 ∧ FixedCopy (template k) F := by
  by_contra bad
  let V : Var → Prop := fun
    | .e i j k => k < 3 ∧ F (f i) (f j) = rot 0 k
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
  · intro a b c d t r hr ha hb hc hd ht
    have conv {i j k} (h : V (.e i j k)) : (F (f i) (f j)).val = k := by
      have id : ∀ u : Fin 3, (rot 0 u.val).val = u.val := by decide
      exact (congrArg Fin.val h.2).trans (id ⟨k,h.1⟩)
    simp only [improves,Bool.and_eq_true,decide_eq_true_eq] at hr
    have h := least r hr.1
    let row := fun i => (F (f 1) (f (9+i))).val
    have eq (i : ℕ) (hi : i < 5) : row i = [a,b,c,d,t].getD i 0 := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
      · exact conv ha
      · exact conv hb
      · exact conv hc
      · exact conv hd
      · exact conv ht
    have bound : ∀ r : Fin 10, ∀ i : Fin 5, shift r.val i.val < 5 := by decide +kernel
    have bnd (i : ℕ) (hi : i < 5) : shift r i < 5 := bound ⟨r,hr.1⟩ ⟨i,hi⟩
    change Full14Sat.score row ≤ Full14Sat.score (fun i => row (shift r i)) at h
    unfold Full14Sat.score at h
    dsimp only at h
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),
        eq _ (bnd 0 (by decide)),eq _ (bnd 1 (by decide)),eq _ (bnd 2 (by decide)),
        eq _ (bnd 3 (by decide)),eq _ (bnd 4 (by decide))] at h
    exact not_lt_of_ge h hr.2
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

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
