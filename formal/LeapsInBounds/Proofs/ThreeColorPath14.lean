module
public import LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorSquareCheck
import all LeapsInBounds.Proofs.ThreeColorSquareSat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SquareSat SmallLinks Finset

lemma refutesPos {V : Var → Prop} (g : ℕ → Var) {l : List ℕ} (a : ℕ)
    (h : a ∈ l) (q : V (g a)) : SatKernel.Refutes V (l.map fun y => (true,g y)) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    change (¬V (g x)) → SatKernel.Refutes V (xs.map fun y => (true,g y))
    intro no
    rcases List.mem_cons.mp h with rfl|h
    · exact (no q).elim
    exact ih h

variable {F : Fin 14 → Fin 14 → Fin 3}
set_option maxHeartbeats 1000000 in
lemma squareTransfer (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (degree : ∀ x i, 4 ≤ #(part F x i)) (fork : ∀ x, ∃ i b, i ≠ b ∧ ForkFree F x i b)
    (c : Fin 3) (f : ℕ → Fin 14) (m : Fin 3 → ℕ)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot c (preset i j))
    (hm : ∀ s, 1 ≤ s → s ≤ 2 → m (rot c s) ∈ masks4)
    (useM : ∀ s k i j, 1 ≤ s → s ≤ 2 → i < j → j < 4 →
      m (rot c s) = matrix k → F (f (start s+i)) (f (start s+j)) = rot c (entry s k i j)) :
    False := by
  let V : Var → Prop := fun
    | .e i j k => F (f i) (f j) = rot c k
    | .mask s k => m (rot c s) = matrix k
    | .arm x i b => ForkFree F (f x) (rot c i) (rot c b)
  have eq (i j b) : V (edge i j b) ↔ F (f i) (f j) = rot c b := by
    rcases le_total i j with h|h
    · simp [edge,min_eq_left h,max_eq_right h,V]
    · simp [edge,min_eq_right h,max_eq_left h,V,sy (f j) (f i)]
  have ne {i j} (hi : i < 14) (hj : j < 14) (h : i ≠ j) : f i ≠ f j := by
    rcases lt_or_gt_of_ne h with l|l
    · exact inj i j l hj
    exact (inj j i l hi).symm
  have mem {x i b} (hx : x < 14) (hi : i < 14) (h : x ≠ i) (a : V (edge x i b)) :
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
  · intro i j a b h r t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have diff : ∀ v : Fin 3, rot v 0 ≠ rot v 1 ∧ rot v 0 ≠ rot v 2 ∧ rot v 1 ≠ rot v 2 := by decide
    have e : rot c a = rot c b := Eq.trans (Eq.symm r) t
    have := diff c
    rcases (show (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=1 ∧ b=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all only [ne_eq,not_true_eq_false,and_false,false_and]
  · intro s h a b z
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have r := hm s h.1 h.2
    simp [masks4] at r
    exact r.elim a (fun t => t.elim b z)
  · intro s k i j h a no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no (useM s k i j (by omega) (by omega) (by omega) (by omega) a)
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
      (ne (by omega) (by omega) (by omega)) ((eq _ _ _).mp r) ((eq _ _ _).mp t)
  · intro x b a u z _
    have surj : Function.Surjective (fun i : Fin 14 => f i.val) := by
      apply Finite.surjective_of_injective
      intro i j h
      exact Fin.ext (by by_contra l; exact ne i.isLt j.isLt l h)
    have ns : ¬part F (f x) (rot c b) ⊆ ({f a,f u,f z} : Finset _) := by
      intro sub
      have := (degree (f x) (rot c b)).trans (card_le_card sub)
      have small : #({f a,f u,f z} : Finset _) ≤ 3 := card_le_three
      omega
    obtain ⟨w,hw,hout⟩ := Finset.not_subset.mp ns
    obtain ⟨j,rfl⟩ := surj w
    obtain ⟨hj,t⟩ := mem_filter.mp hw
    have jx := (mem_erase.mp hj).1
    apply refutesPos (fun y => edge x y b) j.val _ ((eq _ _ _).mpr t)
    simp [outside,j.isLt]
    simp at hout
    exact ⟨⟨⟨fun e => jx (congrArg f e),fun e => hout.1 (congrArg f e)⟩,
      fun e => hout.2.1 (congrArg f e)⟩,fun e => hout.2.2 (congrArg f e)⟩

/-- A triangle-free 14-vertex coloring admits a root of type 553,
or of type 544 with paths on both four-sets. -/
public theorem path14 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ x d m p, Star30 F x d m p ∧ PathArms d m := by
  by_contra! bad
  have fork (x) : ∃ i b, i ≠ b ∧ ForkFree F x i b := by
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    exact s.fork (bad x d m p s)
  have degree (x i) : 4 ≤ #(part F x i) := by
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    rw [s.card]
    have h := bad x d m p s
    unfold PathArms at h
    push Not at h
    obtain ⟨j,dj,_⟩ := h
    have a := s.range 0
    have b := s.range 1
    have e := s.range 2
    have t := s.sizes
    have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    rcases split3 i with rfl|rfl|rfl <;> rcases split3 j with rfl|rfl|rfl <;> omega
  let x : Fin 14 := 0
  obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
  have shape : ∃ c, d c = 5 ∧ d (nextColor c) = 4 ∧ d (nextColor (nextColor c)) = 4 := by
    have l (i) : 4 ≤ d i := by rw [← s.card]; exact degree x i
    have a := l 0
    have b := l 1
    have e := l 2
    have t := s.sizes
    rcases (show d 0 = 5 ∨ d 1 = 5 ∨ d 2 = 5 by omega) with h|h|h
    · exact ⟨0,h,show d 1 = 4 by omega,show d 2 = 4 by omega⟩
    · exact ⟨1,h,show d 2 = 4 by omega,show d 0 = 4 by omega⟩
    · exact ⟨2,h,show d 0 = 4 by omega,show d 1 = 4 by omega⟩
  obtain ⟨c,d0,d1,d2⟩ := shape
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
  apply squareTransfer sy nt degree fork c f m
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
    simp only [preset,beq_iff_eq,iz,ite_false] at k ⊢
    unfold slot14 group14 at hi h ⊢
    split_ifs at k hi h ⊢ <;> try omega
    all_goals
      rw [s.inside _ _ _ hi h (by omega)]
      simp only [m0]
      split <;> first | contradiction | simp [rot]
  · intro a lo hi
    rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
    · have h := s.mask (nextColor c)
      rw [d1] at h
      exact h
    · have h := s.mask (nextColor (nextColor c))
      rw [d2] at h
      exact h
  · intro a k i j lo hi ij hj mk
    rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
    · have at1 (u : ℕ) (hu : u < 4) : f (start 1+u) = p (nextColor c) u := by
        change f (6+u) = _
        simp [f,group14,slot14,show ¬6+u ≤ 5 by omega,show 6+u ≤ 9 by omega]
      change m (nextColor c) = _ at mk
      rw [at1 i (by omega),at1 j hj,s.inside _ _ _ (by omega) (by omega) ij.ne,mk]
      cases e : (matrix k).testBit (8*i+j) <;> simp [entry,e,cyc,rot]
    · have at2 (u : ℕ) (_hu : u < 4) : f (start 2+u) = p (nextColor (nextColor c)) u := by
        change f (10+u) = _
        simp [f,group14,slot14,show ¬10+u ≤ 5 by omega,show ¬10+u ≤ 9 by omega]
      change m (nextColor (nextColor c)) = _ at mk
      rw [at2 i (by omega),at2 j hj,s.inside _ _ _ (by omega) (by omega) ij.ne,mk]
      cases e : (matrix k).testBit (8*i+j) <;> simp [entry,e,cyc,rot]

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
