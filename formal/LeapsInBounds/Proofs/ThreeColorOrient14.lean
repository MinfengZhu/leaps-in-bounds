module
public import LeapsInBounds.Proofs.ThreeColorPath14
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorOrient14Check
import all LeapsInBounds.Proofs.ThreeColorOrient14Sat

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Orient14Sat SmallLinks Finset

lemma orientPos {V : Var → Prop} (g : ℕ → Var) {l : List ℕ} (a : ℕ)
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

def OrientedFork (F : Fin 14 → Fin 14 → Fin 3) (x : Fin 14) (i b : Fin 3) :=
  ForkFree F x i b ∧ (b = nextColor i → 4 ≤ #(part F x i))

public def OrientedArms (d m : Fin 3 → ℕ) :=
  PathArms d m ∧ ∀ i, d i = 3 → m i = 258

set_option maxHeartbeats 1000000 in
lemma orientTransfer (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (fork : ∀ x, ∃ i b, i ≠ b ∧ OrientedFork F x i b)
    (c : Fin 3) (f : ℕ → Fin 14)
    (inj : ∀ i j, i < j → j < 14 → f i ≠ f j)
    (fixed : ∀ i j, i < j → j < 14 → preset i j < 3 →
      F (f i) (f j) = rot c (preset i j)) :
    False := by
  let V : Var → Prop := fun
    | .e i j k => F (f i) (f j) = rot c k
    | .arm x i b => OrientedFork F (f x) (rot c i) (rot c b)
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
    change OrientedFork F (f x) (rot c a) (rot c b) at q
    exact q.1 _ (mem (by omega) (by omega) (by omega) u)
      _ (mem (by omega) (by omega) (by omega) v) _ (mem (by omega) (by omega) (by omega) w)
      (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega))
      (ne (by omega) (by omega) (by omega)) ((eq _ _ _).mp r) ((eq _ _ _).mp t)
  · intro x b a u z h sel
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    change OrientedFork F (f x) (rot c b) (rot c ((b+1)%3)) at sel
    have cyc : ∀ v : Fin 3, rot v 1 = nextColor (rot v 0) ∧
        rot v 2 = nextColor (rot v 1) ∧ rot v 0 = nextColor (rot v 2) := by decide
    have degree := sel.2 (by
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl
      · exact (cyc c).1
      · exact (cyc c).2.1
      · exact (cyc c).2.2)
    have surj : Function.Surjective (fun i : Fin 14 => f i.val) := by
      apply Finite.surjective_of_injective
      intro i j h
      exact Fin.ext (by by_contra l; exact ne i.isLt j.isLt l h)
    have ns : ¬part F (f x) (rot c b) ⊆ ({f a,f u,f z} : Finset _) := by
      intro sub
      have := degree.trans (card_le_card sub)
      have small : #({f a,f u,f z} : Finset _) ≤ 3 := card_le_three
      omega
    obtain ⟨w,hw,hout⟩ := Finset.not_subset.mp ns
    obtain ⟨j,rfl⟩ := surj w
    obtain ⟨hj,t⟩ := mem_filter.mp hw
    have jx := (mem_erase.mp hj).1
    apply orientPos (fun y => edge x y b) j.val _ ((eq _ _ _).mpr t)
    simp [outside,j.isLt]
    simp at hout
    exact ⟨⟨⟨fun e => jx (congrArg f e),fun e => hout.1 (congrArg f e)⟩,
      fun e => hout.2.1 (congrArg f e)⟩,fun e => hout.2.2 (congrArg f e)⟩


def edge3 (i : Fin 3) (u v : Fin 3) :=
  if bit 65798 u v then nextColor i else nextColor (nextColor i)

lemma fork3 {x d m p} (s : Star30 F x d m p) (i : Fin 3) (di : d i = 3)
    (mi : m i = 65798) : OrientedFork F x i (nextColor (nextColor i)) := by
  have mat : ∀ j u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w →
      edge3 j u v = nextColor (nextColor j) → edge3 j u w ≠ nextColor (nextColor j) := by decide
  have diff : ∀ j, nextColor (nextColor j) ≠ nextColor j := by decide
  refine ⟨?_,fun e => (diff i e).elim⟩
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

lemma forkOfBad {x d m p} (s : Star30 F x d m p) (bad : ¬OrientedArms d m) :
    ∃ i b, i ≠ b ∧ OrientedFork F x i b := by
  by_cases h : PathArms d m
  · have q : ¬∀ i, d i = 3 → m i = 258 := fun e => bad ⟨h,e⟩
    push Not at q
    obtain ⟨i,di,mi⟩ := q
    have r := s.mask i
    simp [di,twoColorMasks,masks3,mi] at r
    have ne : ∀ j, j ≠ nextColor (nextColor j) := by decide
    exact ⟨i,_,ne i,fork3 s i di r⟩
  obtain ⟨i,b,ne,ff⟩ := s.fork h
  refine ⟨i,b,ne,ff,fun _ => ?_⟩
  rw [s.card]
  unfold PathArms at h
  push Not at h
  obtain ⟨j,dj,_⟩ := h
  have a := s.range 0
  have b := s.range 1
  have e := s.range 2
  have t := s.sizes
  have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  rcases split3 i with rfl|rfl|rfl <;> rcases split3 j with rfl|rfl|rfl <;> omega

def group553 (c : Fin 3) (i : ℕ) : Fin 3 :=
  if i ≤ 5 then c else if i ≤ 10 then nextColor c else nextColor (nextColor c)
def slot553 (i : ℕ) := if i ≤ 5 then i-1 else if i ≤ 10 then i-6 else i-11

public theorem orient14 (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ x d m p, Star30 F x d m p ∧ OrientedArms d m := by
  by_contra! bad
  have fork (x) : ∃ i b, i ≠ b ∧ OrientedFork F x i b := by
    obtain ⟨d,m,p,s⟩ := greenStar (by decide) sy nt x
    exact forkOfBad s (bad x d m p s)
  obtain ⟨x,d,m,p,s,h⟩ := path14 sy nt
  have q : ¬∀ i, d i = 3 → m i = 258 := fun e => bad x d m p s ⟨h,e⟩
  push Not at q
  obtain ⟨i,di,mi⟩ := q
  have r := s.mask i
  simp [di,twoColorMasks,masks3,mi] at r
  have shape : ∃ c, d c = 5 ∧ d (nextColor c) = 5 ∧ d (nextColor (nextColor c)) = 3 ∧
      m (nextColor (nextColor c)) = 65798 := by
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
  apply orientTransfer sy nt fork c f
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
