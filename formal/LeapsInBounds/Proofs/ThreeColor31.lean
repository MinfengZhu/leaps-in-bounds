module
public import LeapsInBounds.Statements.ThreeColorRamsey
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import Mathlib.Tactic.Ring
/-!
## Necessary conditions at order 31
Count ordered green triangles together with a vertex missed by the triangle.
A vertex with 15 green neighbors contributes a deficit of at least 56, and one with
16 contributes a deficit of at least 176. A vertex with 14 green neighbors has
surplus at most 152. Only an unusually dense neighborhood can offset a deficit.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} [Fintype W] [DecidableEq W] {G H K : SimpleGraph W} {S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

omit [Fintype W] in
lemma eight (s : #S = 8) (cov : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → H.Adj a b ∨ K.Adj a b)
    (dis : ∀ ⦃a b⦄, H.Adj a b → K.Adj a b → False) (h : NoTri H S) (k : Avoid K S 4)
    {v} (hv : v ∈ S) :
    2 * D K S v - 2 ≤ M K (N K S v) := by
  let A := N K S v
  let U := N H S v
  have sub : A ⊆ S := filter_subset _ _
  have sub' : U ⊆ S := filter_subset _ _
  have blue {a} (ha : a ∈ U) := (mem_filter.mp ha).2
  have green {a} (ha : a ∈ A) := (mem_filter.mp ha).2
  have all {a b} (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) : K.Adj a b :=
    (cov (sub' ha) (sub' hb) ne).resolve_left (h hv (sub' ha) (sub' hb) (blue ha) (blue hb))
  have g : Duo H K A := ⟨fun _ _ _ i j l => h (sub i) (sub j) (sub l),totN k hv,
    fun _ _ i j => cov (sub i) (sub j),dis⟩
  have sum : #U + #A = 7 := by
    have eq : U ∪ A = S.erase v := by
      ext x
      simp only [U,A,N,mem_union,mem_filter,mem_erase]
      constructor
      · rintro (⟨t,e⟩|⟨t,e⟩) <;> exact ⟨e.ne.symm,t⟩
      · rintro ⟨ne,t⟩
        exact (cov hv t ne.symm).imp (And.intro t) (And.intro t)
    have d : Disjoint U A := Finset.disjoint_left.mpr fun _ u a => dis (blue u) (green a)
    rw [← card_union_of_disjoint d,eq,card_erase_of_mem hv,s]
  have uc : #U ≤ 3 := by
    by_contra! e
    obtain ⟨T,u,t⟩ := le_card_iff_exists_subset_card.mp (show 4 ≤ #U by omega)
    exact k T (u.trans sub') ⟨fun _ i _ j => all (u i) (u j),t⟩
  have size := g.size
  change 2 * (#A : ℤ) - 2 ≤ M K A
  have bal : M H A + M K A = (#A : ℤ) * ((#A : ℤ) - 1) := by
    unfold M
    rw [← sum_add_distrib,sum_congr rfl (fun x hx => dw g hx),sum_const,nsmul_eq_mul]
  by_cases c : #A = 5
  · have b : M H A ≤ ∑ _x ∈ A, (2 : ℤ) := by
      apply sum_le_sum
      intro x hx
      have := g.cap hx
      unfold D
      omega
    rw [sum_const,nsmul_eq_mul,c] at b
    rw [c] at bal ⊢
    omega
  have a4 : #A = 4 := by omega
  have u3 : #U = 3 := by omega
  suffices no : ¬ Square H K A by
    have z := four g a4 no
    rw [a4] at bal ⊢
    omega
  rintro ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,ad,ac,bd⟩
  have alt (x) (hx : x ∈ U) :
      (K.Adj x a ∧ K.Adj x c) ∨ (K.Adj x b ∧ K.Adj x d) := by
    have t {y} (hy : y ∈ A) := cov (sub' hx) (sub hy)
      (fun e => dis (e ▸ blue hx) (green hy))
    have f {y z} (hy : y ∈ A) (hz : z ∈ A) (e : H.Adj y z) (l : H.Adj x y) :
        K.Adj x z := (t hz).resolve_left (fun j => h (sub' hx) (sub hy) (sub hz) l j e)
    rcases t ha with r|r
    · exact .inr ⟨f ha hb ab r,f ha hd ad r⟩
    rcases t hc with l|l
    · exact .inr ⟨f hc hb bc.symm l,f hc hd cd l⟩
    exact .inl ⟨r,l⟩
  have no {x y a b} (i : x ∈ U) (j : y ∈ U) (ne : x ≠ y)
      (m : a ∈ A) (n : b ∈ A) (e : K.Adj a b)
      (l : K.Adj x a ∧ K.Adj x b) (r : K.Adj y a ∧ K.Adj y b) : False := by
    exact totN k (sub' i) (mem_filter.mpr ⟨sub' j,all i j ne⟩)
      (mem_filter.mpr ⟨sub m,l.1⟩) (mem_filter.mpr ⟨sub n,l.2⟩) r.1 r.2 e
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp u3
  have i : x ∈ U := by rw [eq];simp
  have j : y ∈ U := by rw [eq];simp
  have l : z ∈ U := by rw [eq];simp
  rcases alt x i with r|r <;> rcases alt y j with t|t <;> rcases alt z l with u|u
  all_goals first
    | exact no i j xy ha hc ac r t
    | exact no i j xy hb hd bd r t
    | exact no i l xz ha hc ac r u
    | exact no i l xz hb hd bd r u
    | exact no j l yz ha hc ac t u
    | exact no j l yz hb hd bd t u

def bonus (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (v : W) : ℤ :=
  if D G S v = 8 then 2 else 0

def addend (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (v x : W) : ℤ :=
  if G.Adj v x then bonus G S v else 0

omit [Fintype W] [DecidableEq W] in
lemma addendSum (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) :
    ∑ x ∈ S, addend G S v x = 8 * bonus G S v := by
  unfold addend
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change D G S v * _ = _
  unfold bonus
  split <;> simp_all

section
omit [Fintype W]
lemma part31 (p : Paint G H K S) (k : Avoid K S 4) {x v} (hx : x ∈ S) (hv : v ∈ S)
    (d : Duo H K ((exc K S x v).filter (G.Adj v))) :
    2 * (#((exc K S x v).filter (G.Adj v)) : ℤ) - 4 + addend G S v x ≤
    M K ((exc K S x v).filter (G.Adj v)) := by
  have l := duoLower d
  unfold addend bonus
  split
  next e =>
    split
    next c =>
      let U := N G S v
      have sub : U ⊆ S := filter_subset _ _
      have cov : ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ≠ b → H.Adj a b ∨ K.Adj a b :=
        fun _ _ i j ne => (p.cov (sub i) (sub j) ne).resolve_left
          (p.g hv (sub i) (sub j) (mem_filter.mp i).2 (mem_filter.mp j).2)
      have t := eight (S := U) (by unfold D at c; unfold U N; omega) cov p.hk
        (p.sub sub).h (k.sub sub) (v := x) (mem_filter.mpr ⟨hx,e⟩)
      have eq : (exc K S x v).filter (G.Adj v) = N K U x := by
        ext y
        simp only [exc,N,U,mem_filter]
        exact ⟨fun ⟨⟨⟨i,j⟩,_⟩,m⟩ => ⟨⟨i,m⟩,j⟩,
          fun ⟨⟨i,m⟩,j⟩ => ⟨⟨⟨i,j⟩,p.gk m⟩,m⟩⟩
      rw [eq]
      change 2 * (#(N K U x) : ℤ) - 2 ≤ _ at t
      omega
    next => omega
  next => omega

lemma stronger (p : Paint G H K S) (kk : Avoid K S 4) {x v} (hx : x ∈ S) (hv : v ∈ S)
    (ne : ¬ K.Adj x v) :
    2 * (#(exc K S x v) : ℤ) - 8 + addend G S v x + addend H S v x ≤ M K (exc K S x v) := by
  let T := exc K S x v
  have u : T ⊆ N K S x := filter_subset _ _
  have sub : T ⊆ S := u.trans (filter_subset _ _)
  have out : v ∉ T := fun m => ne (mem_filter.mp (u m)).2
  have miss : ∀ y ∈ T, ¬K.Adj v y := fun _ m => (mem_filter.mp m).2
  have k : NoTri K T := fun _ _ _ i j l => totN kk hx (u i) (u j) (u l)
  let A := T.filter (G.Adj v)
  let B := T.filter (H.Adj v)
  have a : A ⊆ T := filter_subset _ _
  have b : B ⊆ T := filter_subset _ _
  have all : A ∪ B = T := by
    apply Subset.antisymm (union_subset a b)
    intro x hx
    rcases p.cov hv (sub hx) (fun e => out (e.symm ▸ hx)) with l|l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,l⟩)
    · exact (miss x hx l).elim
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ i j => p.gh (mem_filter.mp i).2 (mem_filter.mp j).2
  have da : Duo H K A := by
    have q := p.sub (a.trans sub)
    refine ⟨q.h,fun _ _ _ i j l => k (a i) (a j) (a l),?_,q.hk⟩
    exact fun _ _ i j ne => (q.cov i j ne).resolve_left
      (p.g hv (sub (a i)) (sub (a j)) (mem_filter.mp i).2 (mem_filter.mp j).2)
  have db : Duo G K B := by
    have q := p.flip.sub (b.trans sub)
    refine ⟨q.h,fun _ _ _ i j l => k (b i) (b j) (b l),?_,q.hk⟩
    exact fun _ _ i j ne => (q.cov i j ne).resolve_left
      (p.h hv (sub (b i)) (sub (b j)) (mem_filter.mp i).2 (mem_filter.mp j).2)
  have h : M K A + M K B ≤ M K T := by
    unfold M
    conv_rhs => arg 1; rw [← all]
    rw [sum_union dis]
    exact add_le_add (sum_le_sum fun _ _ => Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ a)))
      (sum_le_sum fun _ _ => Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ b)))
  have a1 := part31 p kk hx hv da
  have b1 := part31 p.flip kk hx hv db
  have e := card_union_of_disjoint dis
  rw [all] at e
  dsimp only [A,B,T] at h e
  omega

lemma oneOut31 (p : Paint G H K S) (k : Avoid K S 4) {x w} (hx : x ∈ S) (hw : w ∈ S) :
    2 * D K S x - 8 - 2 * B K S x w -
      (if K.Adj x w then 2 * D K S x - 8 - 2 * B K S x w else 0) +
      (if x = w then 8 else 0) + addend G S w x + addend H S w x ≤
      (if K.Adj x w then 0 else M K (exc K S x w)) := by
  by_cases eq : x = w
  · subst w
    have l : B K S x x = D K S x := by simp [B,D,N,filter_filter]
    simp only [addend,l,SimpleGraph.irrefl,ite_false,ite_true]
    have e : 0 ≤ M K (exc K S x x) := sum_nonneg fun z _ => dpos K _ z
    omega
  by_cases a : K.Adj x w
  · simp [a,eq,addend,show ¬G.Adj w x from fun h => p.gk h a.symm,show ¬H.Adj w x from fun h => p.hk h a.symm]
  simp only [ite_eq_right a,ite_eq_right eq,sub_zero,add_zero]
  have lo := stronger p k hx hw a
  have t := card_filter_add_card_filter_not (s := N K S x) (K.Adj w)
  change #((N K S x).filter (K.Adj w)) + #(exc K S x w) = #(N K S x) at t
  change 2 * (#(N K S x) : ℤ) - 8 - 2 * (#((N K S x).filter (K.Adj w)) : ℤ) + addend G S w x + addend H S w x ≤ _
  omega

lemma lowerMiss31 (p : Paint G H K S) (k : Avoid K S 4) :
    (∑ x ∈ S, ((#S : ℤ) * (2 * D K S x - 8) - 2 * (D K S x * D K S x) -
      (D K S x * (2 * D K S x - 8) - 2 * M K (N K S x)) + 8 + 8 * bonus G S x + 8 * bonus H S x)) ≤ Z K S (miss K S) := by
  rw [byOut]
  have l := sum_le_sum (s := S) fun x hx => sum_le_sum (s := S) fun w hw => oneOut31 p k hx hw
  have eq (x) (hx : x ∈ S) :
      (∑ w ∈ S, (2 * D K S x - 8 - 2 * B K S x w -
      (if K.Adj x w then 2 * D K S x - 8 - 2 * B K S x w else 0) +
      (if x = w then 8 else 0))) =
      (#S : ℤ) * (2 * D K S x - 8) - 2 * (∑ z ∈ N K S x, D K S z) -
      (D K S x * (2 * D K S x - 8) - 2 * M K (N K S x)) + 8 := by
    have line (A : Finset W) :
        (∑ w ∈ A, (2 * D K S x - 8 - 2 * B K S x w)) =
        (#A : ℤ) * (2 * D K S x - 8) - 2 * ∑ w ∈ A, B K S x w := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have diag : (∑ w ∈ S, if x = w then (8 : ℤ) else 0) = 8 := by simp [hx]
    rw [sum_add_distrib,diag,sum_sub_distrib,← sum_filter,line,line,sumB]
    rfl
  have extra (A : SimpleGraph W) [DecidableRel A.Adj] :
      ∑ x ∈ S, ∑ w ∈ S, addend A S w x = ∑ w ∈ S, 8 * bonus A S w := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => addendSum A w
  rw [sum_congr rfl (fun x _ => sum_add_distrib),sum_add_distrib,extra,
    sum_congr rfl (fun x _ => sum_add_distrib),sum_add_distrib,extra,sum_congr rfl eq] at l
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, sumNB] at l ⊢
  exact l

end
def score (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) : ℤ :=
  let d := D K S x
  let m := M K (N K S x)
  let q := ∑ y ∈ N K S x, B K S x y * B K S x y
  m * (#S : ℤ) - 3 * (m * d) + 3 * q -
    ((#S : ℤ) * (2*d-8) - 2*(d*d) - (d*(2*d-8)-2*m) + 8 + 8 * bonus G S x + 8 * bonus H S x)

omit [Fintype W] in
lemma nonnegScore (p : Paint G H K S) (k : Avoid K S 4) :
    0 ≤ ∑ x ∈ S, score G H K S x := by
  have hi := upperMiss (K := K) (S := S)
  rw [zfirst,zfirst,zpair,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib] at hi
  unfold score
  rw [sum_sub_distrib]
  exact sub_nonneg.mpr ((lowerMiss31 p k).trans hi)

lemma cases31 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31)
    {x} (hx : x ∈ S) :
    (D K S x = 14 ∧ D G S x = 8 ∧ D H S x = 8 ∧ score G H K S x ≤ 152 ∧
      score G H K S x ≤ 11 * M K (N K S x) - 618) ∨
    (D K S x = 15 ∧ score G H K S x ≤ -56 ∧ M K (N K S x) = 70) ∨ (D K S x = 16 ∧ score G H K S x ≤ -176 ∧ M K (N K S x) = 80) := by
  have h := p.total hx
  have a := p_2_3_4 W G H K _ (fun _ u _ v => p.cov (mem_filter.mp u).1 (mem_filter.mp v).1)
    (p.g.avoid.nbr hx (filter_subset (G.Adj x) S) (fun _ hw => (mem_filter.mp hw).2))
    (p.h.avoid.sub (filter_subset _ _)) (k.sub (filter_subset _ _))
  have b := p_2_3_4.swap W G H K _ (fun _ u _ v => p.cov (mem_filter.mp u).1 (mem_filter.mp v).1)
    (p.g.avoid.sub (filter_subset _ _))
    (p.h.avoid.nbr hx (filter_subset (H.Adj x) S) (fun _ hw => (mem_filter.mp hw).2))
    (k.sub (filter_subset _ _))
  have q := p.sub (filter_subset (K.Adj x) S)
  have c := p_3_3_3 W G H K _ (fun _ u _ v => q.cov u v)
    q.g.avoid q.h.avoid (totN k hx).avoid
  have deg : D K S x = 14 ∨ D K S x = 15 ∨ D K S x = 16 := by unfold D; omega
  let T := N K S x
  let m := M K T
  let sq := ∑ y ∈ T, B K S x y * B K S x y
  have line (y) (hy : y ∈ T) : D K S x - 11 ≤ B K S x y ∧ B K S x y ≤ 5 :=
    size3 q (totN k hx) hy
  have card : (#T : ℤ) = D K S x := rfl
  have e : score G H K S x = m * 31 - 3 * (m * D K S x) + 3 * sq -
      (31 * (2*D K S x-8) - 2*(D K S x*D K S x) -
        (D K S x*(2*D K S x-8)-2*m) + 8 + 8 * bonus G S x + 8 * bonus H S x) := by
    unfold score
    rw [sz]
    rfl
  rcases deg with u|u
  · have cap : m ≤ 70 := by
      have l : m ≤ ∑ _y ∈ T, (5:ℤ) := sum_le_sum fun y hy => (line y hy).2
      rw [sum_const,nsmul_eq_mul,card,u] at l
      omega
    have bs : sq ≤ 8*m-210 := by
      have aux : sq ≤ ∑ y ∈ T, (8 * D K T y - 15) := by
        apply sum_le_sum
        intro y hy
        have := line y hy
        have v : B K S x y = 3 ∨ B K S x y = 4 ∨ B K S x y = 5 := by omega
        change _ ≤ 8 * B K S x y - 15
        rcases v with t|t|t <;> rw [t] <;> decide
      rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card,u] at aux
      unfold m M
      omega
    have gg : D G S x = 8 := by unfold D at *; omega
    have hh : D H S x = 8 := by unfold D at *; omega
    simp only [u,bonus,gg,hh,ite_true] at e
    left
    refine ⟨u,?_,?_,?_,?_⟩
    · unfold D at *; omega
    · unfold D at *; omega
    · omega
    · change _ ≤ 11*m-618
      omega
  · have ms := totalM q (totN k hx) (by unfold D at u; omega)
    change 3*m = (#T : ℤ) * ((#T : ℤ)-1) at ms
    have bs : sq = 9*m-20*D K S x := by
      have aux (y) (hy : y ∈ T) : B K S x y * B K S x y = 9*D K T y-20 := by
        have := line y hy
        have v : B K S x y = 4 ∨ B K S x y = 5 := by omega
        change _ = 9 * B K S x y - 20
        rcases v with t|t <;> rw [t] <;> decide
      unfold sq
      rw [sum_congr rfl aux,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card,mul_comm _ (20:ℤ)]
      rfl
    rw [card] at ms
    right
    have em : m = M K (N K S x) := rfl
    rcases u with u|u <;> rw [u] at e ms bs
    · have one : D G S x = 8 ∨ D H S x = 8 := by unfold D at *; omega
      unfold bonus at e
      split at e <;> split at e <;> omega
    · unfold bonus at e
      split at e <;> split at e <;> omega

lemma coarse31 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    9 ≤ #(S.filter fun x => D K S x = 14) := by
  let a (x : W) : ℤ := if D K S x = 14 then 1 else 0
  have bound : ∀ x ∈ S, score G H K S x ≤ 208 * a x - 56 := by
    intro x hx
    rcases cases31 p k sz hx with ⟨d,_,_,h,_⟩|⟨d,h,_⟩|⟨d,h,_⟩ <;>
      simp [a,d] <;> omega
  have h := le_trans (nonnegScore p k) (sum_le_sum bound)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at h
  have ca : ∑ x ∈ S, a x = (#(S.filter fun x => D K S x = 14) : ℤ) := by
    simp only [a,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  omega

/-- Six orientations of each green triangle. Excess degree raises the required count. -/
lemma triangles31 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    1746 ≤ ∑ x ∈ S, M K (N K S x) ∧
    19158 + 208 * (M K S - 434) ≤ 11 * ∑ x ∈ S, M K (N K S x) := by
  have bound : ∀ x ∈ S, score G H K S x ≤
      11 * M K (N K S x) - 618 - 208 * (D K S x - 14) := by
    intro x hx
    rcases cases31 p k sz hx with ⟨d,_,_,_,h⟩|⟨d,h,m⟩|⟨d,h,m⟩ <;> omega
  have h := le_trans (nonnegScore p k) (sum_le_sum bound)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sz] at h
  have lo : ∑ _x ∈ S, (14 : ℤ) ≤ M K S := by
    apply sum_le_sum
    intro x hx
    rcases cases31 p k sz hx with ⟨d,_⟩|⟨d,_⟩|⟨d,_⟩ <;> omega
  rw [sum_const,nsmul_eq_mul,sz] at lo
  have e : (2 : ℤ) ∣ ∑ x ∈ S, M K (N K S x) :=
    Finset.dvd_sum fun _ _ => pairDiv
  have t := tripleDiv (K := K) (S := S)
  change 434 ≤ ∑ x ∈ S, D K S x at lo
  change _ ∧ 19158 + 208 * ((∑ x ∈ S, D K S x) - 434) ≤ _
  omega

lemma dense31 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    ∃ x ∈ S, D K S x = 14 ∧ D G S x = 8 ∧ D H S x = 8 ∧
      58 ≤ M K (N K S x) ∧ 4 ≤ #((N K S x).filter fun y => B K S x y = 5) := by
  have nonempty := card_pos.mp (show 0 < #S by omega)
  have pos : ∃ x ∈ S, 0 ≤ score G H K S x := by
    by_contra! bad
    have neg := sum_neg bad nonempty
    exact (not_lt_of_ge (nonnegScore p k)) neg
  obtain ⟨x,hx,s⟩ := pos
  rcases cases31 p k sz hx with ⟨d,g,h,_,w⟩|⟨_,e,_⟩|⟨_,e,_⟩
  · have m : 58 ≤ M K (N K S x) := by
      have := pairDiv (K := K) (S := N K S x)
      omega
    refine ⟨x,hx,d,g,h,m,?_⟩
    let T := N K S x
    let f (y : W) : ℤ := if B K S x y = 5 then 1 else 0
    have line (y) (hy : y ∈ T) :
        3 * (B K S x y * B K S x y) - 13 * D K T y ≤ 14 * f y - 4 := by
      have t : D K S x - 11 ≤ B K S x y ∧ B K S x y ≤ 5 :=
        size3 (p.sub (filter_subset (K.Adj x) S)) (totN k hx) hy
      have v : B K S x y = 3 ∨ B K S x y = 4 ∨ B K S x y = 5 := by omega
      change _ - 13 * B K S x y ≤ _
      rcases v with u|u|u <;> simp [f,u]
    have c : (#T : ℤ) = 14 := d
    have l := sum_le_sum line
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,c] at l
    have val : ∑ y ∈ T, f y = (#(T.filter fun y => B K S x y = 5) : ℤ) := by
      simp only [f,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    rw [val] at l
    simp only [score,sz,d,bonus,g,h,ite_true,M] at s
    unfold T at l
    omega
  · omega
  · omega

open ThreeColorRamsey

/-- Read each undirected edge in increasing order, as in HasMonoClique. -/
public def nbr31 (C : Fin 31 → Fin 31 → Fin 3) (i : Fin 3) (x : Fin 31) :=
  univ.filter fun y => x ≠ y ∧ C (min x y) (max x y) = i

/-- Each green triangle is counted at three vertices, in both directions. -/
public def ordered31 (C : Fin 31 → Fin 31 → Fin 3) : ℕ :=
  ∑ x, ∑ y ∈ nbr31 C 2 x, #((nbr31 C 2 x) ∩ (nbr31 C 2 y))

/-- Constraints on the entire coloring and on one dense neighborhood. -/
public def profile31 (C : Fin 31 → Fin 31 → Fin 3) : Prop :=
  1746 ≤ ordered31 C ∧
  19158 + 208 * ((∑ x, (#(nbr31 C 2 x) : ℤ)) - 434) ≤ 11 * (ordered31 C : ℤ) ∧
  9 ≤ #(univ.filter fun x => #(nbr31 C 2 x) = 14) ∧
  ∃ x, #(nbr31 C 2 x) = 14 ∧ #(nbr31 C 0 x) = 8 ∧ #(nbr31 C 1 x) = 8 ∧
    58 ≤ ∑ y ∈ nbr31 C 2 x, #((nbr31 C 2 x) ∩ (nbr31 C 2 y)) ∧
    4 ≤ #((nbr31 C 2 x).filter fun y => #((nbr31 C 2 x) ∩ (nbr31 C 2 y)) = 5)

public theorem necessary31 (C : Fin 31 → Fin 31 → Fin 3)
    (r : ¬ HasMonoClique 31 C 0 3) (b : ¬ HasMonoClique 31 C 1 3)
    (g : ¬ HasMonoClique 31 C 2 4) : profile31 C := by
  let inst (i : Fin 3) : DecidableRel (colorGraph C i).Adj :=
    fun x y => inferInstanceAs (Decidable (x ≠ y ∧ C (min x y) (max x y) = i))
  have avoid (i : Fin 3) (m : ℕ) (hm : ¬ HasMonoClique 31 C i m) :
      Avoid (colorGraph C i) univ m := by
    intro T _ cl
    apply hm
    refine ⟨T, cl.2, ?_⟩
    intro x hx y hy lt
    have e : C (min x y) (max x y) = i := (cl.1 hx hy lt.ne).2
    rwa [min_eq_left lt.le, max_eq_right lt.le] at e
  have p : Paint (colorGraph C 0) (colorGraph C 1) (colorGraph C 2) univ := by
    refine ⟨?_,?_,?_,?_,NoTri.ofAvoid (avoid _ _ r),NoTri.ofAvoid (avoid _ _ b)⟩
    · intro x y _ _ ne
      have e : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      exact (e (C (min x y) (max x y))).imp (And.intro ne)
        (Or.imp (And.intro ne) (And.intro ne))
    all_goals
      intro x y h j
      have z := h.2.symm.trans j.2
      revert z
      decide
  have sz : #(univ : Finset (Fin 31)) = 31 := by simp
  have a := coarse31 p (avoid _ _ g) sz
  obtain ⟨x,_,d,e,f,m,t⟩ := dense31 p (avoid _ _ g) sz
  have line (x y) : B (colorGraph C 2) univ x y =
      (#((nbr31 C 2 x) ∩ (nbr31 C 2 y)) : ℤ) := by
    unfold B D
    congr 2
    ext z
    simp only [N,nbr31,mem_filter,mem_inter,mem_univ,true_and]; rfl
  have deg (i : Fin 3) (y) : D (colorGraph C i) univ y = (#(nbr31 C i y) : ℤ) := rfl
  have c14 (n : ℕ) : (n : ℤ) = 14 ↔ n = 14 := by omega
  have c8 (n : ℕ) : (n : ℤ) = 8 ↔ n = 8 := by omega
  have c5 (n : ℕ) : (n : ℤ) = 5 ↔ n = 5 := by omega
  simp only [deg,c14,c8] at a d e f
  have mass : (∑ x, M (colorGraph C 2) (N (colorGraph C 2) univ x)) = (ordered31 C : ℤ) := by
    unfold ordered31
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro z _
    rw [Nat.cast_sum]
    exact sum_congr rfl fun y _ => line z y
  obtain ⟨lo,hi⟩ := triangles31 p (avoid _ _ g) sz
  rw [mass] at lo hi
  refine ⟨by omega,hi,a,x,d,e,f,?_,?_⟩
  · change 58 ≤ ∑ y ∈ nbr31 C 2 x, B (colorGraph C 2) univ x y at m
    simp only [line,← Nat.cast_sum] at m
    exact_mod_cast m
  · simp only [line,c5] at t
    exact t

/-- It suffices to rule out colorings with the restricted profile. -/
public theorem reduction31 : UpperBound 3 3 4 31 ↔
    ∀ C, profile31 C → HasMonoClique 31 C 0 3 ∨ HasMonoClique 31 C 1 3 ∨
      HasMonoClique 31 C 2 4 := by
  refine ⟨fun h C _ => h C,fun h C => ?_⟩
  by_contra! bad
  exact bad.2.2 (((h C (necessary31 C bad.1 bad.2.1 bad.2.2)).resolve_left bad.1).resolve_left bad.2.1)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
