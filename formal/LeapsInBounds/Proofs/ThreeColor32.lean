module
public import LeapsInBounds.Statements.ThreeColorRamsey
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.RamseyRecurrence
import Mathlib.Tactic.Ring
/-!
## Excluding a 32-vertex (3,3,4) coloring

Count an ordered third-color triangle together with a vertex outside its
three neighborhoods. Inclusion-exclusion gives an upper bound. For the
lower bound, fix one triangle vertex and the outside vertex. The possible
remaining vertices split by the first two colors at the outside vertex.
Within either part the degree bound in a triangle-free two-coloring forces
edges of the third color. These counts restrict its degree sum to 480..482,
contradicting divisibility by two for edges and by three for triangles.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} {G H K : SimpleGraph W} {T S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
lemma dpos (G : SimpleGraph W) [DecidableRel G.Adj] (T : Finset W) (x : W) :
    0 ≤ D G T x := Int.natCast_nonneg _
lemma subM (G : SimpleGraph W) [DecidableRel G.Adj] (u : T ⊆ S) : M G T ≤ M G S := by
  apply le_trans (b := ∑ x ∈ T, D G S x)
  · apply sum_le_sum
    intro x _
    exact Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ u))
  · exact sum_le_sum_of_subset_of_nonneg u (fun x _ _ => dpos G S x)
variable [DecidableEq W]

lemma duoLower (p : Duo G K S) : 2 * (#S : ℤ) - 4 ≤ M K S := by
  have cap := p.size
  by_cases s : #S = 3
  · have edge : ∃ x ∈ S, ∃ y ∈ S, K.Adj x y := by
      by_contra! bad
      obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp s
      have ma : a ∈ ({a,b,c} : Finset W) := by simp
      have mb : b ∈ ({a,b,c} : Finset W) := by simp
      have mc : c ∈ ({a,b,c} : Finset W) := by simp
      exact p.g ma mb mc ((p.cov ma mb ab).resolve_right (bad a ma b mb))
        ((p.cov ma mc ac).resolve_right (bad a ma c mc)) ((p.cov mb mc bc).resolve_right (bad b mb c mc))
    obtain ⟨x,hx,y,hy,e⟩ := edge
    have b := subM K (show ({x,y} : Finset W) ⊆ S from insert_subset hx (singleton_subset_iff.mpr hy))
    rw [s]
    apply le_trans _ b
    simp only [M,ds]
    simp [-sum_boole,e.ne,E,e,e.symm]
  · have eq : (#S : ℤ) * ((#S : ℤ)-3) ≤ M K S := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      have t := dw p hx
      have a := p.cap hx
      unfold D at *
      omega
    by_cases l : #S ≤ 2
    · exact le_trans (by omega : 2 * (#S : ℤ) - 4 ≤ 0) (sum_nonneg fun x _ => dpos K S x)
    have : #S = 4 ∨ #S = 5 := by omega
    rcases this with e|e <;> rw [e] at eq ⊢ <;> omega

lemma lower (p : Paint G H K S) (k : NoTri K T) (sub : T ⊆ S)
    {v} (hv : v ∈ S) (out : v ∉ T) (miss : ∀ x ∈ T, ¬K.Adj v x) :
    2 * (#T : ℤ) - 8 ≤ M K T := by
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
  have a1 := duoLower da
  have b1 := duoLower db
  have e := card_union_of_disjoint dis
  rw [all] at e
  omega

omit [DecidableEq W] in
lemma totN (k : Avoid K S 4) {x} (hx : x ∈ S)
    [DecidableEq W] : NoTri K (S.filter (K.Adj x)) := by
  intro a b c ha hb hc ab ac bc
  have f := k.nbr hx (filter_subset (K.Adj x) S) (fun _ hw => (mem_filter.mp hw).2)
  exact f _ (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

def N (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) := S.filter (K.Adj x)
def B (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x y : W) :=
  D K (N K S x) y
def Z (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (f : W → W → W → ℤ) :=
  ∑ x ∈ S, ∑ y ∈ N K S x, ∑ z ∈ N K (N K S x) y, f x y z

omit [DecidableEq W] in
lemma zexp (f : W → W → W → ℤ) :
    Z K S f = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, E K x y * E K x z * E K y z * f x y z := by
  unfold Z N
  apply sum_congr rfl
  intro x _
  rw [sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases a : K.Adj x y
  · rw [ite_eq_left a,sum_filter,sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases b : K.Adj x z <;> by_cases c : K.Adj y z <;> simp [E,a,b,c]
  · simp [E,a]

omit [DecidableEq W] in
lemma zrot (f : W → W → W → ℤ) :
    Z K S f = Z K S (fun x y z => f y z x) := by
  rw [zexp,zexp]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [Es K z x,Es K z y]; ring

omit [DecidableEq W] in
lemma Bsym (x y : W) : B K S x y = B K S y x := by
  simp only [B,D,N,filter_filter,and_comm]
omit [DecidableEq W] in
lemma zadd (f g : W → W → W → ℤ) :
    Z K S (fun x y z => f x y z + g x y z) = Z K S f + Z K S g := by
  simp only [Z,sum_add_distrib]
omit [DecidableEq W] in
lemma zsub (f g : W → W → W → ℤ) :
    Z K S (fun x y z => f x y z - g x y z) = Z K S f - Z K S g := by
  simp only [Z,sum_sub_distrib]
omit [DecidableEq W] in
lemma zcongr {f g : W → W → W → ℤ} (h : ∀ x ∈ S, ∀ y ∈ N K S x,
    ∀ z ∈ N K (N K S x) y, f x y z = g x y z) : Z K S f = Z K S g :=
  sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl (h x hx y hy)
omit [DecidableEq W] in
lemma zreduce (f : W → W → W → ℤ) :
    Z K S (fun x y z => f x y z + f y z x + f z x y) = 3 * Z K S f := by
  rw [zadd,zadd]
  have a := zrot (K := K) (S := S) f
  have b := zrot (K := K) (S := S) (fun x y z => f y z x)
  omega
omit [DecidableEq W] in
lemma zfirst (f : W → ℤ) :
    Z K S (fun x _ _ => f x) = ∑ x ∈ S, M K (N K S x) * f x := by
  unfold Z M
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by rw [sum_const,nsmul_eq_mul];rfl
omit [DecidableEq W] in
lemma zpair : Z K S (fun x y _ => B K S x y) =
    ∑ x ∈ S, ∑ y ∈ N K S x, B K S x y * B K S x y := by
  simp only [Z,sum_const,nsmul_eq_mul]
  rfl

omit [DecidableEq W] in
lemma sumB (x : W) : ∑ y ∈ S, B K S x y = ∑ z ∈ N K S x, D K S z := by
  simp only [B,ds]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => Es K _ _
omit [DecidableEq W] in
lemma sumNB : (∑ x ∈ S, ∑ y ∈ N K S x, D K S y) = ∑ x ∈ S, D K S x * D K S x := by
  unfold N
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => lhs; rw [ds]
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by rw [Es K x y]; by_cases e : K.Adj y x <;> simp [E,e]

def miss (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x y z : W) : ℤ :=
  ∑ w ∈ S, (1-E K x w)*(1-E K y w)*(1-E K z w)

omit [DecidableEq W] in
lemma bexp (x y : W) : B K S x y = ∑ w ∈ S, E K x w * E K y w := by
  rw [B,ds,N,sum_filter]
  exact sum_congr rfl fun w _ => by by_cases e : K.Adj x w <;> simp [E,e]

omit [DecidableEq W] in
lemma miss_le (x y z : W) : miss K S x y z ≤
    (#S : ℤ) - (D K S x + D K S y + D K S z) + (B K S x y + B K S y z + B K S z x) := by
  simp only [miss,ds,bexp]
  have e : (#S : ℤ) = ∑ _w ∈ S, (1 : ℤ) := by simp
  rw [e]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  by_cases a : K.Adj x w <;> by_cases b : K.Adj y w <;> by_cases c : K.Adj z w <;> simp [E,a,b,c]

omit [DecidableEq W] in
lemma upperMiss : Z K S (miss K S) ≤
    Z K S (fun _ _ _ => (#S : ℤ)) - 3 * Z K S (fun x _ _ => D K S x) +
    3 * Z K S (fun x y _ => B K S x y) := by
  rw [← zreduce,← zreduce,← zsub,← zadd]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => miss_le x y z

def exc (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x w : W) :=
  (N K S x).filter fun y => ¬ K.Adj w y

omit [DecidableEq W] in
lemma byOut : Z K S (miss K S) =
    ∑ x ∈ S, ∑ w ∈ S, if K.Adj x w then 0 else M K (exc K S x w) := by
  unfold Z miss
  apply sum_congr rfl
  intro x _
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases a : K.Adj x w
  · simp [E,a]
  simp only [ite_eq_right a,M,exc,ds,sum_filter,N]
  apply sum_congr rfl
  intro y _
  by_cases b : K.Adj w y
  · simp [E,a,K.adj_comm y w,b]
  by_cases c : K.Adj x y
  · simp only [ite_eq_left c,ite_eq_left b]
    apply sum_congr rfl
    intro z _
    by_cases d : K.Adj x z <;> by_cases e : K.Adj y z <;> by_cases f : K.Adj w z <;>
      simp [E,a,b,d,e,f,K.adj_comm z w,K.adj_comm y w]
  · simp [c]

lemma oneOut (p : Paint G H K S) (k : Avoid K S 4) {x w} (hx : x ∈ S) (hw : w ∈ S) :
    2 * D K S x - 8 - 2 * B K S x w -
      (if K.Adj x w then 2 * D K S x - 8 - 2 * B K S x w else 0) +
      (if x = w then 8 else 0) ≤
      (if K.Adj x w then 0 else M K (exc K S x w)) := by
  by_cases eq : x = w
  · subst w
    have l : B K S x x = D K S x := by simp [B,D,N,filter_filter]
    simp only [l,SimpleGraph.irrefl,ite_false,ite_true]
    have e : 0 ≤ M K (exc K S x x) := sum_nonneg fun z _ => dpos K _ z
    omega
  by_cases a : K.Adj x w
  · simp [a,eq]
  simp only [ite_eq_right a,ite_eq_right eq,sub_zero,add_zero]
  have u : exc K S x w ⊆ N K S x := filter_subset _ _
  have no : NoTri K (exc K S x w) := fun _ _ _ i j l => totN k hx (u i) (u j) (u l)
  have lo := lower p no (u.trans (filter_subset _ _)) hw
    (fun m => a (mem_filter.mp (u m)).2) (fun _ m => (mem_filter.mp m).2)
  have t := card_filter_add_card_filter_not (s := N K S x) (K.Adj w)
  change #((N K S x).filter (K.Adj w)) + #(exc K S x w) = #(N K S x) at t
  change 2 * (#(N K S x) : ℤ) - 8 - 2 * (#((N K S x).filter (K.Adj w)) : ℤ) ≤ _
  omega

lemma lowerMiss (p : Paint G H K S) (k : Avoid K S 4) :
    (∑ x ∈ S, ((#S : ℤ) * (2 * D K S x - 8) - 2 * (D K S x * D K S x) -
      (D K S x * (2 * D K S x - 8) - 2 * M K (N K S x)) + 8)) ≤ Z K S (miss K S) := by
  rw [byOut]
  have l := sum_le_sum (s := S) fun x hx => sum_le_sum (s := S) fun w hw => oneOut p k hx hw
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
  rw [sum_congr rfl eq] at l
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, sumNB] at l ⊢
  exact l

variable [Fintype W]
omit [DecidableEq W] in
lemma tripleDiv : (3 : ℤ) ∣ ∑ x ∈ S, M K (N K S x) := by
  let i := Fintype.equivFin W
  let f := fun x y z : W => if i x < i y ∧ i x < i z then (1 : ℤ) else 0
  have e : Z K S (fun _ _ _ => 1) = Z K S (fun x y z => f x y z + f y z x + f z x y) := by
    apply zcongr
    intro x _ y hy z hz
    have a := i.injective.ne (mem_filter.mp hy).2.ne
    have b := i.injective.ne (mem_filter.mp (mem_filter.mp hz).1).2.ne
    have c := i.injective.ne (mem_filter.mp hz).2.ne
    unfold f
    split_ifs <;> omega
  rw [zfirst,zreduce] at e
  simp only [mul_one] at e
  exact ⟨_,e⟩

omit [DecidableEq W] in
lemma pairDiv : (2 : ℤ) ∣ M K S := by
  let i := Fintype.equivFin W
  let f := fun x y : W => if i x < i y then E K x y else 0
  have e (x y : W) : E K x y = f x y + f y x := by
    unfold f
    rw [Es K y x]
    rcases lt_trichotomy (i x) (i y) with a|a|a
    · simp [a,a.not_gt]
    · have := i.injective a
      subst y
      simp [E]
    · simp [a,a.not_gt]
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  unfold M
  simp only [ds,e,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [two_mul]

omit [DecidableRel G.Adj] [Fintype W] in
lemma NoTri.ofAvoid (h : Avoid G S 3) : NoTri G S := by
  intro a b c ha hb hc ab ac bc
  exact h _ (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
omit [DecidableRel G.Adj] [Fintype W] in
lemma NoTri.avoid (h : NoTri G S) : Avoid G S 3 := by
  intro T u c
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp c
  exact h (u (by simp)) (u (by simp)) (u (by simp)) ab ac bc

lemma close32 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 32) : False := by
  have deg (x) (hx : x ∈ S) : D K S x = 15 ∨ D K S x = 16 := by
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
    unfold D
    omega
  have mass (x) (hx : x ∈ S) : M K (N K S x) = 10 * D K S x - 80 := by
    have d := deg x hx
    have q := p.sub (filter_subset (K.Adj x) S)
    have m := totalM q (totN k hx) (by unfold D at d;omega)
    change M K (S.filter (K.Adj x)) = _
    unfold D at *
    rcases d with d|d <;> rw [d] at m <;> omega
  have sq (x) (hx : x ∈ S) :
      (∑ y ∈ N K S x, B K S x y * B K S x y) = 9 * M K (N K S x) - 20 * D K S x := by
    have d := deg x hx
    have q := p.sub (filter_subset (K.Adj x) S)
    have line (y) (hy : y ∈ N K S x) : B K S x y * B K S x y = 9 * D K (N K S x) y - 20 := by
      have h := size3 q (totN k hx) hy
      change (#(N K S x) : ℤ) - 11 ≤ B K S x y ∧ B K S x y ≤ 5 at h
      change (#(N K S x) : ℤ) = 15 ∨ (#(N K S x) : ℤ) = 16 at d
      have t : B K S x y = 4 ∨ B K S x y = 5 := by omega
      change _ = 9 * B K S x y - 20
      rcases t with u|u <;> rw [u] <;> decide
    rw [sum_congr rfl line,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (20 : ℤ)]
    rfl
  have lo := lowerMiss p k
  have hi := upperMiss (K := K) (S := S)
  rw [zfirst,zfirst,zpair,sum_congr rfl sq, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at hi
  have line1 (x) (hx : x ∈ S) :
      (#S : ℤ) * (2 * D K S x - 8) - 2 * (D K S x * D K S x) -
      (D K S x * (2 * D K S x - 8) - 2 * M K (N K S x)) + 8 = 552 - 32 * D K S x := by
    rw [mass x hx,sz]
    rcases deg x hx with h|h <;> rw [h] <;> decide
  have line2 (x) (hx : x ∈ S) :
      M K (N K S x) * (#S : ℤ) - 3 * (M K (N K S x) * D K S x) +
      3 * (9 * M K (N K S x) - 20 * D K S x) = 2480 - 160 * D K S x := by
    rw [mass x hx,sz]
    rcases deg x hx with h|h <;> rw [h] <;> decide
  rw [sum_congr rfl line1,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,← mul_sum] at lo
  rw [sum_congr rfl line2,sum_sub_distrib,sum_const,nsmul_eq_mul,sz,← mul_sum] at hi
  have b : (∑ _x ∈ S, (15 : ℤ)) ≤ M K S := sum_le_sum fun x hx => by
    have := deg x hx
    omega
  rw [sum_const,nsmul_eq_mul,sz] at b
  have even := pairDiv (K := K) (S := S)
  have div := tripleDiv (K := K) (S := S)
  rw [sum_congr rfl mass,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz] at div
  unfold M at b even
  omega

/-- For arbitrary covers, break ties in favor of the first available color. -/
theorem sharp32 : P 3 3 4 32 := by
  intro V _ _ R B L U cov r b l
  classical
  by_contra! h
  obtain ⟨A,u,sz⟩ := le_card_iff_exists_subset_card.mp h
  let H := B ⊓ Rᶜ
  let K := L ⊓ (R ⊔ B)ᶜ
  have noB : Avoid H A 3 := by
    intro T t c
    exact b T (t.trans u) (c.mono inf_le_left)
  have noK : Avoid K A 4 := by
    intro T t c
    exact l T (t.trans u) (c.mono inf_le_left)
  apply close32 (G := R) (H := H) _ noK sz
  refine ⟨?_,?_,?_,?_,NoTri.ofAvoid (r.sub u),NoTri.ofAvoid noB⟩
  · intro x y hx hy ne
    by_cases e : R.Adj x y
    · exact .inl e
    by_cases f : B.Adj x y
    · exact .inr (.inl ⟨f,ne,e⟩)
    have g := ((cov x (u hx) y (u hy) ne).resolve_left e).resolve_left f
    exact .inr (.inr ⟨g,ne,fun z => z.elim e f⟩)
  · exact fun _ _ e f => f.2.2 e
  · exact fun _ _ e f => f.2.2 (.inl e)
  · exact fun _ _ e f => f.2.2 (.inr e.1)

public theorem upper32 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 4 32 := toUpper sharp32

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
