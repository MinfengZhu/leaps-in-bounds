module
public import LeapsInBounds.Proofs.ThreeColor31
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.ThreeColor31
import Mathlib.Tactic.Ring
/-!
## Counting missed green triangles by the opposite vertex

For a vertex w, partition its non-green neighbors into red and blue sides.
An ordered green triangle within one side has weight one. For a triangle
meeting both sides, count only the orders starting on the singleton side,
with weight three. Cyclic rotation proves the count. The internal bound
uses the two-color identity for monochromatic triangles. The cross bound
uses the two-color triangle-free graph induced by the opposite neighbors.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} [DecidableEq W] {G H K : SimpleGraph W} {S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

lemma poly31 (n d : ℤ) (hn : 5 ≤ n) (hm : n ≤ 8) :
    6*d-18 ≤ (n-1)*(n-2)-3*d*(n-1-d) := by
  have b (i : ℤ) : 0 ≤ (d-i)*(d-(i+1)) := by
    by_cases t : d ≤ i
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have a := b 3
  have a₂ := b 2
  have c := b 4
  have h : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> ring_nf at a a₂ c ⊢ <;> omega

lemma internalLinear (α β : ℤ) (h : NoTri H S)
    (cov : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → H.Adj x y ∨ K.Adj x y)
    (dis : ∀ ⦃x y⦄, H.Adj x y → K.Adj x y → False)
    (lin : ∀ d : ℤ, α*d-β ≤ ((#S : ℤ)-1)*((#S : ℤ)-2)-3*d*((#S : ℤ)-1-d)) :
    α * M K S - β * (#S : ℤ) ≤ ∑ x ∈ S, M K (N K S x) := by
  have edge {x y} (i : x ∈ S) (j : y ∈ S) :
      E H x y + E K x y = if x = y then 0 else 1 := by
    by_cases eq : x = y
    · subst y; simp [E]
    rcases cov i j eq with e|e
    · simp [E,e,show ¬K.Adj x y from dis e,eq]
    · simp [E,e,show ¬H.Adj x y from fun t => dis t e,eq]
  have tot {x} (i : x ∈ S) : D H S x + D K S x = (#S : ℤ) - 1 := by
    rw [ds,ds,← sum_add_distrib,sum_congr rfl (fun _ j => edge i j)]
    have v (y : W) : (if x = y then (0:ℤ) else 1) = 1 - (if x = y then 1 else 0) := by
      split <;> decide
    simp_rw [v]
    rw [sum_sub_distrib]
    simp [i]
  have both (U : Finset W) (u : U ⊆ S) :
      M H U + M K U = (#U : ℤ) * ((#U : ℤ)-1) := by
    have d (x) (i : x ∈ U) : D H U x + D K U x = (#U : ℤ)-1 := by
      rw [ds,ds,← sum_add_distrib,sum_congr rfl (fun _ j => edge (u i) (u j))]
      have v (y : W) : (if x = y then (0:ℤ) else 1) = 1 - (if x = y then 1 else 0) := by
        split <;> decide
      simp_rw [v]
      rw [sum_sub_distrib]
      simp [i]
    unfold M
    rw [← sum_add_distrib,sum_congr rfl d,sum_const,nsmul_eq_mul]
  have ww : ∑ x ∈ S, D H S x * D K S x = tri H H K S + tri K K H S := by
    rw [tr2 (G := H) (H := H),tr2 (G := K) (H := K),tr1 (G := K) (H := H)]
    unfold tri
    simp only [ds,sum_mul]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
    by_cases a : H.Adj x y
    · by_cases b : K.Adj x z
      · have n : y ≠ z := fun e => dis (e ▸ a) b
        rw [← mul_add,edge hy hz,ite_eq_right n,mul_one]
      · simp [E,b]
    · simp [E,a]
  rw [triDeg,triDeg,← sum_add_distrib] at ww
  have line (x) (hx : x ∈ S) :
      α * D K S x - β ≤ M K (N K S x) +
        (M K (S.filter (H.Adj x)) + M H (S.filter (K.Adj x)) - D H S x * D K S x) := by
    have a := both (S.filter (H.Adj x)) (filter_subset _ _)
    have b := both (S.filter (K.Adj x)) (filter_subset _ _)
    have z : M H (S.filter (H.Adj x)) = 0 := by
      simp only [M,ds]
      exact sum_eq_zero fun y hy => sum_eq_zero fun t ht => ite_eq_right
        (h hx (mem_filter.mp hy).1 (mem_filter.mp ht).1 (mem_filter.mp hy).2 (mem_filter.mp ht).2)
    have f := tot hx
    have l := lin (D K S x)
    change _ = D H S x * (D H S x - 1) at a
    change _ = D K S x * (D K S x - 1) at b
    rw [show D H S x = (#S : ℤ)-1-D K S x by omega] at a ⊢
    unfold N
    ring_nf at a b l ⊢
    omega
  have l := sum_le_sum line
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_add_distrib,
      sum_sub_distrib,← ww] at l
  unfold M at *
  rw [mul_comm β]
  omega

lemma internal (h : NoTri H S)
    (cov : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → H.Adj x y ∨ K.Adj x y)
    (dis : ∀ ⦃x y⦄, H.Adj x y → K.Adj x y → False)
    (lo : 5 ≤ #S) (hi : #S ≤ 8) :
    6 * M K S - 18 * (#S : ℤ) ≤ ∑ x ∈ S, M K (N K S x) := by
  exact internalLinear 6 18 h cov dis (fun d => poly31 _ d (by omega) (by omega))

def side (G H K : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] (S : Finset W) (w : W) : ℤ :=
  ∑ x ∈ N G S w, (M K (N K (N G S w) x) + 3 * M K (N K (N H S w) x))

lemma sideVertex (p : Paint G H K S) (k : Avoid K S 4) {w} (hw : w ∈ S)
    {x} (hx : x ∈ N G S w) :
    D K S x = D K (N G S w) x + D K (N H S w) x + B K S w x ∧
    2 * D K (N H S w) x - 4 ≤ M K (N K (N H S w) x) := by
  let A := N G S w
  let B' := N H S w
  have a : A ⊆ S := filter_subset _ _
  have b : B' ⊆ S := filter_subset _ _
  have n := totN k (a hx)
  have d : Duo G K (N K B' x) := by
    have t : N K B' x ⊆ B' := filter_subset _ _
    have i : N K B' x ⊆ N K S x := filter_subset_filter _ b
    refine ⟨(p.sub (t.trans b)).g,fun _ _ _ r s u => n (i r) (i s) (i u),?_,p.gk⟩
    intro y z r s ne
    rcases p.cov (b (t r)) (b (t s)) ne with v|v|v
    · exact .inl v
    · exact (p.h hw (b (t r)) (b (t s)) (mem_filter.mp (t r)).2 (mem_filter.mp (t s)).2 v).elim
    · exact .inr v
  have low := duoLower d
  have eq : D K S x = D K A x + D K B' x + B K S w x := by
    simp only [A,B',B,N,ds,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    by_cases e : w = y
    · subst y
      have r : G.Adj w x := (mem_filter.mp hx).2
      simp [E,show ¬K.Adj x w from p.gk r.symm]
    rcases p.cov hw hy e with v|v|v
    · simp [v,show ¬H.Adj w y from p.gh v,show ¬K.Adj w y from p.gk v]
    · simp [v,show ¬G.Adj w y from fun t => p.gh t v,show ¬K.Adj w y from p.hk v]
    · simp [v,show ¬G.Adj w y from fun t => p.gk t v,show ¬H.Adj w y from fun t => p.hk t v]
  change 2 * D K B' x - 4 ≤ _ at low
  exact ⟨eq,low⟩

lemma sideBound (p : Paint G H K S) (k : Avoid K S 4) {w} (hw : w ∈ S)
    (lo : 5 ≤ D G S w) (hi : D G S w ≤ 8) :
    6 * (∑ x ∈ N G S w, (D K S x - B K S w x)) - 30 * D G S w ≤ side G H K S w := by
  let A := N G S w
  let B' := N H S w
  have a : A ⊆ S := filter_subset _ _
  have base := internal (p.sub a).h
    (fun _ _ i j ne => (p.cov (a i) (a j) ne).resolve_left
      (p.g hw (a i) (a j) (mem_filter.mp i).2 (mem_filter.mp j).2)) p.hk
    (by unfold D at lo; unfold A N; omega) (by unfold D at hi; unfold A N; omega)
  have line (x) (hx : x ∈ A) : 6 * (D K S x - B K S w x) - 30 ≤
      6 * D K A x - 18 + 3 * M K (N K B' x) := by
    obtain ⟨eq,low⟩ := sideVertex p k hw hx
    change D K S x = D K A x + D K B' x + B K S w x at eq
    change 2 * D K B' x - 4 ≤ M K (N K B' x) at low
    omega
  have m := sum_le_sum line
  simp only [sum_sub_distrib,sum_add_distrib] at m
  simp only [← mul_sum,sum_const,nsmul_eq_mul] at m
  change _ ≤ ∑ x ∈ A, (M K (N K A x) + 3 * M K (N K B' x))
  rw [sum_add_distrib,← mul_sum]
  change 6 * (∑ x ∈ A, (D K S x - B K S w x)) - 30 * (#A : ℤ) ≤ _
  unfold M at *
  omega

def weight (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (w x y z : W) : ℤ :=
  E G w x * (E G w y * E G w z + 3 * (E H w y * E H w z))

omit [DecidableEq W] in
lemma sideZ (w : W) : side G H K S w = Z K S (weight G H w) := by
  have lift (P : Prop) [Decidable P] (f : W → ℤ) :
      (if P then ∑ z ∈ S, f z else 0) = ∑ z ∈ S, if P then f z else 0 := by
    split <;> simp_all
  unfold side Z
  simp only [N,M,ds,sum_filter,mul_sum,← sum_add_distrib,lift]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [weight,E]
  split_ifs <;> decide

omit [DecidableEq W] in
lemma totalSides (p : Paint G H K S) :
    ∑ w ∈ S, (side G H K S w + side H G K S w) ≤ Z K S (miss K S) := by
  let f (w x y z : W) := (1-E K x w)*(1-E K y w)*(1-E K z w)
  have eq : Z K S (miss K S) = ∑ w ∈ S, Z K S (f w) := by
    unfold Z miss f
    conv_rhs =>
      rw [sum_comm]
      arg 2; ext x; rw [sum_comm]
      arg 2; ext y; rw [sum_comm]
  rw [eq]
  apply sum_le_sum
  intro w hw
  rw [sideZ,sideZ,← zadd]
  apply Int.le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 3)
  rw [← zreduce,← zreduce]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  have bound (x : W) : E G w x + E H w x ≤ 1-E K x w := by
    rw [Es K x w]
    by_cases a : G.Adj w x
    · simp [E,a,show ¬H.Adj w x from p.gh a,show ¬K.Adj w x from p.gk a]
    by_cases b : H.Adj w x
    · simp [E,a,b,show ¬K.Adj w x from p.hk b]
    simp only [E,ite_eq_right a,ite_eq_right b]
    split <;> decide
  have pos (x : W) : 0 ≤ E G w x + E H w x := by
    unfold E; split_ifs <;> decide
  have t := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (bound x) (bound y) (pos y) ((pos x).trans (bound x)))
      (bound z) (pos z) (mul_nonneg ((pos x).trans (bound x)) ((pos y).trans (bound y))))
    (by decide : (0:ℤ) ≤ 3)
  unfold weight f
  ring_nf at t ⊢
  exact t

lemma cut (p : Paint G H K S) {w} (hw : w ∈ S) :
    (∑ x ∈ N G S w, (D K S x - B K S w x)) +
    (∑ x ∈ N H S w, (D K S x - B K S w x)) =
    M K S - 2 * (∑ z ∈ N K S w, D K S z) + M K (N K S w) := by
  let f (x : W) := D K S x - B K S w x
  have eq : (∑ x ∈ N G S w, f x) + (∑ x ∈ N H S w, f x) + (∑ x ∈ N K S w, f x) =
      ∑ x ∈ S, f x := by
    simp only [N,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases e : w = x
    · subst x; simp [f,B,D,N,filter_filter]
    rcases p.cov hw hx e with v|v|v
    · simp [v,show ¬H.Adj w x from p.gh v,show ¬K.Adj w x from p.gk v]
    · simp [v,show ¬G.Adj w x from fun t => p.gh t v,show ¬K.Adj w x from p.hk v]
    · simp [v,show ¬G.Adj w x from fun t => p.gk t v,show ¬H.Adj w x from fun t => p.hk t v]
  unfold f at eq
  rw [sum_sub_distrib (s := N K S w),sum_sub_distrib (s := S),sumB] at eq
  unfold M B at *
  omega

variable [Fintype W]
lemma degreeBounds (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31)
    {x} (hx : x ∈ S) : 6 ≤ D G S x ∧ D G S x ≤ 8 := by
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
  unfold D at *
  omega

def credit (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) : ℤ :=
  let d := D K S x
  let m := M K (N K S x)
  let q := ∑ y ∈ N K S x, B K S x y * B K S x y
  m * 31 - 3 * (m*d) + 3*q - (6*(31*d-2*(d*d)+m)-30*(30-d))

lemma creditSum (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    0 ≤ ∑ x ∈ S, credit K S x := by
  have line (w) (hw : w ∈ S) :
      6*(M K S - 2 * (∑ z ∈ N K S w, D K S z) + M K (N K S w)) - 30*(30-D K S w) ≤
      side G H K S w + side H G K S w := by
    obtain ⟨a,b⟩ := degreeBounds p k sz hw
    obtain ⟨c,d⟩ := degreeBounds p.flip k sz hw
    have t : D G S w + D H S w + D K S w = 30 := by
      have := p.total hw
      unfold D
      omega
    rw [← cut p hw]
    have l := sideBound p k hw (by omega) b
    have r := sideBound p.flip k hw (by omega) d
    omega
  have lo := (sum_le_sum line).trans (totalSides p)
  have hi := upperMiss (K := K) (S := S)
  rw [zfirst,zfirst,zpair,sz] at hi
  have u := lo.trans hi
  unfold credit
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,
    sz,sumNB] at u ⊢
  unfold M at *
  omega

def full (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) : ℤ :=
  #((N K S x).filter fun y => B K S x y = 5)

lemma facts (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) {x} (hx : x ∈ S) :
    let d := D K S x
    let m := M K (N K S x)
    let t := full K S x
    let c := credit K S x
    c ≤ 7*m-402-138*(d-14) ∧ c ≤ 10*t-52-98*(d-14) ∧
    ((d = 14 ∧ D G S x = 8 ∧ D H S x = 8 ∧ c = 4*m+6*t-276 ∧ c ≤ 88) ∨ c ≤ -50) := by
  let T := N K S x
  let f (y : W) : ℤ := if B K S x y = 5 then 1 else 0
  have val : ∑ y ∈ T, f y = full K S x := by
    simp only [f,full,T,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  have cases := cases31 p k sz hx
  have range (y) (hy : y ∈ T) : D K S x - 11 ≤ B K S x y ∧ B K S x y ≤ 5 :=
    size3 (p.sub (filter_subset (K.Adj x) S)) (totN k hx) hy
  have poss (y) (hy : y ∈ T) : B K S x y = 3 ∨ B K S x y = 4 ∨ B K S x y = 5 := by
    have := range y hy
    rcases cases with ⟨d,_⟩|⟨d,_⟩|⟨d,_⟩ <;> omega
  have eq (y) (hy : y ∈ T) : B K S x y * B K S x y = 7 * D K T y - 12 + 2 * f y := by
    change _ = 7 * B K S x y - 12 + _
    rcases poss y hy with e|e|e <;> simp [e,f]
  have lo : ∑ y ∈ T, (3 + 2 * f y) ≤ M K T := by
    apply sum_le_sum
    intro y hy
    change _ ≤ B K S x y
    rcases poss y hy with e|e|e <;> simp [e,f]
  have hi : M K T ≤ ∑ y ∈ T, (4 + f y) := by
    apply sum_le_sum
    intro y hy
    change B K S x y ≤ _
    rcases poss y hy with e|e|e <;> simp [e,f]
  have card : (#T : ℤ) = D K S x := rfl
  rw [sum_add_distrib,← mul_sum,val,sum_const,nsmul_eq_mul,card] at lo
  rw [sum_add_distrib,val,sum_const,nsmul_eq_mul,card] at hi
  have id : credit K S x = M K T * 31 - 3 * (M K T * D K S x) +
      3*(7*M K T - D K S x * 12 + 2 * full K S x) -
      (6*(31*D K S x-2*(D K S x*D K S x)+M K T)-30*(30-D K S x)) := by
    unfold credit
    dsimp only
    rw [sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
        val,sum_const,nsmul_eq_mul,card]
    rfl
  dsimp only
  have exactLarge : 15 ≤ D K S x → M K T = D K S x * 4 + full K S x := by
    intro big
    have e (y) (hy : y ∈ T) : D K T y = 4 + f y := by
      have := range y hy
      change B K S x y = _
      rcases poss y hy with u|u|u
      · omega
      · simp [f,u]
      · simp [f,u]
    unfold M
    rw [sum_congr rfl e,sum_add_distrib,val,sum_const,nsmul_eq_mul,card]
  unfold T at id lo hi exactLarge
  rcases cases with ⟨d,g,h,_⟩|⟨d,_,m⟩|⟨d,_,m⟩ <;> rw [d] at id <;> omega

lemma aggregate (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    12 ≤ #(S.filter fun x => D K S x = 14) ∧
    1782 ≤ ∑ x ∈ S, M K (N K S x) ∧
    12462 + 138*(M K S-434) ≤ 7 * ∑ x ∈ S, M K (N K S x) ∧
    1612 + 98*(M K S-434) ≤ 10 * ∑ x ∈ S, full K S x := by
  have u := creditSum p k sz
  have a := u.trans (sum_le_sum fun x hx => (facts p k sz hx).1)
  have b := u.trans (sum_le_sum fun x hx => (facts p k sz hx).2.1)
  have l : ∑ _x ∈ S, (14 : ℤ) ≤ M K S := by
    apply sum_le_sum
    intro x hx
    rcases cases31 p k sz hx with ⟨d,_⟩|⟨d,_⟩|⟨d,_⟩ <;> omega
  let f (x : W) : ℤ := if D K S x = 14 then 1 else 0
  have c : 0 ≤ ∑ x ∈ S, (138*f x - 50) := by
    apply u.trans
    apply sum_le_sum
    intro x hx
    rcases (facts p k sz hx).2.2 with ⟨d,_,_,_,e⟩|e <;> unfold f <;> split <;> omega
  have val : ∑ x ∈ S, f x = (#(S.filter fun x => D K S x = 14) : ℤ) := by
    simp only [f,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sz,val] at a b c l
  have t := tripleDiv (K := K) (S := S)
  have even : (2 : ℤ) ∣ ∑ x ∈ S, M K (N K S x) := Finset.dvd_sum fun _ _ => pairDiv
  unfold M at *
  omega

lemma selected (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31) :
    ∃ x ∈ S, D K S x = 14 ∧ D G S x = 8 ∧ D H S x = 8 ∧
      58 ≤ M K (N K S x) ∧ 6 ≤ full K S x ∧
      276 ≤ 4*M K (N K S x)+6*full K S x := by
  have pos : ∃ x ∈ S, 0 ≤ credit K S x := by
    by_contra! bad
    exact (not_lt_of_ge (creditSum p k sz)) (sum_neg bad (card_pos.mp (by omega)))
  obtain ⟨x,hx,s⟩ := pos
  obtain ⟨a,b,c⟩ := facts p k sz hx
  rcases c with ⟨d,g,h,e,_⟩|e
  · exact ⟨x,hx,d,g,h,by omega,by omega,by omega⟩
  · omega

omit [Fintype W] in
lemma adjacentFull (p : Paint G H K S) {x} (h : 6 ≤ full K S x) :
    ∃ y ∈ (N K S x).filter (fun y => B K S x y = 5),
    ∃ z ∈ (N K S x).filter (fun y => B K S x y = 5), K.Adj y z := by
  let U := (N K S x).filter (fun y => B K S x y = 5)
  have q := p.sub (show U ⊆ S from (filter_subset _ _).trans (filter_subset _ _))
  by_contra! bad
  have duo : Duo G H U := ⟨q.g,q.h,fun _ _ i j ne =>
    (or_assoc.mpr (q.cov i j ne)).resolve_right (bad _ i _ j),q.gh⟩
  have u := duo.size
  change 6 ≤ (#U : ℤ) at h
  omega

open ThreeColorRamsey

/-- Neighbors joined to x by a green edge in exactly five green triangles. -/
public def saturated31 (C : Fin 31 → Fin 31 → Fin 3) (x : Fin 31) :=
  (nbr31 C 2 x).filter fun y => #((nbr31 C 2 x) ∩ (nbr31 C 2 y)) = 5

/-- Two saturated edges at the selected vertex belong to a common triangle. -/
public def restricted31 (C : Fin 31 → Fin 31 → Fin 3) : Prop :=
  profile31 C ∧
  12 ≤ #(univ.filter fun x => #(nbr31 C 2 x) = 14) ∧
  1782 ≤ ordered31 C ∧
  12462 + 138 * ((∑ x, (#(nbr31 C 2 x) : ℤ)) - 434) ≤ 7 * (ordered31 C : ℤ) ∧
  1612 + 98 * ((∑ x, (#(nbr31 C 2 x) : ℤ)) - 434) ≤ 10 * ∑ x, (#(saturated31 C x) : ℤ) ∧
  162 ≤ ∑ x, #(saturated31 C x) ∧
  ∃ x, #(nbr31 C 2 x) = 14 ∧ #(nbr31 C 0 x) = 8 ∧ #(nbr31 C 1 x) = 8 ∧
    58 ≤ ∑ y ∈ nbr31 C 2 x, #((nbr31 C 2 x) ∩ (nbr31 C 2 y)) ∧
    6 ≤ #(saturated31 C x) ∧
    276 ≤ 4 * (∑ y ∈ nbr31 C 2 x, #((nbr31 C 2 x) ∩ (nbr31 C 2 y))) +
      6 * #(saturated31 C x) ∧
    ∃ y ∈ saturated31 C x, ∃ z ∈ saturated31 C x, z ∈ nbr31 C 2 y

public theorem restrictedNecessary31 (C : Fin 31 → Fin 31 → Fin 3)
    (r : ¬ HasMonoClique 31 C 0 3) (b : ¬ HasMonoClique 31 C 1 3)
    (g : ¬ HasMonoClique 31 C 2 4) : restricted31 C := by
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
  obtain ⟨a,lo,hi,limit⟩ := aggregate p (avoid _ _ g) sz
  have massLow : (434 : ℤ) ≤ M (colorGraph C 2) univ := by
    have l : ∑ _x ∈ (univ : Finset (Fin 31)), (14 : ℤ) ≤ M (colorGraph C 2) univ := by
      apply sum_le_sum
      intro x hx
      rcases cases31 p (avoid _ _ g) sz hx with ⟨d,_⟩|⟨d,_⟩|⟨d,_⟩ <;> omega
    rw [sum_const,nsmul_eq_mul,sz] at l
    omega
  obtain ⟨x,_,d,e,f,m,t,joint⟩ := selected p (avoid _ _ g) sz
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
  have sat (z) : full (colorGraph C 2) univ z = (#(saturated31 C z) : ℤ) := by
    simp only [full,line,c5]
    rfl
  obtain ⟨y,hy,z,hz,yz⟩ := adjacentFull p t
  rw [mass] at lo hi
  simp only [sat] at limit t joint
  have count : 162 ≤ ∑ z, #(saturated31 C z) := by
    rw [← Nat.cast_sum] at limit
    omega
  refine ⟨necessary31 C r b g,a,by omega,hi,limit,count,x,d,e,f,?_,by omega,?_,?_⟩
  · change 58 ≤ ∑ y ∈ nbr31 C 2 x, B (colorGraph C 2) univ x y at m
    simp only [line,← Nat.cast_sum] at m
    exact_mod_cast m
  · change 276 ≤ 4 * (∑ y ∈ nbr31 C 2 x, B (colorGraph C 2) univ x y) + _ at joint
    simp only [line,← Nat.cast_sum] at joint
    exact_mod_cast joint
  · simp only [line,c5] at hy hz
    exact ⟨y,hy,z,hz,mem_filter.mpr ⟨mem_univ _,yz⟩⟩

/-- It suffices to rule out colorings with the restricted profile. -/
public theorem restrictedReduction31 : UpperBound 3 3 4 31 ↔
    ∀ C, restricted31 C → HasMonoClique 31 C 0 3 ∨ HasMonoClique 31 C 1 3 ∨
      HasMonoClique 31 C 2 4 := by
  refine ⟨fun h C _ => h C,fun h C => ?_⟩
  by_contra! bad
  exact bad.2.2 (((h C (restrictedNecessary31 C bad.1 bad.2.1 bad.2.2)).resolve_left bad.1).resolve_left bad.2.1)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
