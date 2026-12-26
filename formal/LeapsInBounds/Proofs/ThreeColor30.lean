module
public import LeapsInBounds.Statements.ThreeColorRamsey
import all LeapsInBounds.Proofs.ThreeColor31Cut
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.ThreeColor31
import Mathlib.Tactic.Ring
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} [Fintype W] [DecidableEq W] {G H K : SimpleGraph W} {S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

lemma degreeBounds30 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 30)
    {x} (hx : x ∈ S) : 5 ≤ D G S x ∧ D G S x ≤ 8 := by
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
  unfold D at *
  omega

def credit30 (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) : ℤ :=
  let d := D K S x
  let m := M K (N K S x)
  let q := ∑ y ∈ N K S x, B K S x y * B K S x y
  m * 30 - 3 * (m*d) + 3*q - (6*(30*d-2*(d*d)+m)-30*(29-d))

lemma credit30Sum (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 30) :
    0 ≤ ∑ x ∈ S, credit30 K S x := by
  have line (w) (hw : w ∈ S) :
      6*(M K S - 2 * (∑ z ∈ N K S w, D K S z) + M K (N K S w)) - 30*(29-D K S w) ≤
      side G H K S w + side H G K S w := by
    obtain ⟨a,b⟩ := degreeBounds30 p k sz hw
    obtain ⟨c,d⟩ := degreeBounds30 p.flip k sz hw
    have t : D G S w + D H S w + D K S w = 29 := by
      have := p.total hw
      unfold D
      omega
    rw [← cut p hw]
    have l := sideBound p k hw a b
    have r := sideBound p.flip k hw c d
    omega
  have lo := (sum_le_sum line).trans (totalSides p)
  have hi := upperMiss (K := K) (S := S)
  rw [zfirst,zfirst,zpair,sz] at hi
  have u := lo.trans hi
  unfold credit30
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,
    sz,sumNB] at u ⊢
  unfold M at *
  omega

lemma creditCap30 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 30)
    {x} (hx : x ∈ S) :
    credit30 K S x ≤ 1500 - 102 * D K S x ∧
    credit30 K S x ≤ (if D K S x ≤ 14 then 198 else 0) - 30 := by
  let T := N K S x
  have sub := p.sub (filter_subset (K.Adj x) S)
  have u := p_3_3_3 W G H K _ (fun _ i _ j => sub.cov i j)
    sub.g.avoid sub.h.avoid (totN k hx).avoid
  have a := degreeBounds30 p k sz hx
  have b := degreeBounds30 p.flip k sz hx
  have t := p.total hx
  have ds : D K S x = 13 ∨ D K S x = 14 ∨ D K S x = 15 ∨ D K S x = 16 := by
    unfold D at *
    omega
  have loc (y) (hy : y ∈ T) :
      3 * (B K S x y * B K S x y) + (24 - 3 * D K S x) * D K T y ≤
        15 * (13 - D K S x) := by
    have r : D K S x - 11 ≤ B K S x y ∧ B K S x y ≤ 5 :=
      size3 sub (totN k hx) hy
    change _ + _ * B K S x y ≤ _
    have v : B K S x y = 2 ∨ B K S x y = 3 ∨ B K S x y = 4 ∨ B K S x y = 5 := by omega
    rcases ds with e|e|e|e <;> rcases v with f|f|f|f <;> rw [e,f] <;> omega
  have l := sum_le_sum loc
  have card : (#T : ℤ) = D K S x := rfl
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card] at l
  unfold credit30 M
  dsimp only
  unfold T at l
  rcases ds with e|e|e|e <;> rw [e] at l ⊢ <;> simp only [show (13:ℤ) ≤ 14 by decide,
    show (14:ℤ) ≤ 14 by decide, show ¬(15:ℤ) ≤ 14 by decide, show ¬(16:ℤ) ≤ 14 by decide,
    ite_true, ite_false] <;> omega

lemma aggregate30 (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 30) :
    M K S ≤ 440 ∧ 5 ≤ #(S.filter fun x => D K S x ≤ 14) := by
  have z := credit30Sum p k sz
  have a := z.trans (sum_le_sum fun x hx => (creditCap30 p k sz hx).1)
  have b := z.trans (sum_le_sum fun x hx => (creditCap30 p k sz hx).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sz,← mul_sum] at a
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sz] at b
  have d := pairDiv (K := K) (S := S)
  unfold M at d ⊢
  omega

open ThreeColorRamsey
public def nbr30 (C : Fin 30 → Fin 30 → Fin 3) (i : Fin 3) (x : Fin 30) :=
  univ.filter fun y => x ≠ y ∧ C (min x y) (max x y) = i

/-- The selected green neighborhood has one of two sizes. Its internal
degree sequence must also satisfy the indicated second moment test. -/
public def restricted30 (C : Fin 30 → Fin 30 → Fin 3) : Prop :=
  (∑ x, (#(nbr30 C 2 x) : ℤ)) ≤ 440 ∧
  5 ≤ #(univ.filter fun x => (#(nbr30 C 2 x) : ℤ) ≤ 14) ∧
  ∃ x, let T := nbr30 C 2 x
       let b := fun y => (#(T ∩ nbr30 C 2 y) : ℤ)
       let m := ∑ y ∈ T, b y
       let q := ∑ y ∈ T, b y * b y
       (#T = 13 ∧ #(nbr30 C 0 x) = 8 ∧ #(nbr30 C 1 x) = 8 ∧ 5*m ≤ q + 56) ∨
       (#T = 14 ∧ ((#(nbr30 C 0 x) = 7 ∧ #(nbr30 C 1 x) = 8) ∨
         (#(nbr30 C 0 x) = 8 ∧ #(nbr30 C 1 x) = 7)) ∧ 6*m ≤ q + 94)

public theorem restrictedNecessary30 (C : Fin 30 → Fin 30 → Fin 3)
    (r : ¬ HasMonoClique 30 C 0 3) (b : ¬ HasMonoClique 30 C 1 3)
    (g : ¬ HasMonoClique 30 C 2 4) : restricted30 C := by
  let inst (i : Fin 3) : DecidableRel (colorGraph C i).Adj :=
    fun x y => inferInstanceAs (Decidable (x ≠ y ∧ C (min x y) (max x y) = i))
  have avoid (i : Fin 3) (m : ℕ) (hm : ¬ HasMonoClique 30 C i m) :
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
  have sz : #(univ : Finset (Fin 30)) = 30 := by simp
  obtain ⟨a,b'⟩ := aggregate30 p (avoid _ _ g) sz
  have pos : ∃ x ∈ univ, 0 ≤ credit30 (colorGraph C 2) univ x := by
    by_contra! bad
    exact (not_lt_of_ge (credit30Sum p (avoid _ _ g) sz)) (sum_neg bad (card_pos.mp (by omega)))
  obtain ⟨x,hx,s⟩ := pos
  refine ⟨a,b',x,?_⟩
  have t := p.total hx
  have u := degreeBounds30 p (avoid _ _ g) sz hx
  have v := degreeBounds30 p.flip (avoid _ _ g) sz hx
  have h := (creditCap30 p (avoid _ _ g) sz hx).1
  have line (y) : B (colorGraph C 2) univ x y =
      (#((nbr30 C 2 x) ∩ (nbr30 C 2 y)) : ℤ) := by
    unfold B D
    congr 2
    ext z
    simp only [N,nbr30,mem_filter,mem_inter,mem_univ,true_and]; rfl
  have d : D (colorGraph C 2) univ x = 13 ∨ D (colorGraph C 2) univ x = 14 := by
    unfold D at *
    omega
  unfold credit30 M at s
  dsimp only at s ⊢
  simp only [show ∀ y, D (colorGraph C 2) (N (colorGraph C 2) univ x) y =
    (#((nbr30 C 2 x) ∩ (nbr30 C 2 y)) : ℤ) from line, line] at s
  change #(nbr30 C 0 x) + #(nbr30 C 1 x) + #(nbr30 C 2 x) = _ at t
  have en (i) : D (colorGraph C i) univ x = (#(nbr30 C i x) : ℤ) := rfl
  have eq : N (colorGraph C 2) univ x = nbr30 C 2 x := rfl
  rw [eq] at s
  rw [en] at u v
  rcases d with d|d <;> rw [d] at s <;> rw [en] at d <;> omega
public theorem restrictedReduction30 : UpperBound 3 3 4 30 ↔
    ∀ C, restricted30 C → HasMonoClique 30 C 0 3 ∨ HasMonoClique 30 C 1 3 ∨
      HasMonoClique 30 C 2 4 := by
  refine ⟨fun h C _ => h C,fun h C => ?_⟩
  by_contra! bad
  exact bad.2.2 (((h C (restrictedNecessary30 C bad.1 bad.2.1 bad.2.2)).resolve_left bad.1).resolve_left bad.2.1)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
