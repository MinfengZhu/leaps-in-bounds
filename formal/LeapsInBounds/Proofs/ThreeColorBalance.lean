module
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBase
import all LeapsInBounds.Proofs.RamseyRecurrence
import Mathlib.Tactic.Ring
/-!
## Edge balance in triangle-free three-colorings on 15 or 16 vertices

For each vertex with d neighbors of one color, there are 4d - 10 ordered
edges of each other color among them. Counting two-color paths by the
closing edge and subtracting to cancel rainbow triangles gives equal
edge counts for all three colors.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} {G H K : SimpleGraph W} {T S : Finset W}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
def E (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) : ℤ := if G.Adj x y then 1 else 0
def D (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) : ℤ :=
  #(S.filter (G.Adj x))
def M (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) : ℤ := ∑ x ∈ S, D G S x
lemma Es (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) : E G x y = E G y x := by
  simp only [E,G.adj_comm x y]
lemma ds (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) :
    D G S x = ∑ y ∈ S, E G x y := by simp only [D,E,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
lemma dw (p : Duo G H S) [DecidableEq W] {x} (hx : x ∈ S) :
    D G S x + D H S x = (S.card : ℤ)-1 := by
  have := p.total hx
  have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  unfold D
  omega

omit [DecidableRel H.Adj] in
set_option maxHeartbeats 1000000 in
lemma four [DecidableEq W] (p : Duo G H S) (sz : #S = 4) (sq : ¬ Square G H S) :
    M G S ≤ 6 := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp sz
  have ma : a ∈ ({a,b,c,d} : Finset W) := by simp
  have mb : b ∈ ({a,b,c,d} : Finset W) := by simp
  have mc : c ∈ ({a,b,c,d} : Finset W) := by simp
  have md : d ∈ ({a,b,c,d} : Finset W) := by simp
  have t1 := p.g ma mb mc
  have t2 := p.g ma mb md
  have t3 := p.g ma mc md
  have t4 := p.g mb mc md
  have q1 (x : G.Adj a b) (y : G.Adj b c) (z : G.Adj c d) (w : G.Adj a d) : False :=
    sq ⟨a,ma,b,mb,c,mc,d,md,x,y,z,w,(p.cov ma mc ac).resolve_left (fun e => t1 x e y),
      (p.cov mb md bd).resolve_left (t2 x w)⟩
  have q2 (x : G.Adj a b) (y : G.Adj b d) (z : G.Adj c d) (w : G.Adj a c) : False :=
    sq ⟨a,ma,b,mb,d,md,c,mc,x,y,z.symm,w,(p.cov ma md ad).resolve_left (fun e => t2 x e y),
      (p.cov mb mc bc).resolve_left (t1 x w)⟩
  have q3 (x : G.Adj a c) (y : G.Adj b c) (z : G.Adj b d) (w : G.Adj a d) : False :=
    sq ⟨a,ma,c,mc,b,mb,d,md,x,y.symm,z,w,(p.cov ma mb ab).resolve_left (fun e => t1 e x y),
      (p.cov mc md cd).resolve_left (t3 x w)⟩
  simp only [M,ds]
  simp [-sum_boole,ab,ac,ad,bc,bd,cd,E,G.adj_comm b a,G.adj_comm c a,G.adj_comm d a,
    G.adj_comm c b,G.adj_comm d b,G.adj_comm d c]
  grind

lemma size3 [DecidableEq W] (p : Paint G H K S) (k : NoTri K S) {v} (hv : v ∈ S) :
    (S.card : ℤ) - 11 ≤ D K S v ∧ D K S v ≤ 5 := by
  have t := p.total hv
  have a := ((p.rot k).duo hv p.g).size
  have b := ((p.flip.rot k).duo hv p.h).size
  have c := (p.duo hv k).size
  unfold D
  omega

lemma inN [DecidableEq W] (p : Paint G H K S) (k : NoTri K S) (sz : 15 ≤ #S)
    {v} (hv : v ∈ S) : M G (S.filter (K.Adj v)) = 4 * D K S v - 10 := by
  have q := p.duo hv k
  have cap := size3 p k hv
  unfold D at cap ⊢
  let T := S.filter (K.Adj v)
  change Duo G H T at q
  have split : M G T + M H T = (#T : ℤ) * ((#T : ℤ) - 1) := by
    unfold M
    rw [← sum_add_distrib, sum_congr rfl (fun x hx => dw q hx),sum_const,nsmul_eq_mul]
  have u : #T = 4 ∨ #T = 5 := by unfold T; omega
  change M G T = 4 * (#T : ℤ) - 10
  rcases u with t|t
  · have s : #S = 15 := by unfold T at t; omega
    have a := four q t (noSquare p k s hv t)
    have b := four q.symm t (noSquare p.flip k s hv t)
    rw [t] at split ⊢
    omega
  · have eq : ∀ x ∈ T, D G T x = 2 := by
      intro x hx
      have a := q.cap hx
      have b := q.symm.cap hx
      have e := q.total hx
      unfold D
      omega
    unfold M
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,t]
    decide

def tri (G H K : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (S : Finset W) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, E G x y * E H x z * E K y z
lemma tr1 : tri G H K S = tri H G K S := by
  unfold tri
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [Es K y z,mul_comm (E G x z)]
lemma tr2 : tri G H K S = tri G K H S := by
  unfold tri
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    by rw [Es G y x];ring
lemma triDeg : tri G G H S = ∑ x ∈ S, M H (S.filter (G.Adj x)) := by
  unfold tri M
  apply sum_congr rfl
  intro x _
  simp only [ds,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y
  · simp only [ite_eq_left h]
    exact sum_congr rfl fun z _ => by by_cases l : G.Adj x z <;> simp [E,h,l]
  · simp [E,h]
lemma triVal [DecidableEq W] (p : Paint G H K S) (k : NoTri K S) (sz : 15 ≤ #S) :
    tri K K G S = 4 * M K S - 10 * (#S : ℤ) := by
  rw [triDeg, sum_congr rfl (fun x hx => inN p k sz hx), sum_sub_distrib, ← mul_sum,
    sum_const,nsmul_eq_mul,mul_comm _ (10 : ℤ)]
  rfl
lemma wedge (p : Paint G H K S) :
    ∑ x ∈ S, D G S x * D H S x = tri G G H S + tri H H G S + tri G H K S := by
  rw [tr2 (G := G) (H := G),tr2 (G := H) (H := H),tr1 (G := H) (H := G)]
  unfold tri
  simp only [ds,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  by_cases a : G.Adj x y
  · by_cases b : H.Adj x z
    · have n : y ≠ z := fun e => p.gh (e ▸ a) b
      rcases p.cov hy hz n with e|e|e
      · simp [E,a,b,e,show ¬H.Adj y z from p.gh e, show ¬K.Adj y z from p.gk e]
      · simp [E,a,b,e,show ¬G.Adj y z from fun i => p.gh i e, show ¬K.Adj y z from p.hk e]
      · simp [E,a,b,e,show ¬G.Adj y z from fun i => p.gk i e, show ¬H.Adj y z from fun i => p.hk i e]
    · simp [E,b]
  · simp [E,a]

lemma balanced [DecidableEq W] (p : Paint G H K S) (k : NoTri K S) (sz : 15 ≤ #S) :
    M G S = M K S := by
  have q := p.rot k
  have r := q.rot p.g

  have one := wedge p
  have two := wedge q
  rw [tr1 (G := G) (H := H) (K := K),tr2 (G := H) (H := G) (K := K)] at one
  have eq : ∀ x ∈ S, D G S x * D H S x - D H S x * D K S x = 5 * (D G S x - D K S x) := by
    intro x hx
    have a := size3 r p.h hx
    have b := size3 q p.g hx
    have c := size3 p k hx
    have t := p.total hx
    have bal : D G S x = D K S x ∨ D H S x = 5 := by
      unfold D at *
      omega
    rcases bal with u|u <;> rw [u] <;> ring
  have h := sum_congr (s₁ := S) rfl eq
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,one,two] at h
  have u1 := triVal r p.h sz
  have u2 := triVal r.flip p.h sz
  have u3 := triVal q p.g sz
  have u4 := triVal p.flip k sz
  unfold M at *
  omega

lemma totalM [DecidableEq W] (p : Paint G H K S) (k : NoTri K S) (sz : 15 ≤ #S) :
    3 * M K S = (#S : ℤ) * ((#S : ℤ) - 1) := by
  have a := balanced p k sz
  have b := balanced p.flip k sz
  have t : M G S + M H S + M K S = (#S : ℤ) * ((#S : ℤ) - 1) := by
    unfold M
    rw [← sum_add_distrib,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    have h := p.total hx
    unfold D
    omega
  omega

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
