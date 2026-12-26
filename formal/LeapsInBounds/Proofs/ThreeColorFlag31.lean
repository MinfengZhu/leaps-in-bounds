module
public import LeapsInBounds.Proofs.ThreeColorFlag
import all LeapsInBounds.Proofs.ThreeColorFlag
import all LeapsInBounds.Proofs.ThreeColor31Cut
import all LeapsInBounds.Proofs.ThreeColor31
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
## Assembly for the smaller order-31 certificate

The arc weights depend only on the edge color. All shape terms are
concentrated in green neighborhoods, so red and blue links need only
their cardinalities. The local estimates are hypotheses of assemble31.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorFlag
open ThreeColorRamseyRecurrence ThreeColorRamsey

namespace Prices
variable {W : Type} [DecidableEq W] {S : Finset W} (p : Prices W)
public theorem refuteSimple31 {ι : Type} (I : Finset ι) (A : ι → Finset W)
    (v : ι → W → ℤ) (sz : #S = 31) (h : ∀ i ∈ I, A i ⊆ S ∧ #(A i) = 4)
    (root : ∀ x ∈ S, 326956436220379136 ≤ -p.vertex x)
    (localBound : ∀ x ∈ S, 3 * (-2025162985028) ≤ p.link S x)
    (edge : ∀ x ∈ S, ∀ y ∈ S.erase x, -1047259950390 ≤ p.directed S x y + p.directed S y x)
    (cells : ∀ T ∈ S.powersetCard 6, -19047947904 + (∑ i ∈ I, onSix S (A i) (v i) T) ≤
      p.six S T) : False := by
  have a := sum_le_sum root
  have b := sum_le_sum localBound
  have c := sum_le_sum fun x hx => sum_le_sum (edge x hx)
  have d := sum_le_sum cells
  have e := flagNonnegative I A v (S := S) (by omega) h
  have f := p.cancel S
  rw [sum_const,nsmul_eq_mul,sz] at a b
  have elem (x) (hx : x ∈ S) : (∑ _y ∈ S.erase x, (-1047259950390 : ℤ)) =
      30 * (-1047259950390 : ℤ) := by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,sz]
    decide
  rw [sum_congr rfl elem,sum_const,nsmul_eq_mul,sz] at c
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,sz] at d
  have count : Nat.choose 31 6 = 736281 := by decide
  rw [count] at d
  omega

end Prices

public abbrev V := Fin 31
public abbrev Coloring := V → V → Fin 3

public def edgeColor (C : Coloring) (x y : V) := C (min x y) (max x y)

public def price (c : Fin 3) : ℤ :=
  if c = 0 then 12679764332161988608
  else if c = 1 then 12679764331770916864
  else -18303518597065527296

public def linkCap (d : ℕ) : ℤ :=
  53046080686722714316 + 30983282928836444160 * ((d : ℤ) - 14)

/-- The five-element remainder contributes only for a green star. -/
public def charges (C : Coloring) (shape : Finset V → ℤ)
    (pattern : Finset V → V → V → ℤ) : Prices V where
  vertex _ := -326956436220379136
  arc x y := price (edgeColor C x y)
  shape T x := if x ∈ T ∧ T.erase x ⊆ nbr31 C 2 x then shape (T.erase x) else 0
  pattern T x y := if x ∈ T ∧ y ∈ T then pattern ((T.erase x).erase y) x y else 0

lemma sumInsert {W : Type} [DecidableEq W] (x : W) (N : Finset W) (hx : x ∉ N)
    [Fintype W] (f : Finset W → ℤ) (n : ℕ) :
    (∑ T ∈ (univ : Finset W).powersetCard (n+1),
      if x ∈ T ∧ T.erase x ⊆ N then f (T.erase x) else 0) =
    ∑ U ∈ N.powersetCard n, f U := by
  rw [← sum_filter]
  refine sum_bij' (fun T _ => T.erase x) (fun U _ => insert x U) ?_ ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨ht,i,u⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨u,by rw [card_erase_of_mem i,(mem_powersetCard.mp ht).2];omega⟩
  · intro U h
    obtain ⟨u,c⟩ := mem_powersetCard.mp h
    have e : x ∉ U := fun t => hx (u t)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem e,c]⟩,
      mem_insert_self _ _,by rw [erase_insert e];exact u⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2.1
  · exact fun _ h => erase_insert (fun t => hx ((mem_powersetCard.mp h).1 t))
  · exact fun _ _ => rfl

lemma sumArc (C : Coloring) (x : V) :
    (∑ y ∈ univ.erase x, price (edgeColor C x y)) =
    (#(nbr31 C 0 x) : ℤ) * price 0 + (#(nbr31 C 1 x) : ℤ) * price 1 +
      (#(nbr31 C 2 x) : ℤ) * price 2 := by
  have eq (c : Fin 3) : (#(nbr31 C c x) : ℤ) * price c =
      ∑ y ∈ univ.erase x, if edgeColor C x y = c then price c else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have u : (univ.erase x).filter (fun y => edgeColor C x y = c) = nbr31 C c x := by
      ext y
      rw [mem_filter,mem_erase]
      simp [nbr31, edgeColor, ne_comm]
    rw [u]
  rw [eq,eq,eq,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h : ∀ c : Fin 3, price c = (if c = 0 then price 0 else 0) +
      (if c = 1 then price 1 else 0) + (if c = 2 then price 2 else 0) := by decide
  exact h _

lemma goodDegrees (C : Coloring) (r : ¬ HasMonoClique 31 C 0 3) (b : ¬ HasMonoClique 31 C 1 3)
    (g : ¬ HasMonoClique 31 C 2 4) (x : V) :
    #(nbr31 C 0 x) ≤ 8 ∧ #(nbr31 C 1 x) ≤ 8 ∧ 14 ≤ #(nbr31 C 2 x) ∧
    #(nbr31 C 2 x) ≤ 16 ∧ #(nbr31 C 0 x) + #(nbr31 C 1 x) + #(nbr31 C 2 x) = 30 := by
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
  have a := degreeBounds p (avoid _ _ g) sz (mem_univ x)
  have h := degreeBounds p.flip (avoid _ _ g) sz (mem_univ x)
  have t := p.total (mem_univ x)
  have e := cases31 p (avoid _ _ g) sz (mem_univ x)
  rw [sz] at t
  have deg (i : Fin 3) : D (colorGraph C i) univ x = (#(nbr31 C i x) : ℤ) := rfl
  change #(nbr31 C 0 x) + #(nbr31 C 1 x) + #(nbr31 C 2 x) = 30 at t
  simp only [deg] at a h e
  rcases e with ⟨l,_⟩|⟨l,_⟩|⟨l,_⟩ <;> omega

lemma sumTwo (x y : V) (ne : x ≠ y) (f : Finset V → ℤ) :
    (∑ T ∈ (univ : Finset V).powersetCard 6,
      if x ∈ T ∧ y ∈ T then f ((T.erase x).erase y) else 0) =
    ∑ U ∈ ((univ.erase x).erase y).powersetCard 4, f U := by
  rw [← sum_filter]
  refine sum_bij' (fun T _ => (T.erase x).erase y) (fun U _ => insert x (insert y U))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T h
    obtain ⟨ht,i,j⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (erase_subset_erase _ (subset_univ _)),
      by rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,j⟩),card_erase_of_mem i,
        (mem_powersetCard.mp ht).2]⟩
  · intro U h
    obtain ⟨u,c⟩ := mem_powersetCard.mp h
    have e : x ∉ U := fun t => (mem_erase.mp (mem_erase.mp (u t)).2).1 rfl
    have l : y ∉ U := fun t => (mem_erase.mp (u t)).1 rfl
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simp⟩
    rw [card_insert_of_notMem (by simp [ne,e]),card_insert_of_notMem l,c]
  · intro T h
    obtain ⟨_,i,j⟩ := mem_filter.mp h
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,j⟩),insert_erase i]
  · intro U h
    have u := (mem_powersetCard.mp h).1
    have e : x ∉ U := fun t => (mem_erase.mp (mem_erase.mp (u t)).2).1 rfl
    have l : y ∉ U := fun t => (mem_erase.mp (u t)).1 rfl
    rw [erase_insert (by simp [ne,e]),erase_insert l]

public def Avoids31 (C : Coloring) : Prop :=
  ¬ HasMonoClique 31 C 0 3 ∧ ¬ HasMonoClique 31 C 1 3 ∧ ¬ HasMonoClique 31 C 2 4

/-- The edge bound uses four additional vertices without distinguishing
their order. -/
public def edgeSum (x y : V) (pattern : Finset V → V → V → ℤ) :=
  ∑ U ∈ ((univ.erase x).erase y).powersetCard 4, (pattern U x y + pattern U y x)

public theorem assemble31 {ι : Type} (I : Finset ι) (A : ι → Finset V)
    (v : Coloring → ι → V → ℤ)
    (shape : Coloring → Finset V → ℤ)
    (pattern : Coloring → Finset V → V → V → ℤ)
    (roots : ∀ i ∈ I, #(A i) = 4)
    (neighborhood : ∀ C, Avoids31 C → ∀ x,
      ∑ U ∈ (nbr31 C 2 x).powersetCard 5, shape C U ≤ linkCap #(nbr31 C 2 x))
    (edges : ∀ C, Avoids31 C → ∀ x y, x ≠ y →
      edgeSum x y (pattern C) ≤ 2 * price (edgeColor C x y) + 1047259950390)
    (six : ∀ C, Avoids31 C → ∀ T : Finset V, #T = 6 →
      -19047947904 + (∑ i ∈ I, onSix univ (A i) (v C i) T) ≤
        (charges C (shape C) (pattern C)).six univ T) :
    UpperBound 3 3 4 31 := by
  intro C
  by_contra! bad
  have h : Avoids31 C := bad
  apply Prices.refuteSimple31 (charges C (shape C) (pattern C)) I A (v C)
    (S := univ) (by simp [V]) (fun i hi => ⟨subset_univ _,roots i hi⟩)
    (fun _ _ => by change (326956436220379136 : ℤ) ≤ -(-326956436220379136); decide)
  · intro x _
    have hx : x ∉ nbr31 C 2 x := by simp [nbr31]
    unfold Prices.link
    simp only [charges]
    rw [sumArc,sumInsert x _ hx]
    obtain ⟨r,b,g,k,t⟩ := goodDegrees C bad.1 bad.2.1 bad.2.2 x
    have q := neighborhood C h x
    unfold linkCap at q
    have r0 : price 0 = 12679764332161988608 := by decide
    have r1 : price 1 = 12679764331770916864 := by decide
    have r2 : price 2 = -18303518597065527296 := by decide
    rw [r0,r1,r2]
    generalize hsum : (∑ U ∈ (nbr31 C 2 x).powersetCard 5, shape C U) = z at q ⊢
    omega
  · intro x _ y hy
    have ne := (mem_erase.mp hy).1
    have e := edges C h x y ne.symm
    unfold edgeSum at e
    rw [sum_add_distrib] at e
    unfold Prices.directed
    simp only [charges]
    rw [sumTwo x y ne.symm (fun T => pattern C T x y),
      sumTwo y x ne (fun T => pattern C T y x),show ((univ.erase y).erase x) = (univ.erase x).erase y from erase_right_comm]
    have eq : edgeColor C y x = edgeColor C x y := by unfold edgeColor;rw [min_comm,max_comm]
    rw [eq]
    omega
  · exact fun T ht => six C h T (mem_powersetCard.mp ht).2

end LeapsInBounds.Proofs.ThreeColorFlag
