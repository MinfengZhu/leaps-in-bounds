module
public import LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorGlue30
import all LeapsInBounds.Proofs.ThreeColor30

/-!
A green neighborhood is a three-coloring with no monochromatic triangle.
At any fixed root, its three parts carry triangle-free two-colorings.
The order of the other colors is cyclic, so colors are never identified
across different parts.
-/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks
variable {n : ℕ} {F : Fin n → Fin n → Fin 3}

public def NoMonoTri30 (F : Fin n → Fin n → Fin 3) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → F x y = F x z → F x y ≠ F y z

public def nextColor (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

lemma colors3 : ∀ i c : Fin 3, c ≠ i → c ≠ nextColor i → c = nextColor (nextColor i) := by
  decide

def part (F : Fin n → Fin n → Fin 3) (x : Fin n) (i : Fin 3) :=
  (univ.erase x).filter fun y => F x y = i

lemma sumParts (F : Fin n → Fin n → Fin 3) (x : Fin n) :
    #(part F x 0) + #(part F x 1) + #(part F x 2) = n - 1 := by
  have one : ∀ i : Fin 3, (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) +
      (if i = 2 then 1 else 0) = (1 : ℕ) := by decide
  simp only [part,card_filter,← sum_add_distrib,one]
  simp

lemma classifyPart (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (x : Fin n) (i : Fin 3) {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 6)
    (p : Fin k → Fin n) (hp : Function.Injective p) (mem : ∀ y, p y ∈ part F x i) :
    ∃ (q : Fin k → Fin k), Function.Injective q ∧ ∃ m ∈ twoColorMasks k,
      ∀ u v, u ≠ v → F (p (q u)) (p (q v)) =
        if bit m u v then nextColor i else nextColor (nextColor i) := by
  have noti {a b} (ne : a ≠ b) : F (p a) (p b) ≠ i := by
    obtain ⟨ma,ea⟩ := mem_filter.mp (mem a)
    obtain ⟨mb,eb⟩ := mem_filter.mp (mem b)
    intro e
    exact nt x (p a) (p b) (mem_erase.mp ma).1.symm (mem_erase.mp mb).1.symm (hp.ne ne)
      (ea.trans eb.symm) (ea.trans e.symm)
  let g := fun u v => decide (F (p u) (p v) = nextColor i)
  have other {u v} (ne : u ≠ v) (e : g u v = false) :
      F (p u) (p v) = nextColor (nextColor i) :=
    colors3 i _ (noti ne) (of_decide_eq_false e)
  have valid (q : Fin k → Fin k) (hq : Function.Injective q) :
      Valid (fun u v => g (q u) (q v)) ∧ Short (fun u v => g (q u) (q v)) := by
    have no {a b c : Fin k} (ab : a < b) (bc : b < c) :=
      nt (p (q a)) (p (q b)) (p (q c)) (hp.ne (hq.ne ab.ne))
        (hp.ne (hq.ne (ab.trans bc).ne)) (hp.ne (hq.ne bc.ne))
    have hs : Short (fun u v => g (q u) (q v)) := by
      intro a b c ab bc u v w
      have r := other (hq.ne ab.ne) u
      exact no ab bc (r.trans (other (hq.ne (ab.trans bc).ne) v).symm)
        (r.trans (other (hq.ne bc.ne) w).symm)
    refine ⟨⟨?_,?_,?_⟩,hs⟩
    · intro u v
      unfold g
      rw [sy (p (q u)) (p (q v))]
    · intro a b c ab bc u v w
      simp only [g,decide_eq_true_eq] at u v w
      exact no ab bc (u.trans v.symm) (u.trans w.symm)
    · intro a b c d ab bc cd u v _ w _ _
      exact hs a b c ab bc u v w
  obtain ⟨q,hq,m,hm,r⟩ := classifyShort lo hi g valid
  refine ⟨q,hq,m,hm,?_⟩
  intro u v ne
  rw [← r u v ne]
  split
  · next h => exact of_decide_eq_true h
  · next h => exact other (hq.ne ne) (Bool.eq_false_iff.mpr h)

lemma partCap (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F)
    (x : Fin n) (i : Fin 3) : #(part F x i) ≤ 5 := by
  by_contra! big
  have le : 6 ≤ #(part F x i) := by omega
  let p := fun a : Fin 6 => ((part F x i).equivFin.symm (Fin.castLE le a)).val
  have hp : Function.Injective p := fun _ _ e =>
    Fin.castLE_injective le ((part F x i).equivFin.symm.injective (Subtype.ext e))
  obtain ⟨_,_,m,hm,_⟩ := classifyPart sy nt x i (by decide) (by decide) p hp
    (fun a => ((part F x i).equivFin.symm (Fin.castLE le a)).property)
  simp [twoColorMasks] at hm

public structure Star30 (F : Fin n → Fin n → Fin 3) (x : Fin n) (d m : Fin 3 → ℕ)
    (p : Fin 3 → ℕ → Fin n) : Prop where
  sizes : d 0 + d 1 + d 2 = n - 1
  range : ∀ i, 2 ≤ d i ∧ d i ≤ 5
  mask : ∀ i, m i ∈ twoColorMasks (d i)
  spoke : ∀ i u, u < d i → x ≠ p i u ∧ F x (p i u) = i
  inj : ∀ i u v, u < d i → v < d i → u ≠ v → p i u ≠ p i v
  inside : ∀ i u v, u < d i → v < d i → u ≠ v →
    F (p i u) (p i v) =
      if (m i).testBit (8*u+v) then nextColor i else nextColor (nextColor i)

public theorem greenStar (sz : 13 ≤ n) (sy : ∀ i j, F i j = F j i)
    (nt : NoMonoTri30 F) (x : Fin n) : ∃ d m p, Star30 F x d m p := by
  let d := fun i => #(part F x i)
  have sizes : d 0 + d 1 + d 2 = n - 1 := sumParts F x
  have cap (i) : d i ≤ 5 := partCap sy nt x i
  have bounds (i : Fin 3) : 2 ≤ d i ∧ d i ≤ 5 := by
    have split3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have := cap 0
    have := cap 1
    have := cap 2
    rcases split3 i with rfl|rfl|rfl <;> omega
  let f (i) (u : Fin (d i)) := ((part F x i).equivFin.symm u).val
  have inj (i) : Function.Injective (f i) := fun _ _ e =>
    (part F x i).equivFin.symm.injective (Subtype.ext e)
  have links (i) := classifyPart sy nt x i (bounds i).1 (by have := cap i; omega)
    (f i) (inj i) (fun u => ((part F x i).equivFin.symm u).property)
  choose q hq m hm h using links
  let p (i : Fin 3) (u : ℕ) := if hu : u < d i then f i (q i ⟨u,hu⟩) else x
  refine ⟨d,m,p,sizes,bounds,hm,?_,?_,?_⟩
  · intro i u hu
    simp only [p,dite_eq_left hu]
    have mem : f i (q i ⟨u,hu⟩) ∈ part F x i :=
      ((part F x i).equivFin.symm _).property
    obtain ⟨a,b⟩ := mem_filter.mp mem
    exact ⟨(mem_erase.mp a).1.symm,b⟩
  · intro i u v hu hv ne
    simp only [p,dite_eq_left hu,dite_eq_left hv]
    exact (inj i).ne ((hq i).ne (fun eq => ne (congrArg Fin.val eq)))
  · intro i u v hu hv ne
    simp only [p,dite_eq_left hu,dite_eq_left hv]
    exact h i ⟨u,hu⟩ ⟨v,hv⟩ (fun eq => ne (congrArg Fin.val eq))

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
