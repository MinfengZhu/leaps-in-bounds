module
public import LeapsInBounds.Proofs.ThreeColorDense14
public import LeapsInBounds.Proofs.ThreeColorHigh14
public import LeapsInBounds.Proofs.ThreeColorRootPairs
import all LeapsInBounds.Proofs.ThreeColorHigh14
import all LeapsInBounds.Proofs.ThreeColorRootPairs
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorGlue30
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorDense14
import all LeapsInBounds.Proofs.ThreeColor30

open Finset
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks ThreeColorRamsey

public def DoubleCases (r t : ℕ) : Prop :=
  ∀ d m : Fin 3 → ℕ, d 0 + d 1 + d 2 = 13 →
    (∀ i, 4 ≤ d i ∧ d i ≤ 5) → (∀ i, m i ∈ twoColorMasks (d i)) →
    PathArms d m → StarCase 7 r t d m

lemma richNumbering {C : Fin 30 → Fin 30 → Fin 3} {x}
    (d : #(nbr30 C 2 x) = 14) (many : manyFive C x)
    (e : Fin 14 ↪ Fin 30) (mem : ∀ i, e i ∈ nbr30 C 2 x)
    {F : Fin 14 → Fin 14 → Fin 3}
    (edge : ∀ i j, C (min (e i) (e j)) (max (e i) (e j)) = 2 → F i j = 2) :
    FiveRich F := by
  have onto : nbr30 C 2 x = univ.map e :=
    (eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact mem i) (by simp [d])).symm
  unfold manyFive at many
  unfold FiveRich
  rw [← card_map (f := e)]
  apply many.trans
  apply card_le_card
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  rw [onto] at hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hy
  refine mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rw [← card_map (f := e)]
  apply h.trans
  apply card_le_card
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  rw [onto] at hz
  obtain ⟨j,_,rfl⟩ := mem_map.mp hz
  obtain ⟨_,ne,c⟩ := mem_filter.mp hz'
  exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr
    ⟨fun eq => ne (congrArg e eq.symm),mem_univ _⟩,edge i j c⟩,rfl⟩

lemma richBlock (solve : ∀ r ∈ masks8, ∀ t ∈ masks7, DoubleCases r t)
    (F : Blocks30 (blockSizes 8 7 14) → Blocks30 (blockSizes 8 7 14) → Fin 3)
    (sy : ∀ i j, F i j = F j i)
    (rich : FiveRich (fun i j => F ⟨2,i⟩ ⟨2,j⟩)) : BlockHit F := by
  by_contra bad
  obtain ⟨A,sym,no,green,mask⟩ := normalizeAt (d := blockSizes 8 7 14) (by decide) F sy bad
  obtain ⟨r,hr,a⟩ := mask 0 (by decide)
  obtain ⟨t,ht,b⟩ := mask 1 (by decide)
  have u : FiveRich (fun i j => A (greenV 7 14 i) (greenV 7 14 j)) := by
    have eq : (fun i j : Fin 14 => A (greenV 7 14 i) (greenV 7 14 j)) =
        (fun i j => F ⟨2,i⟩ ⟨2,j⟩) := funext fun i => funext fun j => green i j
    rw [eq]
    exact rich
  obtain ⟨x,d,m,p,s,q,l⟩ := doublePath14 (fun _ _ => sym _ _) (greenNT sym no) u
  exact no (starHit sym a b s
    (solve r hr t ht d m s.sizes (fun i => ⟨l i,(s.range i).2⟩) s.mask q))

lemma richSwap (solve : ∀ r ∈ masks8, ∀ t ∈ masks7, DoubleCases r t)
    (F : Blocks30 (blockSizes 7 8 14) → Blocks30 (blockSizes 7 8 14) → Fin 3)
    (sy : ∀ i j, F i j = F j i)
    {C x} (d : #(nbr30 C 2 x) = 14) (many : manyFive C x)
    (e : Fin 14 ↪ Fin 30) (mem : ∀ i, e i ∈ nbr30 C 2 x)
    (edge : ∀ i j, F ⟨2,i⟩ ⟨2,j⟩ = C (min (e i) (e j)) (max (e i) (e j))) :
    BlockHit F := by
  have eq : ∀ i, blockSizes 8 7 14 i = blockSizes 7 8 14 (exchange i) := by decide
  have invol : ∀ i, exchange (exchange i) = i := by decide
  have inj : Function.Injective exchange := Function.LeftInverse.injective invol
  let f : Blocks30 (blockSizes 8 7 14) ↪ Blocks30 (blockSizes 7 8 14) :=
    ⟨Sigma.map exchange (fun i => Fin.cast (eq i)),
      inj.sigma_map (fun i => fun _ _ e => Fin.ext (congrArg (fun t : Fin (blockSizes 7 8 14 (exchange i)) => t.val) e))⟩
  have h := richBlock solve (fun i j => exchange (F (f i) (f j)))
    (fun i j => congrArg exchange (sy _ _)) (richNumbering d many e mem (by
      intro i j a
      change exchange (F ⟨2,i⟩ ⟨2,j⟩) = 2
      exact congrArg exchange ((edge i j).trans a)))
  exact hitMap exchange (by decide) f (fun _ => rfl) (fun _ _ => (invol _).symm) h

public theorem upperOfDensePairs
    (h13 : ∀ r ∈ masks8, ∀ t ∈ masks8, r ≤ t → PairCase 8 13 r t)
    (h14 : ∀ r ∈ masks8, ∀ t ∈ masks7, DoubleCases r t) :
    UpperBound 3 3 4 30 := by
  have small : NoGlue30 (blockSizes 8 8 13) := by
    apply normalize (by decide)
    intro F sy h
    obtain ⟨r,hr,a⟩ := h 0 (by decide)
    obtain ⟨t,ht,b⟩ := h 1 (by decide)
    have pair : PairCase 8 13 r t := by
      rcases Nat.le_total r t with le|le
      · exact h13 r hr t ht le
      exact reversePair (h13 t ht r hr le)
    exact pair F sy a b
  intro C
  by_contra! bad
  obtain ⟨x,h⟩ := denseNecessary30 C bad.1 bad.2.1 bad.2.2
  suffices HasMonoClique 30 C 0 3 ∨ HasMonoClique 30 C 1 3 ∨ HasMonoClique 30 C 2 4 from
    bad.2.2 ((this.resolve_left bad.1).resolve_left bad.2.1)
  have sz (r b g) (a : #(nbr30 C 0 x) = r) (u : #(nbr30 C 1 x) = b)
      (z : #(nbr30 C 2 x) = g) : ∀ i, #(nbr30 C i x) = blockSizes r b g i := by
    have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
    intro i
    rcases split3 i with rfl|rfl|rfl
    · exact a
    · exact u
    exact z
  rcases h with ⟨a,b,g⟩|⟨g,m,⟨a,b⟩|⟨a,b⟩⟩
  · exact closeGlue30 C x (sz _ _ _ a b g) small
  · apply closeGlueWith C x (sz _ _ _ a b g)
    rintro F sy ⟨e,mem,edge⟩
    exact richSwap h14 F sy g m e mem edge
  · apply closeGlueWith C x (sz _ _ _ a b g)
    rintro F sy ⟨e,mem,edge⟩
    exact richBlock h14 F sy (richNumbering g m e mem (fun i j h => (edge i j).trans h))

/-- The 14-point branch needs only the three choices for the color
of the five-set. Both remaining arms have the unique path mask. -/
public theorem upperOfDenseRoots
    (h13 : ∀ r ∈ masks8, ∀ t ∈ masks8, r ≤ t → RootCases 8 13 r t)
    (h14 : ∀ r ∈ masks8, ∀ t ∈ masks7, DoubleCases r t) :
    UpperBound 3 3 4 30 := by
  exact upperOfDensePairs (fun r hr t ht le => solveRoot (.inl rfl) (h13 r hr t ht le)) h14

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
