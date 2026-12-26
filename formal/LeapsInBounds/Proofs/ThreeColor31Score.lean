module
public import LeapsInBounds.Proofs.ThreeColor31Shape
import all LeapsInBounds.Proofs.ThreeColor31Shape
import all LeapsInBounds.Proofs.ThreeColorFlag31
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links

@[expose] public def chooseSum {α : Type} : ℕ → List α → (List α → ℤ) → ℤ
  | 0, _, f => f []
  | _+1, [], _ => 0
  | k+1, a::l, f => chooseSum (k+1) l f + chooseSum k l (fun t => f (a::t))

lemma choose_eq {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup)
    (k : ℕ) (f : List α → ℤ) (g : Finset α → ℤ)
    (h : ∀ t : List α, t.Nodup → t ⊆ l → t.length = k → f t = g t.toFinset) :
    chooseSum k l f = ∑ U ∈ l.toFinset.powersetCard k, g U := by
  induction l generalizing k f g with
  | nil =>
    cases k with
    | zero => simpa [chooseSum] using h [] (by simp) (by simp) rfl
    | succ k => simp [chooseSum,powersetCard_eq_empty.mpr (show #(∅ : Finset α) < k+1 by simp)]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simpa [chooseSum] using h [] (by simp) (by simp) rfl
    | succ k =>
      have out : a ∉ l.toFinset := by simpa
      rw [chooseSum,List.toFinset_cons,powersetCard_succ_insert out,sum_union]
      · congr 1
        · exact ih hl _ _ _ fun t ht sub => h t ht (List.subset_cons_of_subset a sub)
        · rw [sum_image]
          · apply ih hl
            intro t ht sub sz
            rw [h (a::t) (List.nodup_cons.mpr ⟨fun e => ha (sub e),ht⟩)
              (List.cons_subset_cons _ sub) (by simp [sz]), List.toFinset_cons]
          · intro x hx y hy eq
            have nx := mt (@(mem_powersetCard.mp hx).1 a) out
            have ny := mt (@(mem_powersetCard.mp hy).1 a) out
            simpa [nx,ny] using congrArg (fun s : Finset α => s.erase a) eq
      · refine disjoint_left.mpr ?_
        intro U hu he
        obtain ⟨T,_,rfl⟩ := mem_image.mp he
        exact out ((mem_powersetCard.mp hu).1 (mem_insert_self _ _))

@[expose] public def shape {n : ℕ} (w : ℕ) (t : List (Fin n)) : ℤ :=
  greenWeight (t.map fun i => 6 ^ (t.filter fun j => i != j && w.testBit (16*i.val+j.val)).length).sum

@[expose] public def score (n w : ℕ) := chooseSum 5 (List.finRange n) (shape w)

public theorem score_eq {n w : ℕ} {C : Coloring} (e : Fin n ↪ V)
    (h : ∀ i j, i ≠ j → (edgeColor C (e i) (e j) = 2 ↔ w.testBit (16*i.val+j.val) = true)) :
    score n w = ∑ U ∈ (univ.map e).powersetCard 5, greenShape C U := by
  rw [powersetCard_map,sum_map,score,← List.toFinset_finRange n]
  apply choose_eq _ (List.nodup_finRange n)
  intro t ht _ _
  change shape w t = greenShape C (t.toFinset.map e)
  unfold shape greenShape
  rw [sum_map, List.sum_toFinset _ ht]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [filter_map,card_map,← List.toFinset_card_of_nodup (ht.filter _), List.toFinset_filter]
  congr 2
  apply filter_congr
  intro j _
  by_cases ij : i = j
  · simp [ij]
  simp [ij,h i j ij]

end LeapsInBounds.Proofs.ThreeColorFlag.Links
