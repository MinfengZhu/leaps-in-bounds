module
public import LeapsInBounds.Proofs.ThreeColorSixCharge
import all LeapsInBounds.Proofs.ThreeColorSixCharge
import all LeapsInBounds.Proofs.ThreeColorFlagCount
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColor31Shape
import all LeapsInBounds.Proofs.ThreeColorLocalSix
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
public def Agrees (C : Coloring) (e : Fin 6 ↪ V) (g : Graph) :=
  ∀ i j, i ≠ j → edgeColor C (e i) (e j) = g i j

variable {C : Coloring} {e : Fin 6 ↪ V} {g : Graph}
lemma restSet (x : Fin 6) : (rest x).toFinset = univ.erase x := by
  ext; simp [rest]
lemma restNd (x : Fin 6) : (rest x).Nodup := (List.nodup_finRange _).filter _

lemma greenEq (h : Agrees C e g) (x : Fin 6) :
    greenShape C ((univ.map e).erase (e x)) =
    greenWeight (((rest x).map fun i => 6 ^ ((rest x).filter fun j =>
      i != j && g i j == 2).length).sum) := by
  unfold greenShape
  rw [← map_erase,← restSet,sum_map,List.sum_toFinset _ (restNd x)]
  congr 2
  apply List.map_congr_left
  intro i _
  rw [filter_map,card_map,← List.toFinset_card_of_nodup ((restNd x).filter _), List.toFinset_filter]
  congr 2
  apply filter_congr
  intro j _
  by_cases ij : i = j
  · simp [ij]
  simp [ij,h i j ij]

lemma vertexEq (h : Agrees C e g) (x : Fin 6) :
    (if ∀ y ∈ (univ.map e).erase (e x), edgeColor C (e x) y = 2 then
      greenShape C ((univ.map e).erase (e x)) else 0) = vertex g x := by
  unfold vertex
  rw [greenEq h,← map_erase]
  have eq : (∀ y ∈ (univ.erase x).map e, edgeColor C (e x) y = 2) ↔
      (rest x).all (fun y => g x y == 2) = true := by
    simp only [forall_mem_map,List.all_eq_true,beq_iff_eq,← List.mem_toFinset,restSet]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h _ _ (mem_erase.mp hi).1.symm]
  simp only [eq]

lemma dirEq (h : Agrees C e g) (x y : Fin 6) (ne : y ≠ x) :
    tablePattern weight31 C (((univ.map e).erase (e x)).erase (e y)) (e x) (e y) =
      directed g x y := by
  have s : ((rest x).filter (· != y)).toFinset = (univ.erase x).erase y := by
    ext; simp [rest,and_comm]
  unfold directed tablePattern
  rw [h _ _ ne.symm,← map_erase,← map_erase,← s,sum_map,
    List.sum_toFinset _ ((restNd x).filter _)]
  congr 2
  apply List.map_congr_left
  intro z hz
  rw [← List.mem_toFinset,s] at hz
  simp only [pairTag,h x z (mem_erase.mp (mem_erase.mp hz).2).1.symm,
    h y z (mem_erase.mp hz).1.symm]

public theorem chargeEq (h : Agrees C e g) : localTotal C (univ.map e) = charge g := by
  unfold localTotal charge
  rw [sum_map,sum_map,← List.toFinset_finRange 6,List.sum_toFinset _ (List.nodup_finRange _),
    List.sum_toFinset _ (List.nodup_finRange _)]
  refine congrArg₂ (· + ·) (congrArg List.sum ?_) (congrArg List.sum ?_)
  · exact List.map_congr_left fun x _ => vertexEq h x
  apply List.map_congr_left
  intro x _
  rw [List.toFinset_finRange,← map_erase,← restSet,sum_map,List.sum_toFinset _ (restNd x)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [restSet,map_erase]
  exact dirEq h _ _ (by simpa [rest] using hy)

end LeapsInBounds.Proofs.ThreeColorFlag.Six
