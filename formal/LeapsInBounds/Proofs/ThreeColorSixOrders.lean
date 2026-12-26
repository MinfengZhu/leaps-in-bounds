module
public import LeapsInBounds.Proofs.ThreeColorSixOrderFacts
import all LeapsInBounds.Proofs.ThreeColorSixEval
import all LeapsInBounds.Proofs.ThreeColorLocalSix
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
def lift4 (e : Fin 6 ↪ V) (p : Four) : Root := (e p.1,e p.2.1,e p.2.2.1,e p.2.2.2)

lemma liftInj (e : Fin 6 ↪ V) : Function.Injective (lift4 e) := by
  rintro ⟨a,b,c,d⟩ ⟨u,v,w,z⟩
  simp [lift4]

lemma size4 (e : Fin 6 ↪ V) (p : Four) : #(support (lift4 e p)) = 4 ↔ distinct p := by
  rcases p with ⟨a,b,c,d⟩
  let l := [e a,e b,e c,e d]
  have h : #l.toFinset = l.length ↔ l.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦l⟧)
  simpa [l,support,lift4,distinct,not_or,and_assoc] using h

lemma roots_eq (e : Fin 6 ↪ V) :
    roots (univ.map e) = ((orders.map front).map (lift4 e)).toFinset := by
  ext p
  rw [inRoots,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨sub,sz⟩
    rcases p with ⟨a,b,c,d⟩
    simp only [support,insert_subset_iff,singleton_subset_iff,mem_map] at sub
    obtain ⟨⟨i,_,rfl⟩,⟨j,_,rfl⟩,⟨k,_,rfl⟩,⟨l,_,rfl⟩⟩ := sub
    exact ⟨(i,j,k,l),exhaust _ _ _ _ ((size4 e _).mp sz),rfl⟩
  rintro ⟨q,h,rfl⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact ⟨by simp [support,lift4,insert_subset_iff,singleton_subset_iff],(size4 e _).mpr (orderFacts t ht).1⟩

lemma rest_eq (e : Fin 6 ↪ V) (t : Order) (h : t ∈ orders) :
    univ.map e \ support (lift4 e (front t)) = {e (last t).1,e (last t).2} := by
  ext x
  by_cases hx : x ∈ univ.map e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    simpa [support,lift4,not_or] using (orderFacts t h).2.2 i
  simp [hx, show x ≠ e (last t).1 from fun r => hx (r ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩),
    show x ≠ e (last t).2 from fun r => hx (r ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩)]

end LeapsInBounds.Proofs.ThreeColorFlag.Six
