module
public import LeapsInBounds.Proofs.ThreeColor31Catalog
public import LeapsInBounds.Proofs.ThreeColor31Numbers
public import LeapsInBounds.Proofs.ThreeColor31Maps
import all LeapsInBounds.Proofs.ThreeColor31Catalog
import all LeapsInBounds.Proofs.ThreeColor31Shape
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorCatalogCommon
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorCatalog14
import all LeapsInBounds.Proofs.ThreeColorLarge
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
open ThreeColorRamseyRecurrence

lemma project {n k : ℕ} (hn : 0 < n) {F : Fin n → Fin n → Fin 3}
    (r : Represents (matrix n k) F) (check : ∃ L, Checked n k L) :
    ∃ w ∈ masks31 n, ∃ e : Fin n ↪ Fin n, ∀ i j, i ≠ j →
      (F (e i) (e j) = 2 ↔ w.testBit (16*i.val+j.val) = true) := by
  obtain ⟨f,σ,h⟩ := r
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective σ.injective 2
  obtain ⟨L,hL⟩ := check
  obtain ⟨bound,t⟩ := hL c
  let a := L.getD c.val (0,0)
  let p : Fin n → Fin n := fun i => ⟨label n a.2 i.val,Nat.mod_lt _ hn⟩
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    exact (t i j ne).1 (congrArg Fin.val eq)
  refine ⟨(masks31 n).getD a.1 0,?_,(⟨p,inj⟩ : Fin n ↪ Fin n).trans f,?_⟩
  · change a.1 < (masks31 n).length at bound
    simp [List.getD,bound,List.getElem_mem]
  intro i j ne
  change F (f (p i)) (f (p j)) = 2 ↔ _
  rw [h _ _ (inj.ne ne),← hc,σ.injective.eq_iff,Fin.ext_iff]
  exact (t i j ne).2

lemma catalog {n : ℕ} (lo : 14 ≤ n) (hi : n ≤ 16) {F : Fin n → Fin n → Fin 3}
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    ∃ w ∈ masks31 n, ∃ e : Fin n ↪ Fin n, ∀ i j, i ≠ j →
      (F (e i) (e j) = 2 ↔ w.testBit (16*i.val+j.val) = true) := by
  rcases (show n = 14 ∨ n = 15 ∨ n = 16 by omega) with rfl|rfl|rfl
  · rcases classify14 sy nt with ⟨x,d,m,p,s,q,l⟩|r
    · obtain ⟨k,hk,h⟩ := Catalog31.full sy nt s q l
      exact project (by decide) (by simpa only [matrix,ite_true,hk] using h) (mapsAll14 k (by omega))
    exact project (k := 527) (by decide) r (mapsAll14 527 (by decide))
  · rcases classifyLarge (.inl rfl) sy nt with r|r
    · exact project (k := 0) (by decide) r maps15_0
    exact project (k := 1) (by decide) r maps15_1
  rcases classifyLarge (.inr rfl) sy nt with r|r
  · exact project (k := 0) (by decide) r maps16_0
  exact project (k := 1) (by decide) r maps16_1

public theorem linkEstimate31 : LinkEstimate := by
  intro C N lo hi nt
  let f := N.equivFin.symm
  let F := fun i j => edgeColor C (f i).val (f j).val
  have sy : ∀ i j, F i j = F j i := by
    intro i j
    simp only [F,edgeColor,min_comm (f i).val,max_comm (f i).val]
  have inj : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
  have no : NoMonoTri30 F := fun i j k ij ik jk =>
    nt _ (f i).property _ (f j).property _ (f k).property (inj.ne ij) (inj.ne ik) (inj.ne jk)
  obtain ⟨w,hw,e,he⟩ := catalog lo hi sy no
  let g : Fin #N ↪ V := ⟨fun i => (f (e i)).val,inj.comp e.injective⟩
  have eq : univ.map g = N := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (f (e i)).property
    simp
  have bound := numbers #N w hw
  rw [score_eq (C := C) g he,eq] at bound
  exact bound
end LeapsInBounds.Proofs.ThreeColorFlag.Links
