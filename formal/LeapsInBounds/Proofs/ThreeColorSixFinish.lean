module
public import LeapsInBounds.Proofs.ThreeColorSixGram
public import LeapsInBounds.Proofs.ThreeColorSixCover
public import LeapsInBounds.Proofs.ThreeColor31Links
import all LeapsInBounds.Proofs.ThreeColorSixSound
import all LeapsInBounds.Proofs.ThreeColorSixTrace
import all LeapsInBounds.Proofs.ThreeColorSixEval
import all LeapsInBounds.Proofs.ThreeColorSixCharge
import all LeapsInBounds.Proofs.ThreeColorSixTransport
import all LeapsInBounds.Proofs.ThreeColorFlagReduction
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorLocalSix
import Mathlib.Data.Fintype.EquivFin
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six

lemma symm (C : Coloring) (x y : V) : edgeColor C x y = edgeColor C y x := by
  unfold edgeColor
  rw [min_comm,max_comm]

lemma tri (C : Coloring) (h : Avoids31 C) (x y z : V)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (lt : (edgeColor C x y).val < 2)
    (e : edgeColor C x y = edgeColor C x z) (f : edgeColor C x y = edgeColor C y z) : False := by
  let U : Finset V := {x,y,z}
  have sz : #U = 3 := by simp [U,xy,xz,yz]
  have cl : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → edgeColor C a b = edgeColor C x y := by
    simp only [U,mem_insert,mem_singleton]
    rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | rfl | exact e.symm | exact f.symm |
      exact symm _ _ _ | exact (symm _ _ _).trans e.symm | exact (symm _ _ _).trans f.symm
  have bad := cliqueOf cl
  rw [sz] at bad
  rcases (show edgeColor C x y = 0 ∨ edgeColor C x y = 1 by omega) with q|q
  · rw [q] at bad; exact h.1 bad
  rw [q] at bad; exact h.2.1 bad

lemma quad (C : Coloring) (h : Avoids31 C) (x y z w : V)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (a : edgeColor C x y = 2) (b : edgeColor C x z = 2) (c : edgeColor C x w = 2)
    (d : edgeColor C y z = 2) (e : edgeColor C y w = 2) (f : edgeColor C z w = 2) : False := by
  let U : Finset V := {x,y,z,w}
  have sz : #U = 4 := by simp [U,xy,xz,xw,yz,yw,zw]
  have cl : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → edgeColor C i j = 2 := by
    simp only [U,mem_insert,mem_singleton]
    rintro i (rfl|rfl|rfl|rfl) j (rfl|rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | assumption | rwa [symm]
  have bad := cliqueOf cl
  rw [sz] at bad
  exact h.2.2 bad

lemma representative (C : Coloring) (h : Avoids31 C) (T : Finset V) (ht : #T = 6) :
    ∃ e : X ↪ V, univ.map e = T ∧ ∃ m ∈ catalog, Agrees C e (color m) := by
  classical
  let f := (equivFinOfCardEq ht).symm
  let u : X ↪ V := ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩
  let S : Finset (X ↪ V) := univ.filter fun e => ∀ i, e i ∈ T
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _,fun i => (f i).property⟩
  let col := fun (e : X ↪ V) i j => edgeColor C (e i) (e j)
  obtain ⟨e,he,best⟩ := exists_min_image S (fun e => word (col e)) ⟨u,hu⟩
  have inside := (mem_filter.mp he).2
  have eq : univ.map e = T := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact inside i
    simp [ht,X]
  have a : Minimal (col e) := by
    refine ⟨fun _ _ => symm _ _ _,?_,?_,?_⟩
    · intro x y z xy xz yz
      exact tri C h _ _ _ (e.injective.ne xy) (e.injective.ne xz) (e.injective.ne yz)
    · intro x y z w xy xz xw yz yw zw
      exact quad C h _ _ _ _ (e.injective.ne xy) (e.injective.ne xz) (e.injective.ne xw)
        (e.injective.ne yz) (e.injective.ne yw) (e.injective.ne zw)
    intro p hp
    exact best ((⟨p,hp⟩ : X ↪ X).trans e) (mem_filter.mpr ⟨mem_univ _,fun i => inside (p i)⟩)
  exact ⟨e,eq,covered (col e) a (by intro i; simp [List.getD])⟩

public theorem sixEstimate (checks : catalog.all ok = true) : SixEstimate factor := by
  intro C h T ht
  obtain ⟨e,rfl,m,hm,a⟩ := representative C h T ht
  rw [totalEq a,chargeEq a]
  exact of_decide_eq_true (List.all_eq_true.mp checks m hm)

public theorem upper (checks : catalog.all ok = true) :
    LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 4 31 :=
  upperOfChecks factor Links.linkEstimate31 (sixEstimate checks)

end LeapsInBounds.Proofs.ThreeColorFlag.Six
