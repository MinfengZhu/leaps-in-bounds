module
public import LeapsInBounds.Proofs.ThreeColor30
import all LeapsInBounds.Proofs.ThreeColor30
import Mathlib.Data.Fintype.EquivFin

/-!
Delete the center and number the vertices in each color neighborhood
separately. The remaining graph must avoid the original cliques. In
addition, each block avoids the clique that would close through the center.
-/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open ThreeColorRamsey

public abbrev Blocks30 (d : Fin 3 → ℕ) := (i : Fin 3) × Fin (d i)

public def NoGlue30 (d : Fin 3 → ℕ) : Prop :=
  ∀ F : Blocks30 d → Blocks30 d → Fin 3, (∀ a b, F a b = F b a) →
  ∃ (i : Fin 3) (U : Finset (Blocks30 d)),
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → F a b = i) ∧
    (#U = (if i = 2 then 4 else 3) ∨
      (#U = (if i = 2 then 3 else 2) ∧ ∀ a ∈ U, a.1 = i))

lemma closeGlueWith (C : Fin 30 → Fin 30 → Fin 3) (x : Fin 30)
    {d : Fin 3 → ℕ} (sz : ∀ i, #(nbr30 C i x) = d i) (h : ∀ F : Blocks30 d → Blocks30 d → Fin 3,
      (∀ a b, F a b = F b a) →
      (∃ e : Fin (d 2) ↪ Fin 30, (∀ i, e i ∈ nbr30 C 2 x) ∧
        ∀ i j, F ⟨2,i⟩ ⟨2,j⟩ = C (min (e i) (e j)) (max (e i) (e j))) →
  ∃ (i : Fin 3) (U : Finset (Blocks30 d)),
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → F a b = i) ∧
    (#U = (if i = 2 then 4 else 3) ∨
      (#U = (if i = 2 then 3 else 2) ∧ ∀ a ∈ U, a.1 = i))) :
    HasMonoClique 30 C 0 3 ∨ HasMonoClique 30 C 1 3 ∨ HasMonoClique 30 C 2 4 := by
  let f : Blocks30 d → Fin 30 := fun a => ((Finset.equivFinOfCardEq (sz a.1)).symm a.2).val
  have mem (a : Blocks30 d) : x ≠ f a ∧ C (min x (f a)) (max x (f a)) = a.1 :=
    (mem_filter.mp ((Finset.equivFinOfCardEq (sz a.1)).symm a.2).property).2
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have e : i = j := (mem ⟨i,a⟩).2.symm.trans (by rw [eq]; exact (mem ⟨j,b⟩).2)
    subst j
    have u : a = b := (Finset.equivFinOfCardEq (sz i)).symm.injective (Subtype.ext eq)
    subst b
    rfl
  let e : Blocks30 d ↪ Fin 30 := ⟨f,inj⟩
  let F := fun a b => C (min (f a) (f b)) (max (f a) (f b))
  let green : Fin (d 2) ↪ Fin 30 :=
    ⟨fun i => f ⟨2,i⟩, fun _ _ eq => eq_of_heq (Sigma.mk.inj (inj eq)).2⟩
  obtain ⟨i,U,cl,size⟩ := h F (by intro a b; unfold F; rw [min_comm,max_comm])
    ⟨green,fun i => mem_filter.mpr ⟨mem_univ _,mem ⟨2,i⟩⟩,fun _ _ => rfl⟩
  have edge {a b} (ha : a ∈ U.map e) (hb : b ∈ U.map e) (ne : a ≠ b) :
      C (min a b) (max a b) = i := by
    obtain ⟨a,haU,rfl⟩ := mem_map.mp ha
    obtain ⟨b,hbU,rfl⟩ := mem_map.mp hb
    exact cl a haU b hbU (fun t => ne (congrArg e t))
  have out : HasMonoClique 30 C i (if i = 2 then 4 else 3) := by
    rcases size with s|⟨s,u⟩
    · refine ⟨U.map e,by rw [card_map,s],?_⟩
      intro a ha b hb lt
      simpa only [min_eq_left lt.le,max_eq_right lt.le] using edge ha hb lt.ne
    have xm : x ∉ U.map e := by
      intro hx
      obtain ⟨a,_,a'⟩ := mem_map.mp hx
      exact (mem a).1 a'.symm
    have cross {a} (ha : a ∈ U.map e) : C (min x a) (max x a) = i := by
      obtain ⟨a,haU,rfl⟩ := mem_map.mp ha
      exact (mem a).2.trans (u a haU)
    refine ⟨insert x (U.map e),?_,?_⟩
    · rw [card_insert_of_notMem xm,card_map,s]
      split <;> rfl
    intro a ha b hb lt
    have z : C (min a b) (max a b) = i := by
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (lt.ne rfl).elim
      · exact cross hb
      · rw [min_comm,max_comm]; exact cross ha
      · exact edge ha hb lt.ne
    simpa only [min_eq_left lt.le,max_eq_right lt.le] using z
  have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases i with rfl|rfl|rfl
  · exact .inl out
  · exact .inr (.inl out)
  · exact .inr (.inr out)

lemma closeGlue30 (C : Fin 30 → Fin 30 → Fin 3) (x : Fin 30)
    {d : Fin 3 → ℕ} (sz : ∀ i, #(nbr30 C i x) = d i) (h : NoGlue30 d) :
    HasMonoClique 30 C 0 3 ∨ HasMonoClique 30 C 1 3 ∨ HasMonoClique 30 C 2 4 := by
  exact closeGlueWith C x sz (fun F sy _ => h F sy)

public def blockSizes (r b g : ℕ) (i : Fin 3) := if i = 0 then r else if i = 1 then b else g

/-- Numbering the three neighborhoods leaves only three block sizes. -/
public theorem upperOfGlue30
    (a : NoGlue30 (blockSizes 8 8 13))
    (b : NoGlue30 (blockSizes 7 8 14))
    (c : NoGlue30 (blockSizes 8 7 14)) : UpperBound 3 3 4 30 := by
  apply restrictedReduction30.mpr
  intro C h
  obtain ⟨_,_,x,hx⟩ := h
  dsimp only at hx
  have lift (r s t) (e : #(nbr30 C 0 x) = r) (f : #(nbr30 C 1 x) = s)
      (g : #(nbr30 C 2 x) = t) (ng : NoGlue30 (blockSizes r s t)) :=
    closeGlue30 C x (d := blockSizes r s t) (by
      intro i
      have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases i with rfl|rfl|rfl
      · exact e
      · exact f
      · exact g) ng
  rcases hx with ⟨g,e,f,_⟩ | ⟨g,⟨e,f⟩|⟨e,f⟩,_⟩
  · exact lift _ _ _ e f g a
  · exact lift _ _ _ e f g b
  · exact lift _ _ _ e f g c

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
