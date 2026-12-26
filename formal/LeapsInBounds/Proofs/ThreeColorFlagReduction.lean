module
import all LeapsInBounds.Proofs.ThreeColorLeanBase31
public import LeapsInBounds.Proofs.ThreeColorFlagEdges
import all LeapsInBounds.Proofs.ThreeColorFlag31

public import LeapsInBounds.Proofs.ThreeColor31Shape
import all LeapsInBounds.Proofs.ThreeColor31Shape
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag
open ThreeColorRamseyRecurrence ThreeColorRamsey

lemma cliqueOf {C : Coloring} {i : Fin 3} {U : Finset V}
    (h : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → edgeColor C a b = i) :
    HasMonoClique 31 C i #U := by
  refine ⟨U,rfl,fun a ha b hb lt => ?_⟩
  have r := h a ha b hb lt.ne
  unfold edgeColor at r
  rwa [min_eq_left lt.le,max_eq_right lt.le] at r

lemma noTriangle (C : Coloring) (h : Avoids31 C) (w : V) :
    ∀ x ∈ nbr31 C 2 w, ∀ y ∈ nbr31 C 2 w, ∀ z ∈ nbr31 C 2 w,
    x ≠ y → x ≠ z → y ≠ z →
    edgeColor C x y = edgeColor C x z → edgeColor C x y ≠ edgeColor C y z := by
  intro x hx y hy z hz xy xz yz e f
  have symm (a b : V) : edgeColor C a b = edgeColor C b a := by
    unfold edgeColor
    rw [min_comm,max_comm]
  let U : Finset V := {x,y,z}
  have sz : #U = 3 := by simp [U,xy,xz,yz]
  have tri : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → edgeColor C a b = edgeColor C x y := by
    simp only [U,mem_insert,mem_singleton]
    rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | rfl | exact e.symm | exact f.symm |
      exact symm _ _ | exact (symm _ _).trans e.symm | exact (symm _ _).trans f.symm
  have bad := cliqueOf tri
  rw [sz] at bad
  have cs : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases cs (edgeColor C x y) with q|q|q
  · rw [q] at bad
    exact h.1 bad
  · rw [q] at bad
    exact h.2.1 bad
  have sub : U ⊆ nbr31 C 2 w := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have ws (a) (ha : a ∈ U) : w ≠ a ∧ edgeColor C w a = 2 := (mem_filter.mp (sub ha)).2
  have cl : ∀ a ∈ insert w U, ∀ b ∈ insert w U, a ≠ b → edgeColor C a b = 2 := by
    simp only [mem_insert]
    rintro a (rfl|ha) b (rfl|hb) ne
    · exact (ne rfl).elim
    · exact (ws _ hb).2
    · exact (symm _ _).trans (ws _ ha).2
    · exact (tri _ ha _ hb ne).trans q
  have out := cliqueOf cl
  rw [card_insert_of_notMem (fun i => (ws _ i).1 rfl),sz] at out
  exact h.2.2 out

/-- No edge inequality is assumed here. It is supplied by edgeBound31. -/
public theorem fromLocalEstimates {ι : Type} (I : Finset ι) (A : ι → Finset V)
    (v : Coloring → ι → V → ℤ)
    (roots : ∀ i ∈ I, #(A i) = 4)
    (links : LinkEstimate)
    (cells : ∀ C, Avoids31 C → ∀ T : Finset V, #T = 6 →
      -9000000000000 + (∑ i ∈ I, onSix univ (A i) (v C i) T) ≤
        (charges C (greenShape C) (tablePattern weight31 C)).six univ T) :
    UpperBound 3 3 4 31 := by
  refine assemble31 I A v greenShape (tablePattern weight31) roots ?_ edgeBound31 cells
  intro C h x
  obtain ⟨_,_,lo,hi,_⟩ := goodDegrees C h.1 h.2.1 h.2.2 x
  exact links C _ lo hi (noTriangle C h x)

end LeapsInBounds.Proofs.ThreeColorFlag
