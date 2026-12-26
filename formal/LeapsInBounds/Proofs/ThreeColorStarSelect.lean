module
public import LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorStarCut
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

/-! For a four-point arm the two colors are either paths or a matching
and its complementary cycle. In the latter case the matching has no
vertex incident with two edges. -/
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks Finset
variable {n : ℕ} {F : Fin n → Fin n → Fin 3} {x : Fin n}
  {d m : Fin 3 → ℕ} {p : Fin 3 → ℕ → Fin n}

def ForkFree (F : Fin n → Fin n → Fin 3) (x : Fin n) (c b : Fin 3) : Prop :=
  ∀ u ∈ part F x c, ∀ v ∈ part F x c, ∀ w ∈ part F x c,
    u ≠ v → u ≠ w → v ≠ w → F u v = b → F u w ≠ b

public def PathArms (d m : Fin 3 → ℕ) : Prop :=
  ∀ i, d i = 4 → m i = 33622278

lemma Star30.card (s : Star30 F x d m p) (i) : #(part F x i) = d i := by
  have l (c) : d c ≤ #(part F x c) := by
    let e : Fin (d c) ↪ Fin n := ⟨fun u => p c u.val, fun a b h =>
      Fin.ext (by by_contra ne; exact s.inj c _ _ a.isLt b.isLt ne h)⟩
    have sub : univ.map e ⊆ part F x c := by
      intro u hu
      obtain ⟨a,_,rfl⟩ := mem_map.mp hu
      have r := s.spoke c a.val a.isLt
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨r.1.symm,mem_univ _⟩,r.2⟩
    simpa using card_le_card sub
  have eq := s.sizes
  have v := sumParts F x
  have u := l 0
  have w := l 1
  have z := l 2
  have split3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases split3 i with rfl|rfl|rfl <;> omega

lemma Star30.onto (s : Star30 F x d m p) {c y} (hy : y ∈ part F x c) :
    ∃ u : Fin (d c), p c u.val = y := by
  let e : Fin (d c) ↪ Fin n := ⟨fun u => p c u.val, fun a b h =>
    Fin.ext (by by_contra ne; exact s.inj c _ _ a.isLt b.isLt ne h)⟩
  have sub : univ.map e ⊆ part F x c := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := mem_map.mp hu
    have r := s.spoke c a.val a.isLt
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨r.1.symm,mem_univ _⟩,r.2⟩
  rw [← eq_of_subset_of_card_le sub (by simp [s.card])] at hy
  obtain ⟨u,_,r⟩ := mem_map.mp hy
  exact ⟨u,r⟩

def other4 (i : Fin 3) (a : ℕ) : Fin 3 :=
  if a = 67633410 then nextColor i else nextColor (nextColor i)

def edge4 (i : Fin 3) (a : ℕ) (u v : Fin 4) :=
  if bit a u v then nextColor i else nextColor (nextColor i)

lemma matching4 (i : Fin 3) (a : ℕ) (ha : a ∈ masks4) (bad : a ≠ 33622278) :
    i ≠ other4 i a ∧ ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w →
      edge4 i a u v = other4 i a → edge4 i a u w ≠ other4 i a := by
  have t : ∀ j : Fin 3, ∀ b ∈ masks4, b ≠ 33622278 →
      j ≠ other4 j b ∧ ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w →
        edge4 j b u v = other4 j b → edge4 j b u w ≠ other4 j b := by decide +kernel
  exact t i a ha bad

lemma Star30.fork (s : Star30 F x d m p) (h : ¬PathArms d m) :
    ∃ i b, i ≠ b ∧ ForkFree F x i b := by
  unfold PathArms at h
  push Not at h
  obtain ⟨i,di,mi⟩ := h
  have mem := s.mask i
  rw [di] at mem
  obtain ⟨ne,mat⟩ := matching4 i (m i) mem mi
  refine ⟨i,_,ne,?_⟩
  intro a ha b hb c hc ab ac bc
  obtain ⟨u,rfl⟩ := s.onto ha
  obtain ⟨v,rfl⟩ := s.onto hb
  obtain ⟨w,rfl⟩ := s.onto hc
  have uv : u.val ≠ v.val := fun eq => ab (congrArg (p i) eq)
  have uw : u.val ≠ w.val := fun eq => ac (congrArg (p i) eq)
  have vw : v.val ≠ w.val := fun eq => bc (congrArg (p i) eq)
  rw [s.inside i _ _ u.isLt v.isLt uv,s.inside i _ _ u.isLt w.isLt uw]
  exact mat (Fin.cast di u) (Fin.cast di v) (Fin.cast di w)
    (fun e => uv (congrArg (fun t : Fin 4 => t.val) e)) (fun e => uw (congrArg (fun t : Fin 4 => t.val) e))
    (fun e => vw (congrArg (fun t : Fin 4 => t.val) e))

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
