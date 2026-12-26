module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorLeanBase31
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlagCount
import all LeapsInBounds.Proofs.ThreeColorFlagFast
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag

public def standard (m : ℕ → ℕ) :=
  grid (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8)

lemma gridCover {c : Fin 3} {a b d e : ℕ} {m : ℕ → ℕ}
    (ha : a ≤ 8) (hb : b ≤ 8) (hd : d ≤ 8) (he : e ≤ 8) (v : valid c a b d e m = true) :
    let l := if c = 2 then 3 else 0
    let r := if c = 2 then 3 else 4
    let u := if c = 2 then 3 else 1
    ∃ i < r, ∃ j < r, ∃ k < u, ∃ t < 9,
      build c a b d e (i+l) (j+l) (k+l) t = standard m := by
  have cs : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cs c with rfl|rfl|rfl
  · simp [valid] at v
    refine ⟨m 1,?_,m 3,?_,0,?_,m 4,?_,?_⟩
    all_goals try simp [build,standard]
    all_goals first | omega | congr 1 <;> omega
  · simp [valid] at v
    refine ⟨m 3,?_,m 1,?_,0,?_,m 0,?_,?_⟩
    all_goals try simp [build,standard]
    all_goals first | omega | congr 1 <;> omega
  · simp [valid] at v
    refine ⟨m 6-3,?_,m 2-3,?_,m 8-3,?_,m 0,?_,?_⟩
    all_goals try simp [build,standard]
    all_goals first | omega | congr 1 <;> omega

public theorem blockSound {c : Fin 3} {a b d e : ℕ} {m : ℕ → ℕ}
    (ha : a ≤ 8) (hb : b ≤ 8) (hd : d ≤ 8) (he : e ≤ 8) (v : valid c a b d e m = true)
    (pass : block c a b d e = true) :
    run c (standard m) + run c (flipGrid m) ≤ 2 * price c + 1047259950390 := by
  obtain ⟨i,hi,j,hj,k,hk,t,ht,eq⟩ := gridCover ha hb hd he v
  unfold block at pass
  dsimp only at pass
  have p := below_ok pass hi
  have q := below_ok p hj
  have r := below_ok q hk
  have h := below_ok r ht
  unfold checkGrid at h
  dsimp only at h
  rw [eq] at h
  have w : valid c a b d e (standard m) = true := by
    simpa [standard,grid,valid] using v
  rw [ite_eq_left w] at h
  have fe : flipGrid (standard m) = flipGrid m := by rfl
  rw [fe] at h
  exact of_decide_eq_true h

lemma evalEq {c : Fin 3} {m n : ℕ → ℕ} (e : ∀ i < 9, m i = n i) :
    evalMatrix weight31 c m = run c n := by
  unfold run evalMatrix
  rw [quickEq]
  have lemmaAux (ts : List ℕ) (h : ∀ i ∈ ts, i < 9) (k s) :
      countEval m key (weight31 c) ts k s = countEval n key (weight31 c) ts k s := by
    induction ts generalizing k s with
    | nil => rfl
    | cons t ts ih =>
      rw [countEval,countEval,e t (h t (by simp))]
      apply sum_congr rfl
      intro j _
      rw [ih (fun i hi => h i (by simp [hi]))]
  exact lemmaAux (List.range 9) (fun _ i => List.mem_range.mp i) 4 0

lemma matIntersect (C : Coloring) (x y : V) (a b : Fin 3) :
    matrix C x y (3*a.val+b.val) = #(ThreeColorRamseyRecurrence.nbr31 C a x ∩
      ThreeColorRamseyRecurrence.nbr31 C b y) := by
  unfold matrix
  congr 1
  ext z
  rw [mem_filter,mem_erase,mem_erase,mem_inter]
  simp only [ThreeColorRamseyRecurrence.nbr31,mem_filter,mem_univ,true_and,and_true,pairTag,edgeColor]
  have h : ∀ a b c d : Fin 3, 3*a.val+b.val = 3*c.val+d.val ↔ a = c ∧ b = d := by decide
  rw [h]
  exact ⟨fun ⟨⟨i,j⟩,l,r⟩ => ⟨⟨j.symm,l⟩,i.symm,r⟩,fun ⟨⟨i,j⟩,l,r⟩ => ⟨⟨l.symm,i.symm⟩,j,r⟩⟩

lemma transpose (C : Coloring) (x y : V) (a b : Fin 3) :
    matrix C x y (3*a.val+b.val) = matrix C y x (3*b.val+a.val) := by
  rw [matIntersect,matIntersect,inter_comm]

lemma flipEval (C : Coloring) (x y : V) (c : Fin 3) :
    evalMatrix weight31 c (matrix C y x) = run c (flipGrid (matrix C x y)) := by
  apply evalEq
  intro i hi
  have cases : ∀ i : Fin 9, ∃ a b : Fin 3, i.val = 3*a.val+b.val := by decide
  obtain ⟨a,b,e⟩ := cases ⟨i,hi⟩
  change i = _ at e
  have u : ∀ a b : Fin 3, ∀ m : ℕ → ℕ, m (3*b.val+a.val) = flipGrid m (3*a.val+b.val) := by
    intro a b m
    have cs : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases cs a with rfl|rfl|rfl <;> rcases cs b with rfl|rfl|rfl <;> rfl
  rw [e,transpose]; exact u a b _

lemma normalEval (m : ℕ → ℕ) (c : Fin 3) :
    evalMatrix weight31 c m = run c (standard m) := by
  apply evalEq
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end LeapsInBounds.Proofs.ThreeColorFlag
