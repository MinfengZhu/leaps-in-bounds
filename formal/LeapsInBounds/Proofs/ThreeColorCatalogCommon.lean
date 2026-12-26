module
public import LeapsInBounds.Proofs.ThreeColorStarCut
public import LeapsInBounds.Proofs.ThreeColorCatalog13Sat
import all LeapsInBounds.Proofs.ThreeColorStarCut

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open Catalog13Sat
def translateLabel (c : Fin 3) (k : ℕ) (u : Fin 3) := rot c (tint k u.val)

lemma trInj (c : Fin 3) (k : ℕ) : Function.Injective (translateLabel c k) := by
  have small (u : Fin 3) : tint k u.val < 3 := by
    simp only [tint,beq_iff_eq]
    split_ifs <;> omega
  have inject : ∀ c a b : Fin 3, rot c a.val = rot c b.val → a = b := by decide
  intro a b eq
  have e : tint k a.val = tint k b.val :=
    congrArg Fin.val (inject c ⟨_,small a⟩ ⟨_,small b⟩ eq)
  simp only [tint,beq_iff_eq] at e
  split_ifs at e <;> omega

public def codedColor {n : ℕ} (matrix : ℕ → ℕ → ℕ) (i j : Fin n) : Fin 3 :=
  ⟨matrix i.val j.val % 3, Nat.mod_lt _ (by decide)⟩

public def Represents {n : ℕ} (matrix : ℕ → ℕ → ℕ) (F : Fin n → Fin n → Fin 3) : Prop :=
  ∃ (e : Fin n ↪ Fin n) (σ : Fin 3 ↪ Fin 3), ∀ i j, i ≠ j →
    F (e i) (e j) = σ (codedColor matrix i j)

lemma matchCatalog {n : ℕ} {F : Fin n → Fin n → Fin 3}
    (c : Fin 3) (template : ℕ → ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (bounded : ∀ p i, label p i < n)
    (facts : (∀ i : Fin n, template i.val i.val = 3) ∧
      ∀ i j : Fin n, i ≠ j → template i.val j.val < 3 ∧
        template i.val j.val = template j.val i.val)
    (sy : ∀ i j, F i j = F j i) (f : ℕ → Fin n)
    (inj : ∀ i j, i < j → j < n → f i ≠ f j) (p k : ℕ)
    (all : ∀ i j, i < j → j < n →
      let t := tint k (template (label p i) (label p j))
      t < 3 ∧ F (f i) (f j) = rot c t) : Represents template F := by
  let l (i : Fin n) : Fin n := ⟨label p i.val,bounded _ _⟩
  have ordered (i j : Fin n) (h : i < j) :
      l i ≠ l j ∧ F (f i.val) (f j.val) = translateLabel c k (codedColor template (l i) (l j)) := by
    have r := all i.val j.val h j.isLt
    change tint k (template (l i).val (l j).val) < 3 ∧
      F (f i.val) (f j.val) = rot c (tint k (template (l i).val (l j).val)) at r
    have ne : l i ≠ l j := by
      intro e
      rw [e,facts.1] at r
      exact absurd r.1 (by simp [tint])
    refine ⟨ne,?_⟩
    simp only [translateLabel,codedColor,Nat.mod_eq_of_lt (facts.2 _ _ ne).1]
    exact r.2
  have li : Function.Injective l := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact ((ordered i j h).1 e).elim
    · exact h
    exact ((ordered j i h).1 e.symm).elim
  let q := Equiv.ofBijective l ⟨li,Finite.surjective_of_injective li⟩
  have fi : Function.Injective (fun i : Fin n => f i.val) := by
    intro i j h
    rcases lt_trichotomy i j with u|u|u
    · exact (inj _ _ u j.isLt h).elim
    · exact u
    exact (inj _ _ u i.isLt h.symm).elim
  refine ⟨⟨_,fi.comp q.symm.injective⟩,⟨_,trInj c k⟩,?_⟩
  intro i j ne
  obtain ⟨u,rfl⟩ := q.surjective i
  obtain ⟨v,rfl⟩ := q.surjective j
  change F (f (q.symm (q u)).val) (f (q.symm (q v)).val) =
    translateLabel c k (codedColor template (q u) (q v))
  rw [q.symm_apply_apply,q.symm_apply_apply]
  rcases lt_or_gt_of_ne (fun e => ne (congrArg q e)) with h|h
  · exact (ordered u v h).2
  rw [sy]
  have e : codedColor template (q u) (q v) = codedColor template (q v) (q u) := by
    simp only [codedColor,(facts.2 _ _ ne).2]
  rw [e]
  exact (ordered v u h).2

lemma refuteNeg {Var : Type} {V : Var → Prop} (g : ℕ × ℕ → Var) (l : List (ℕ × ℕ))
    (no : (∀ t ∈ l, V (g t)) → False) :
    SatKernel.Refutes V (l.map fun t => (false,g t)) := by
  induction l with
  | nil => exact no (by simp)
  | cons x xs ih =>
    change V (g x) → SatKernel.Refutes V (xs.map fun t => (false,g t))
    intro hx
    apply ih
    intro a
    apply no
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact hx
    exact a y h

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
