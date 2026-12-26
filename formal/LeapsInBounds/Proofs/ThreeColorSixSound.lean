module
public import LeapsInBounds.Proofs.ThreeColorSixTrace
import all LeapsInBounds.Proofs.ThreeColorSixData
import all LeapsInBounds.Proofs.ThreeColorSixTrace
import all LeapsInBounds.Proofs.ThreeColorSixEval
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six

public structure Minimal (g : Graph) : Prop where
  sy : ∀ x y, g x y = g y x
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (g x y).val < 2 →
    g x y = g x z → g x y = g y z → False
  quad : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    g x y = 2 → g x z = 2 → g x w = 2 → g y z = 2 → g y w = 2 → g z w = 2 → False
  least : ∀ p : X → X, Function.Injective p → word g ≤ word (fun i j => g (p i) (p j))

public def Matches (g : Graph) (l : List ℕ) : Prop :=
  ∀ i, l.getD i 3 < 3 → digit g i = l.getD i 3

public def Good (l : List ℕ) := ∀ g : Graph, Minimal g → Matches g l →
  ∃ m ∈ catalog, ∀ x y, x ≠ y → g x y = color m x y

variable {g : Graph} {l : List ℕ}

lemma extend (h : Matches g l) : Matches g (l ++ [digit g l.length]) := by
  intro i
  by_cases lt : i < l.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using h i
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
  by_cases eq : i = l.length
  · subst i; simp
  rw [List.getElem?_eq_none (by simp; omega)]
  simp

public theorem merge {l : List ℕ} (r : Good (l ++ [0])) (b : Good (l ++ [1]))
    (d : Good (l ++ [2])) : Good l := by
  intro g h s
  have e := extend s
  have lt : digit g l.length < 3 := Fin.isLt _
  rcases (show digit g l.length = 0 ∨ digit g l.length = 1 ∨ digit g l.length = 2 by omega) with t|t|t
  · rw [t] at e; exact r g h e
  · rw [t] at e; exact b g h e
  rw [t] at e; exact d g h e

lemma positions : ∀ x y : X, x ≠ y → ix x y < 15 ∧
    (ends (ix x y) = (x,y) ∨ ends (ix x y) = (y,x)) := by decide +kernel

lemma edgeDigit (sy : ∀ x y, g x y = g y x) {x y : X} (ne : x ≠ y) :
    digit g (ix x y) = (g x y).val := by
  unfold digit
  rcases (positions x y ne).2 with h|h
  · rw [h]
  rw [h]; exact congrArg Fin.val (sy _ _)

lemma edge (a : Minimal g) (s : Matches g l) {x y : X} (ne : x ≠ y)
    (lt : atEdge l x y < 3) : (g x y).val = atEdge l x y :=
  (edgeDigit a.sy ne).symm.trans (s _ lt)

lemma picked {α : Type} (L : List α) (i : ℕ) (d : α) (h : i < L.length) :
    L.getD i d ∈ L := by simp [List.getD,h]

lemma keep {b i : ℕ} (hb : b < blocks.length) (hi : i < (blocks.getD b []).length)
    (eq : l = word (color (lookup b i))) (sy : ∀ x y, color (lookup b i) x y = color (lookup b i) y x) :
    Good l := by
  intro g a s
  refine ⟨lookup b i,List.mem_flatten.mpr ⟨_,picked _ _ _ hb,picked _ _ _ hi⟩,?_⟩
  intro x y ne
  apply Fin.ext
  rw [← edgeDigit a.sy ne,← edgeDigit sy ne]
  have h := (positions x y ne).1
  have w : l.getD (ix x y) 3 = digit (color (lookup b i)) (ix x y) := by
    simp [eq,word,List.getD,h]
  exact (s _ (w.trans_lt (Fin.isLt _))).trans w

lemma perm {p i : ℕ} (inj : ∀ x y, move p x = move p y → x = y)
    (hi : i < 15) (lt : l.getD i 3 < 3) (less : permEdge l p i < l.getD i 3)
    (prev : ∀ j < i, l.getD j 3 < 3 ∧ permEdge l p j = l.getD j 3) : Good l := by
  intro g a s
  let f := fun x y => g (move p x) (move p y)
  have q (j : ℕ) (hj : j < 15) (h : permEdge l p j < 3) : digit f j = permEdge l p j := by
    have nd : ∀ j : Fin 15, (ends j.val).1 ≠ (ends j.val).2 := by decide
    exact edge a s (fun e => nd ⟨j,hj⟩ (inj _ _ e)) h
  apply False.elim
  apply (not_lt.mpr (a.least (move p) (fun _ _ => inj _ _)))
  refine List.lt_iff_exists.mpr (.inr ⟨i,by simp [word,hi],by simp [word,hi],?_,?_⟩)
  · intro j hj
    obtain ⟨u,v⟩ := prev j hj
    simp only [word,List.getElem_map,List.getElem_range]
    exact (q j (by omega) (v.trans_lt u)).trans (v.trans (s _ u).symm)
  simp only [word,List.getElem_map,List.getElem_range]
  exact (q i hi (by omega)).trans_lt (less.trans_eq (s _ lt).symm)

public theorem sound (t : Trace) (l : List ℕ) (h : test t l = true) : Good l := by
  induction t generalizing l with
  | branch r b d hr hb hd =>
    simp only [test,Bool.and_eq_true] at h
    exact merge (hr _ h.1.1) (hb _ h.1.2) (hd _ h.2)
  | keep b i =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact keep h.1.1.1 h.1.1.2 h.1.2 h.2
  | perm p i =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
    exact perm h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  | tri x y z =>
    simp only [test,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨xy,xz⟩,yz⟩,u⟩,v⟩,w⟩ := h
    intro g a s
    have r := edge a s xy (by omega)
    exact (a.tri x y z xy xz yz (by omega)
      (Fin.ext (r.trans (v.trans (edge a s xz (by omega)).symm)))
      (Fin.ext (r.trans (w.trans (edge a s yz (by omega)).symm)))).elim
  | quad x y z w =>
    simp only [test,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨xy,xz⟩,xw⟩,yz⟩,yw⟩,zw⟩,p⟩,q⟩,r⟩,u⟩,v⟩,t⟩ := h
    intro g a s
    have green {x y : X} (ne : x ≠ y) (e : atEdge l x y = 2) : g x y = 2 :=
      Fin.ext ((edge a s ne (by omega)).trans e)
    exact (a.quad x y z w xy xz xw yz yw zw (green xy p) (green xz q) (green xw r)
      (green yz u) (green yw v) (green zw t)).elim
end LeapsInBounds.Proofs.ThreeColorFlag.Six
