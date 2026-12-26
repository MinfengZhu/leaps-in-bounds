module
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-! A kernel-checked classification of the two-colorings of seven or eight vertices
with neither a triangle in the first color nor a four-clique in the second.
Choose the lexicographically greatest labeling, then certify the search
tree by monochromatic cliques and improvements of partial labelings. -/
namespace LeapsInBounds.Proofs.SmallLinks
variable {n l : ℕ}
public def bit (m : ℕ) (i j : Fin n) := m.testBit (8*i.val+j.val)
def put (m : ℕ) (i j : Fin n) := m ||| 2^(8*i.val+j.val) ||| 2^(8*j.val+i.val)

structure Scheme (n l : ℕ) where
  masks : List ℕ
  total : ℕ
  edges : List (Fin n × Fin n)
  perm : Fin l → Fin n → Fin n

def value (g : (Fin n → Fin n → Bool)) : List (Fin n × Fin n) → ℕ
  | [] => 0
  | (i,j)::es => (if g i j then 2^es.length else 0) + value g es

lemma mono {g h : (Fin n → Fin n → Bool)} (le : ∀ i j, g i j = true → h i j = true)
    (es : List (Fin n × Fin n)) : value g es ≤ value h es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    simp only [value]
    apply Nat.add_le_add _ ih
    split
    · next e => simp [le i j e]
    · exact Nat.zero_le _

public structure Valid (g : Fin n → Fin n → Bool) : Prop where
  symm : ∀ i j, g i j = g j i
  tri : ∀ i j k, i < j → j < k → g i j → g i k → g j k → False
  four : ∀ i j k l, i < j → j < k → k < l →
    g i j = false → g i k = false → g i l = false →
    g j k = false → g j l = false → g k l = false → False

public def Short (g : Fin n → Fin n → Bool) : Prop :=
  ∀ i j k, i < j → j < k → g i j = false → g i k = false → g j k = false → False

inductive Tree (n l : ℕ) where
  | tri (i j k : Fin n)
  | anti (i j k : Fin n)
  | four (i j k l : Fin n)
  | improve (k : Fin l)
  | accept
  | split (i j : Fin n) (y z : Tree n l)

def check (d : Scheme n l) : Tree n l → ℕ → ℕ → Bool
  | .tri i j k,a,_ => i < j && j < k && bit a i j && bit a i k && bit a j k
  | .anti i j k,_,b => n ≤ 6 && i < j && j < k && bit b i j && bit b i k && bit b j k
  | .four i j k l,_,b => i < j && j < k && k < l && bit b i j && bit b i k &&
      bit b i l && bit b j k && bit b j l && bit b k l
  | .improve k,a,b =>
    decide (value (fun i j => !bit b i j) d.edges <
      value (fun i j => bit a (d.perm k i) (d.perm k j)) d.edges)
  | .accept,a,b => decide (a ∈ d.masks ∧ a ||| b = d.total)
  | .split i j y z,a,b => check d y (put a i j) b && check d z a (put b i j)

set_option maxRecDepth 10000
set_option maxHeartbeats 0
def Fits (g : (Fin n → Fin n → Bool)) (a : ℕ) (c : Bool) :=
  ∀ i j, bit a i j = true → g i j = c

lemma extend (hn : n ≤ 8) {g : (Fin n → Fin n → Bool)} (h : Valid g) {a : ℕ} {c : Bool} (ha : Fits g a c)
    (i j : Fin n) (e : g i j = c) : Fits g (put a i j) c := by
  intro x y r
  simp only [bit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with (r|r)|r
  · exact ha x y r
  · have u : x = i := by omega
    have v : y = j := by omega
    exact u.symm ▸ v.symm ▸ e
  · have u : x = j := by omega
    have v : y = i := by omega
    subst x y
    exact (h.symm j i).trans e

lemma sound (hn : n ≤ 8) (d : Scheme n l) (cov : ∀ x y : Fin n, x ≠ y → bit d.total x y = true) {g : (Fin n → Fin n → Bool)} (h : Valid g)
    (short : n ≤ 6 → Short g)
    (best : ∀ k, value (fun i j => g (d.perm k i) (d.perm k j)) d.edges ≤ value g d.edges)
    (t : Tree n l) (a b : ℕ) (ha : Fits g a true) (hb : Fits g b false)
    (ok : check d t a b = true) :
    ∃ m ∈ d.masks, ∀ i j, i ≠ j → g i j = bit m i j := by
  induction t generalizing a b with
  | tri i j k =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨ij,jk⟩,u⟩,v⟩,w⟩ := ok
    exact (h.tri i j k ij jk (ha _ _ u) (ha _ _ v) (ha _ _ w)).elim
  | anti i j k =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨sm,ij⟩,jk⟩,u⟩,v⟩,w⟩ := ok
    exact (short sm i j k ij jk (hb _ _ u) (hb _ _ v) (hb _ _ w)).elim
  | four i j k l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ij,jk⟩,kl⟩,r⟩,s⟩,u⟩,v⟩,w⟩,z⟩ := ok
    exact (h.four i j k l ij jk kl (hb _ _ r) (hb _ _ s) (hb _ _ u)
      (hb _ _ v) (hb _ _ w) (hb _ _ z)).elim
  | improve k =>
    simp only [check,decide_eq_true_eq] at ok
    have up : value g d.edges ≤ value (fun i j => !bit b i j) d.edges := by
      apply mono
      intro i j e
      cases t : bit b i j with
      | false => rfl
      | true => exact (by simp [hb i j t] at e)
    have lo : value (fun i j => bit a (d.perm k i) (d.perm k j)) d.edges ≤
        value (fun i j => g (d.perm k i) (d.perm k j)) d.edges :=
      mono (fun i j => ha _ _) _
    exact (not_lt_of_ge (lo.trans ((best k).trans up)) ok).elim
  | accept =>
    simp only [check,decide_eq_true_eq] at ok
    refine ⟨a,ok.1,?_⟩
    intro i j ne
    have cover := cov
    have e := cover i j ne
    rw [← ok.2] at e
    unfold bit at e
    rw [Nat.testBit_or] at e
    change (bit a i j || bit b i j) = true at e
    cases r : bit a i j with
    | true => exact ha i j r
    | false => exact hb i j (by simpa [r] using e)
  | split i j y n yes no =>
    simp only [check,Bool.and_eq_true] at ok
    cases e : g i j with
    | false => exact no a _ ha (extend hn h hb i j e) ok.2
    | true => exact yes _ b (extend hn h ha i j e) hb ok.1

open Finset in
theorem classify (hn : n ≤ 8) (d : Scheme n l) (cert : Tree n l) (checked : check d cert 0 0 = true)
    (permInj : ∀ k, Function.Injective (d.perm k))
    (cov : ∀ x y : Fin n, x ≠ y → bit d.total x y = true) (g : Fin n → Fin n → Bool)
    (h : ∀ p : Fin n → Fin n, Function.Injective p → Valid (fun i j => g (p i) (p j)))
    (hs : ∀ p : Fin n → Fin n, Function.Injective p → n ≤ 6 → Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      ∃ m ∈ d.masks, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  classical
  let S := (univ : Finset (Fin n → Fin n)).filter Function.Injective
  have ne : S.Nonempty := ⟨id,mem_filter.mpr ⟨mem_univ _,Function.injective_id⟩⟩
  obtain ⟨p,hp,best⟩ := exists_max_image S
    (fun p => value (fun i j => g (p i) (p j)) d.edges) ne
  have inj := (mem_filter.mp hp).2
  refine ⟨p,inj,sound hn d cov (h p inj) (hs p inj) ?_ cert 0 0 ?_ ?_ checked⟩
  · exact fun k => best (p ∘ d.perm k) (mem_filter.mpr ⟨mem_univ _,inj.comp (permInj k)⟩)
  all_goals intro i j e; simp [bit] at e


/-- The off-diagonal entries of the adjacency matrix occupy bits 8i+j. -/
public def masks2 : List ℕ := [258, 0]
def data2 : Scheme 2 1 where
  masks := masks2
  total := 258
  edges := [(0, 1)]
  perm k i := ⟨([8].getD k.val 0 / 8^i.val) % 8 % 2, Nat.mod_lt _ (by decide)⟩
def cert2 : Tree 2 1 := (.split 0 1
.accept .accept)
theorem checked2 : check data2 cert2 0 0 = true := by decide +kernel

theorem short2 (g : Fin 2 → Fin 2 → Bool)
    (h : ∀ p : Fin 2 → Fin 2, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin 2 → Fin 2), Function.Injective p ∧
      ∃ m ∈ masks2, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  apply classify (by decide) data2 cert2 checked2 _ _ g
    (fun p hp => (h p hp).1) (fun p hp _ => (h p hp).2)
  · have inj : ∀ k, ∀ i j, data2.perm k i = data2.perm k j → i = j := by decide +kernel
    exact fun k _ _ => inj k _ _
  · decide +kernel

public def masks3 : List ℕ := [65798, 258]
def data3 : Scheme 3 3 where
  masks := masks3
  total := 197894
  edges := [(0, 1), (0, 2), (1, 2)]
  perm k i := ⟨([136, 129, 80].getD k.val 0 / 8^i.val) % 8 % 3, Nat.mod_lt _ (by decide)⟩
def cert3 : Tree 3 3 := (.split 0 1
(.split 0 2
(.split 1 2
(.tri 0 1 2) .accept) (.split 1 2
(.improve 1) .accept)) (.split 0 2
(.improve 2) (.split 1 2
(.improve 1) (.anti 0 1 2))))
theorem checked3 : check data3 cert3 0 0 = true := by decide +kernel

theorem short3 (g : Fin 3 → Fin 3 → Bool)
    (h : ∀ p : Fin 3 → Fin 3, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin 3 → Fin 3), Function.Injective p ∧
      ∃ m ∈ masks3, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  apply classify (by decide) data3 cert3 checked3 _ _ g
    (fun p hp => (h p hp).1) (fun p hp _ => (h p hp).2)
  · have inj : ∀ k, ∀ i j, data3.perm k i = data3.perm k j → i = j := by decide +kernel
    exact fun k _ _ => inj k _ _
  · decide +kernel

public def masks4 : List ℕ := [101255430, 33622278, 67633410]
def data4 : Scheme 4 4 where
  masks := masks4
  total := 118164750
  edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  perm k i := ⟨([1672, 1616, 1224, 1665].getD k.val 0 / 8^i.val) % 8 % 4, Nat.mod_lt _ (by decide)⟩
def cert4 : Tree 4 4 := (.split 0 1
(.split 0 2
(.split 0 3
(.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3)))) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.split 2 3
.accept .accept) (.split 2 3
(.improve 1) (.anti 1 2 3))))) (.split 0 3
(.improve 2) (.split 1 2
(.improve 3) (.split 1 3
(.improve 2) (.split 2 3
.accept (.anti 0 2 3)))))) (.split 0 2
(.improve 1) (.split 0 3
(.improve 2) (.split 1 2
(.improve 3) (.anti 0 1 2)))))
theorem checked4 : check data4 cert4 0 0 = true := by decide +kernel

theorem short4 (g : Fin 4 → Fin 4 → Bool)
    (h : ∀ p : Fin 4 → Fin 4, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin 4 → Fin 4), Function.Injective p ∧
      ∃ m ∈ masks4, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  apply classify (by decide) data4 cert4 checked4 _ _ g
    (fun p hp => (h p hp).1) (fun p hp _ => (h p hp).2)
  · have inj : ∀ k, ∀ i j, data4.perm k i = data4.perm k j → i = j := by decide +kernel
    exact fun k _ _ => inj k _ _
  · decide +kernel

public def masks5 : List ℕ := [51842713862]
def data5 : Scheme 5 7 where
  masks := masks5
  total := 64812162334
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  perm k i := ⟨([18056, 14472, 17601, 18000, 17608, 18049, 16922].getD k.val 0 / 8^i.val) % 8 % 5, Nat.mod_lt _ (by decide)⟩
def cert5 : Tree 5 7 := (.split 0 1
(.split 0 2
(.split 0 3
(.split 0 4
(.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 1 4
(.tri 0 1 4) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3))))) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 1 4
(.split 2 3
(.tri 0 2 3) (.anti 1 2 3)) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3)))))) (.split 0 4
(.improve 1) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.split 1 4
(.improve 2) (.split 2 3
(.split 2 4
(.improve 3) (.anti 1 2 4)) (.split 2 4
(.split 3 4
.accept (.anti 0 3 4)) (.anti 1 2 4)))) (.split 1 4
(.improve 1) (.split 2 3
(.improve 3) (.anti 1 2 3))))))) (.split 0 3
(.improve 4) (.split 0 4
(.improve 1) (.split 1 2
(.improve 5) (.split 1 3
(.improve 4) (.split 1 4
(.improve 1) (.split 2 3
(.split 2 4
(.improve 6) (.anti 0 2 4)) (.anti 0 2 3)))))))) (.split 0 2
(.improve 3) (.split 0 3
(.improve 4) (.split 0 4
(.improve 1) (.split 1 2
(.improve 5) (.anti 0 1 2))))))
theorem checked5 : check data5 cert5 0 0 = true := by decide +kernel

theorem short5 (g : Fin 5 → Fin 5 → Bool)
    (h : ∀ p : Fin 5 → Fin 5, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin 5 → Fin 5), Function.Injective p ∧
      ∃ m ∈ masks5, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  apply classify (by decide) data5 cert5 checked5 _ _ g
    (fun p hp => (h p hp).1) (fun p hp _ => (h p hp).2)
  · have inj : ∀ k, ∀ i j, data5.perm k i = data5.perm k j → i = j := by decide +kernel
    exact fun k _ _ => inj k _ _
  · decide +kernel

public def masks6 : List ℕ := []
def data6 : Scheme 6 9 where
  masks := masks6
  total := 34287650553150
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
  perm k i := ⟨([181896, 153224, 178312, 181441, 181840, 178256, 181448, 181889, 180762].getD k.val 0 / 8^i.val) % 8 % 6, Nat.mod_lt _ (by decide)⟩
def cert6 : Tree 6 9 := (.split 0 1
(.split 0 2
(.split 0 3
(.split 0 4
(.split 0 5
(.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 1 4
(.tri 0 1 4) (.split 1 5
(.tri 0 1 5) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3)))))) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 1 4
(.tri 0 1 4) (.split 1 5
(.split 2 3
(.tri 0 2 3) (.anti 1 2 3)) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3))))))) (.split 0 5
(.improve 1) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.tri 0 1 3) (.split 1 4
(.split 1 5
(.split 2 3
(.tri 0 2 3) (.anti 1 2 3)) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3))) (.split 1 5
(.improve 1) (.split 2 3
(.tri 0 2 3) (.anti 1 2 3)))))))) (.split 0 4
(.improve 2) (.split 0 5
(.improve 1) (.split 1 2
(.tri 0 1 2) (.split 1 3
(.split 1 4
(.improve 3) (.split 1 5
(.improve 1) (.split 2 3
(.split 2 4
(.improve 4) (.anti 1 2 4)) (.split 2 4
(.split 2 5
(.improve 5) (.anti 1 2 5)) (.anti 1 2 4))))) (.split 1 4
(.improve 2) (.split 1 5
(.improve 1) (.split 2 3
(.improve 4) (.anti 1 2 3))))))))) (.split 0 3
(.improve 6) (.split 0 4
(.improve 2) (.split 0 5
(.improve 1) (.split 1 2
(.improve 7) (.split 1 3
(.improve 6) (.split 1 4
(.improve 2) (.split 1 5
(.improve 1) (.split 2 3
(.split 2 4
(.improve 8) (.anti 0 2 4)) (.anti 0 2 3)))))))))) (.split 0 2
(.improve 4) (.split 0 3
(.improve 6) (.split 0 4
(.improve 2) (.split 0 5
(.improve 1) (.split 1 2
(.improve 7) (.anti 0 1 2)))))))
theorem checked6 : check data6 cert6 0 0 = true := by decide +kernel

theorem short6 (g : Fin 6 → Fin 6 → Bool)
    (h : ∀ p : Fin 6 → Fin 6, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin 6 → Fin 6), Function.Injective p ∧
      ∃ m ∈ masks6, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  apply classify (by decide) data6 cert6 checked6 _ _ g
    (fun p hp => (h p hp).1) (fun p hp _ => (h p hp).2)
  · have inj : ∀ k, ∀ i j, data6.perm k i = data6.perm k j → i = j := by decide +kernel
    exact fun k _ _ => inj k _ _
  · decide +kernel

public def twoColorMasks (n : ℕ) : List ℕ :=
  match n with
  | 2 => masks2
  | 3 => masks3
  | 4 => masks4
  | 5 => masks5
  | _ => []

public theorem classifyShort (lo : 2 ≤ n) (hi : n ≤ 6) (g : Fin n → Fin n → Bool)
    (h : ∀ p : Fin n → Fin n, Function.Injective p →
      Valid (fun i j => g (p i) (p j)) ∧ Short (fun i j => g (p i) (p j))) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      ∃ m ∈ twoColorMasks n, ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact short2 g h
  · exact short3 g h
  · exact short4 g h
  · exact short5 g h
  · exact short6 g h

end LeapsInBounds.Proofs.SmallLinks
