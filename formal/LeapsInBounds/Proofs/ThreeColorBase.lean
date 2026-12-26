module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import all LeapsInBounds.Proofs.Ramsey36
import all LeapsInBounds.Proofs.RamseyRecurrence
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import LeapsInBounds.Statements.ThreeColorRamsey

/-!
# Three-color Ramsey upper bounds

For each vertex, the three neighborhoods cover the remaining vertices.
If equality in the degree sum forces odd regularity on an odd number of
vertices, the handshaking lemma saves one more vertex. We allow overlapping
color classes so that no disjointness hypotheses are needed.
-/

section

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence

open SimpleGraph Finset
open ThreeColorRamsey

variable {V : Type}

def Avoid (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ S, ¬ G.IsNClique r T

def P (r s t n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G H K : SimpleGraph W) (S : Finset W),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y) →
    Avoid G S r → Avoid H S s → Avoid K S t → #S < n

variable {r s t a b c n : ℕ}

theorem P.swap (h : P r s t n) : P s r t n := by
  intro W _ _ G H K S cov g f k
  exact h W H G K S (fun x hx y hy ne => (or_left_comm.mp (cov x hx y hy ne))) f g k

theorem P.last (h : P r s t n) : P r t s n := by
  intro W _ _ G H K S cov g f k
  exact h W G K H S (fun x hx y hy ne => (cov x hx y hy ne).imp_right Or.symm) g k f

theorem base (h : RamseyRecurrence.P s t n) : P 2 s t n := by
  intro W _ _ G H K S cov g f k
  by_contra! hn
  rcases h H S hn with ⟨T, ht, hT⟩ | ⟨T, ht, hT⟩
  · exact f T ht hT
  apply k T ht
  refine ⟨?_, hT.2⟩
  intro x hx y hy ne
  rcases cov x (ht hx) y (ht hy) ne with e | e | e
  · apply False.elim
    exact g _ (insert_subset (ht hx) (singleton_subset_iff.mpr (ht hy)))
      ((isNClique_singleton.mpr rfl : G.IsNClique 1 {y}).insert
        (fun w hw => by rwa [mem_singleton.mp hw]))
  · exact False.elim (((compl_adj H x y).mp (hT.1 hx hy ne)).2 e)
  · exact e

theorem Avoid.sub {G : SimpleGraph V} {S T : Finset V} (h : Avoid G S r)
    (ht : T ⊆ S) : Avoid G T r := fun U hu => h U (hu.trans ht)

theorem Avoid.nbr [DecidableEq V] {G : SimpleGraph V} {S T : Finset V} {v : V}
    (h : Avoid G S (r+1)) (hv : v ∈ S) (ht : T ⊆ S)
    (he : ∀ w ∈ T, G.Adj v w) : Avoid G T r := by
  intro U hu cl
  exact h _ (insert_subset hv (hu.trans ht)) (cl.insert fun w hw => he w (hu hw))

theorem step (ha : P r (s+1) (t+1) a) (hb : P (r+1) s (t+1) b)
    (hc : P (r+1) (s+1) t c) (hn : 0 < n)
    (bound : a+b+c ≤ n+1 ∨ (a+b+c ≤ n+2 ∧ n%2 = 1 ∧ a%2 = 0)) :
    P (r+1) (s+1) (t+1) n := by
  intro W _ _ G H K S cov g f k
  classical
  by_contra! large
  have key : ∀ v ∈ S, #((S.erase v).filter (G.Adj v)) = a - 1 ∧
      #S = n ∧ n%2 = 1 ∧ a%2 = 0 ∧ 0 < a := by
    intro v hv
    let N (L : SimpleGraph W) := (S.erase v).filter (L.Adj v)
    have sub (L) : N L ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    have co (L) : ∀ x ∈ N L, ∀ y ∈ N L, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y :=
      fun x hx y hy => cov x (sub L hx) y (sub L hy)
    have e (L : SimpleGraph W) : ∀ w ∈ N L, L.Adj v w := fun _ hw => (mem_filter.mp hw).2
    have ga := ha W G H K _ (co G) (g.nbr hv (sub G) (e G)) (f.sub (sub G)) (k.sub (sub G))
    have fb := hb W G H K _ (co H) (g.sub (sub H)) (f.nbr hv (sub H) (e H)) (k.sub (sub H))
    have kc := hc W G H K _ (co K) (g.sub (sub K)) (f.sub (sub K)) (k.nbr hv (sub K) (e K))
    have incl : S.erase v ⊆ N G ∪ N H ∪ N K := by
      intro w hw
      simp only [N, mem_union, mem_filter, hw, true_and]
      exact or_assoc.mpr (cov v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
    have total := card_le_card incl
    rw [card_erase_of_mem hv] at total
    have := card_union_le (N G ∪ N H) (N K)
    have h₂ := card_union_le (N G) (N H)
    change #(N G) = _ ∧ _
    omega
  obtain ⟨v, hv⟩ := card_pos (s := S) |>.mp (by omega)
  obtain ⟨_, hs, odd, ev, pos⟩ := key v hv
  -- Apply the same handshaking argument as in RamseyRecurrence.step_even.
  have hdeg : ∀ v, (RamseyRecurrence.restrict G S).degree v = if v ∈ S then a - 1 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter (G := RamseyRecurrence.restrict G S)]
    split_ifs with hv
    · rw [← (key v hv).1]
      congr 1
      ext w
      rw [mem_filter, mem_filter, mem_erase, RamseyRecurrence.restrict_adj]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨h, -, hw⟩
        exact ⟨⟨(G.ne_of_adj h).symm, hw⟩, h⟩
      · rintro ⟨⟨-, hw⟩, h⟩
        exact ⟨h, hv, hw⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun w _ h => hv (RamseyRecurrence.restrict_adj.1 h).2.1
  have hsum := (RamseyRecurrence.restrict G S).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at hsum
  have heven : Even (#S * (a - 1)) := ⟨#(RamseyRecurrence.restrict G S).edgeFinset, by omega⟩
  rcases Nat.even_mul.1 heven with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

def colorGraph (C : Fin n → Fin n → Fin 3) (i : Fin 3) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ C (min x y) (max x y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem toUpper (h : P r s t n) : UpperBound r s t n := by
  intro C
  by_contra! bad
  have avoid (i : Fin 3) (m : ℕ) (hm : ¬ HasMonoClique n C i m) :
      Avoid (colorGraph C i) univ m := by
    intro T _ cl
    apply hm
    refine ⟨T, cl.2, ?_⟩
    intro x hx y hy lt
    have e : C (min x y) (max x y) = i := (cl.1 hx hy lt.ne).2
    rwa [min_eq_left lt.le, max_eq_right lt.le] at e
  have cov : ∀ x ∈ (univ : Finset (Fin n)), ∀ y ∈ (univ : Finset (Fin n)), x ≠ y →
      (colorGraph C 0).Adj x y ∨ (colorGraph C 1).Adj x y ∨ (colorGraph C 2).Adj x y := by
    intro x _ y _ ne
    have e : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases e (C (min x y) (max x y)) with ei | ei | ei
    · exact .inl ⟨ne, ei⟩
    · exact .inr (.inl ⟨ne, ei⟩)
    · exact .inr (.inr ⟨ne, ei⟩)
  have fail := h _ _ _ _ _ cov (avoid _ _ bad.1) (avoid _ _ bad.2.1) (avoid _ _ bad.2.2)
  simp at fail

/-- Lift the sharper existing two-color result to arbitrary vertex subsets. -/
theorem seed36 : RamseyRecurrence.P 3 6 18 := by
  intro W _ _ G S hS
  classical
  obtain ⟨T, sub, size⟩ := le_card_iff_exists_subset_card.mp hS
  by_contra! bad
  have g : (G.induce (T : Set W)).CliqueFree 3 := by
    apply (cliqueFree_induce_iff _ _ _).mpr
    exact fun U hu => bad.1 U ((show U ⊆ T from hu).trans sub)
  have f : (Gᶜ.induce (T : Set W)).CliqueFree 6 := by
    apply (cliqueFree_induce_iff _ _ _).mpr
    exact fun U hu => bad.2 U ((show U ⊆ T from hu).trans sub)
  have eq : (G.induce (T : Set W))ᶜ = Gᶜ.induce (T : Set W) := by
    ext x y
    change (x ≠ y ∧ ¬ G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬ G.Adj x.val y.val)
    exact and_congr (not_congr Subtype.ext_iff) Iff.rfl
  apply Ramsey36.Counting.no_good (G := G.induce (T : Set W))
  · apply Ramsey36.Counting.good_of_not
    rw [eq]
    exact fun h => h.elim (· g) (· f)
  · simpa using size

theorem two16 : RamseyRecurrence.P 2 16 16 :=
  RamseyRecurrence.step RamseyRecurrence.one_left RamseyRecurrence.p_2_15 (by decide) (by decide)

theorem two_3_7 : RamseyRecurrence.P 3 7 25 :=
  RamseyRecurrence.step RamseyRecurrence.p_2_7 seed36 (by decide) (by decide)

theorem two_3_16 : RamseyRecurrence.P 3 16 129 :=
  RamseyRecurrence.step_even two16 RamseyRecurrence.p_3_15 rfl rfl (by decide) (by decide)

theorem two_4_6 : RamseyRecurrence.P 4 6 49 :=
  RamseyRecurrence.step seed36 RamseyRecurrence.p_4_5 (by decide) (by decide)

theorem two_4_7 : RamseyRecurrence.P 4 7 74 :=
  RamseyRecurrence.step two_3_7 two_4_6 (by decide) (by decide)

theorem two_4_8 : RamseyRecurrence.P 4 8 107 :=
  RamseyRecurrence.step RamseyRecurrence.p_3_8 two_4_7 (by decide) (by decide)

theorem two_5_7 : RamseyRecurrence.P 5 7 185 :=
  RamseyRecurrence.step two_4_7 RamseyRecurrence.p_5_6 (by decide) (by decide)

theorem two_5_8 : RamseyRecurrence.P 5 8 292 :=
  RamseyRecurrence.step two_4_8 two_5_7 (by decide) (by decide)

theorem two_5_9 : RamseyRecurrence.P 5 9 441 :=
  RamseyRecurrence.step RamseyRecurrence.p_4_9 two_5_8 (by decide) (by decide)

theorem two_6_8 : RamseyRecurrence.P 6 8 699 :=
  RamseyRecurrence.step two_5_8 RamseyRecurrence.p_6_7 (by decide) (by decide)

theorem two_6_9 : RamseyRecurrence.P 6 9 1140 :=
  RamseyRecurrence.step two_5_9 two_6_8 (by decide) (by decide)

theorem two_6_10 : RamseyRecurrence.P 6 10 1781 :=
  RamseyRecurrence.step RamseyRecurrence.p_5_10 two_6_9 (by decide) (by decide)

theorem two_7_9 : RamseyRecurrence.P 7 9 2653 :=
  RamseyRecurrence.step two_6_9 RamseyRecurrence.p_7_8 (by decide) (by decide)

theorem two_7_10 : RamseyRecurrence.P 7 10 4434 :=
  RamseyRecurrence.step two_6_10 two_7_9 (by decide) (by decide)

theorem two_8_10 : RamseyRecurrence.P 8 10 10113 :=
  RamseyRecurrence.step two_7_10 RamseyRecurrence.p_8_9 (by decide) (by decide)

theorem p_2_3_3 : P 2 3 3 6 := base RamseyRecurrence.p_3_3

theorem p_2_3_4 : P 2 3 4 9 := base RamseyRecurrence.p_3_4

theorem p_2_3_5 : P 2 3 5 14 := base RamseyRecurrence.p_3_5

theorem p_2_3_6 : P 2 3 6 18 := base seed36

theorem p_2_3_7 : P 2 3 7 25 := base two_3_7

theorem p_2_3_8 : P 2 3 8 33 := base RamseyRecurrence.p_3_8

theorem p_2_3_9 : P 2 3 9 42 := base RamseyRecurrence.p_3_9

theorem p_2_3_10 : P 2 3 10 51 := base RamseyRecurrence.p_3_10

theorem p_2_3_11 : P 2 3 11 62 := base RamseyRecurrence.p_3_11

theorem p_2_3_12 : P 2 3 12 73 := base RamseyRecurrence.p_3_12

theorem p_2_3_13 : P 2 3 13 86 := base RamseyRecurrence.p_3_13

theorem p_2_3_14 : P 2 3 14 99 := base RamseyRecurrence.p_3_14

theorem p_2_3_15 : P 2 3 15 114 := base RamseyRecurrence.p_3_15

theorem p_2_3_16 : P 2 3 16 129 := base two_3_16

theorem p_2_4_4 : P 2 4 4 18 := base RamseyRecurrence.p_4_4

theorem p_2_4_5 : P 2 4 5 31 := base RamseyRecurrence.p_4_5

theorem p_2_4_6 : P 2 4 6 49 := base two_4_6

theorem p_2_4_7 : P 2 4 7 74 := base two_4_7

theorem p_2_4_8 : P 2 4 8 107 := base two_4_8

theorem p_2_4_9 : P 2 4 9 149 := base RamseyRecurrence.p_4_9

theorem p_2_4_10 : P 2 4 10 200 := base RamseyRecurrence.p_4_10

theorem p_2_5_5 : P 2 5 5 62 := base RamseyRecurrence.p_5_5

theorem p_2_5_6 : P 2 5 6 111 := base RamseyRecurrence.p_5_6

theorem p_2_5_7 : P 2 5 7 185 := base two_5_7

theorem p_2_5_8 : P 2 5 8 292 := base two_5_8

theorem p_2_5_9 : P 2 5 9 441 := base two_5_9

theorem p_2_5_10 : P 2 5 10 641 := base RamseyRecurrence.p_5_10

theorem p_2_6_6 : P 2 6 6 222 := base RamseyRecurrence.p_6_6

theorem p_2_6_7 : P 2 6 7 407 := base RamseyRecurrence.p_6_7

theorem p_2_6_8 : P 2 6 8 699 := base two_6_8

theorem p_2_6_9 : P 2 6 9 1140 := base two_6_9

theorem p_2_6_10 : P 2 6 10 1781 := base two_6_10

theorem p_2_7_7 : P 2 7 7 814 := base RamseyRecurrence.p_7_7

theorem p_2_7_8 : P 2 7 8 1513 := base RamseyRecurrence.p_7_8

theorem p_2_7_9 : P 2 7 9 2653 := base two_7_9

theorem p_2_7_10 : P 2 7 10 4434 := base two_7_10

theorem p_2_8_8 : P 2 8 8 3026 := base RamseyRecurrence.p_8_8

theorem p_2_8_9 : P 2 8 9 5679 := base RamseyRecurrence.p_8_9

theorem p_2_8_10 : P 2 8 10 10113 := base two_8_10

theorem p_2_9_9 : P 2 9 9 11358 := base RamseyRecurrence.p_9_9

theorem p_2_9_10 : P 2 9 10 21471 := base RamseyRecurrence.p_9_10

theorem p_2_10_10 : P 2 10 10 42942 := base RamseyRecurrence.p_10_10

theorem p_3_3_3 : P 3 3 3 17 :=
  step p_2_3_3 p_2_3_3.swap p_2_3_3.swap.last (by decide) (by decide)

theorem basic334 : P 3 3 4 34 :=
  step p_2_3_4 p_2_3_4.swap p_3_3_3 (by decide) (by decide)

/-- The neighborhoods in the three colors cover all other vertices. -/
lemma cover_count {S : Finset V} [DecidableEq V] (G H K : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (cov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y)
    {v : V} (hv : v ∈ S) :
    #S ≤ #(S.filter (G.Adj v)) + #(S.filter (H.Adj v)) + #(S.filter (K.Adj v)) + 1 := by
  have incl : S.erase v ⊆ S.filter (G.Adj v) ∪ S.filter (H.Adj v) ∪ S.filter (K.Adj v) := by
    intro w hw
    have h := mem_of_mem_erase hw
    simp only [mem_union, mem_filter, h, true_and]
    exact or_assoc.mpr (cov v hv w h (ne_of_mem_erase hw).symm)
  have e := card_le_card incl
  rw [card_erase_of_mem hv] at e
  have := card_union_le (S.filter (G.Adj v) ∪ S.filter (H.Adj v)) (S.filter (K.Adj v))
  have aux := card_union_le (S.filter (G.Adj v)) (S.filter (H.Adj v))
  omega

/-- Swapping the endpoints of a cut preserves the count of edges. -/
lemma cut_count (K : SimpleGraph V) [DecidableRel K.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (K.Adj x)) = ∑ y ∈ B, #(A.filter (K.Adj y)) := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [K.adj_comm x y]

theorem sharp33 : P 3 3 4 33 := by
  intro W _ _ G H K S cov g h k
  classical
  by_contra! big
  have small := basic334 W G H K S cov g h k
  have size : #S = 33 := by omega
  let N (v : W) := S.filter (K.Adj v)
  have sub (v) : N v ⊆ S := filter_subset _ _
  have co {T : Finset W} (ht : T ⊆ S) :
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y :=
    fun x hx y hy => cov x (ht hx) y (ht hy)
  have free (v) (hv : v ∈ S) : Avoid K (N v) 3 :=
    k.nbr hv (sub v) (fun _ hw => (mem_filter.mp hw).2)
  have degree (v) (hv : v ∈ S) : #(N v) = 16 := by
    have a := p_2_3_4 W G H K _ (co (filter_subset (G.Adj v) S))
      (g.nbr hv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
      (h.sub (filter_subset _ _)) (k.sub (filter_subset _ _))
    have b := p_2_3_4.swap W G H K _ (co (filter_subset (H.Adj v) S))
      (g.sub (filter_subset _ _)) (h.nbr hv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
      (k.sub (filter_subset _ _))
    have c := p_3_3_3 W G H K _ (co (sub v)) (g.sub (sub v)) (h.sub (sub v)) (free v hv)
    have tot := cover_count G H K cov hv
    unfold N at *
    omega
  have regular (T : Finset W) (ht : T ⊆ S) (sz : #T = 16) (no : Avoid K T 3)
      (v) (hv : v ∈ T) : #(T.filter (K.Adj v)) = 5 := by
    have a := p_2_3_3 W G H K _ (co ((filter_subset (G.Adj v) T).trans ht))
      ((g.sub ht).nbr hv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
      ((h.sub ht).sub (filter_subset _ _)) (no.sub (filter_subset _ _))
    have b := p_2_3_3.swap W G H K _ (co ((filter_subset (H.Adj v) T).trans ht))
      ((g.sub ht).sub (filter_subset _ _))
      ((h.sub ht).nbr hv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
      (no.sub (filter_subset _ _))
    have c := p_2_3_3.swap.last W G H K _ (co ((filter_subset (K.Adj v) T).trans ht))
      ((g.sub ht).sub (filter_subset _ _)) ((h.sub ht).sub (filter_subset _ _))
      (no.nbr hv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
    have tot := cover_count G H K (co ht) hv
    omega
  have common {x y} (hx : x ∈ S) (hy : y ∈ S) (e : K.Adj x y) :
      #(N x ∩ N y) = 5 := by
    have eq : N x ∩ N y = (N x).filter (K.Adj y) := by
      ext z
      simp [N, and_assoc, and_left_comm]
    rw [eq]
    exact regular _ (sub x) (degree x hx) (free x hx) y (mem_filter.mpr ⟨hy,e⟩)
  obtain ⟨v, hv⟩ := card_pos (s := S) |>.mp (by omega)
  let B := S.erase v \ N v
  have bs : B ⊆ S := sdiff_subset.trans (erase_subset _ _)
  have ns : N v ⊆ S.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, sub v hw⟩
  have nb : #B = 16 := by
    have e := card_sdiff_add_card_eq_card ns
    rw [card_erase_of_mem hv, size, degree v hv] at e
    unfold B
    omega
  have miss {x} (hx : x ∈ B) : v ∉ N x := by
    intro e
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨bs hx, (mem_filter.mp e).2.symm⟩)
  -- Any green triangle dominates: three sets of size 16, with pairwise intersections of size 5.
  have bf : Avoid K B 3 := by
    intro U hu cl
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp cl
    have bx : x ∈ B := hu (by simp)
    have by' : y ∈ B := hu (by simp)
    have bz : z ∈ B := hu (by simp)
    have incl : N x ∪ N y ∪ N z ⊆ S.erase v := by
      intro w hw
      apply mem_erase.mpr
      constructor
      · rintro rfl
        simp [miss bx, miss by', miss bz] at hw
      · exact union_subset (union_subset (sub x) (sub y)) (sub z) hw
    have hi := card_le_card incl
    rw [card_erase_of_mem hv, size] at hi
    have hxy := card_union_add_card_inter (N x) (N y)
    rw [common (bs bx) (bs by') xy, degree x (bs bx), degree y (bs by')] at hxy
    have hall := card_union_add_card_inter (N x ∪ N y) (N z)
    rw [union_inter_distrib_right, degree z (bs bz)] at hall
    have cap := card_union_le (N x ∩ N z) (N y ∩ N z)
    rw [common (bs bx) (bs bz) xz, common (bs by') (bs bz) yz] at cap
    omega
  -- Count the green edges crossing from the neighborhood to its complement.
  have split (x) :
      #((N v).filter (K.Adj x)) + #(B.filter (K.Adj x)) = #((N x).erase v) := by
    rw [← show (S.erase v).filter (K.Adj x) = (N x).erase v from filter_erase _ _ _]
    have eq : B.filter (K.Adj x) = (S.erase v).filter (K.Adj x) \ (N v).filter (K.Adj x) := by
      ext w
      simp [B]
      tauto
    rw [eq, add_comm, card_sdiff_add_card_eq_card (filter_subset_filter _ ns)]
  have left : ∀ x ∈ N v, #(B.filter (K.Adj x)) = 10 := by
    intro x hx
    have e := split x
    rw [regular _ (sub v) (degree v hv) (free v hv) x hx,
      card_erase_of_mem (show v ∈ N x from mem_filter.mpr ⟨hv,(mem_filter.mp hx).2.symm⟩),
      degree x (sub v hx)] at e
    omega
  have right : ∀ x ∈ B, #((N v).filter (K.Adj x)) = 11 := by
    intro x hx
    have e := split x
    rw [regular B bs nb bf x hx, erase_eq_of_notMem (miss hx), degree x (bs hx)] at e
    omega
  have cut := cut_count K (N v) B
  rw [sum_congr rfl left, sum_congr rfl right, sum_const, sum_const, nb, degree v hv] at cut
  contradiction


/-- In a putative 32-vertex counterexample at least 16 vertices have degrees
(8,8,15). Indeed, the vertices of third-color degree 16 cannot contain a
third-color triangle: its neighborhoods would cover at least 33 vertices.
This supplies a restricted root for a search at order 32. -/
public theorem roots32 {W : Type} [Fintype W] [DecidableEq W]
    (G H K : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (S : Finset W) (size : #S = 32)
    (cov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y)
    (g : ∀ T ⊆ S, ¬ G.IsNClique 3 T) (h : ∀ T ⊆ S, ¬ H.IsNClique 3 T)
    (k : ∀ T ⊆ S, ¬ K.IsNClique 4 T) :
    16 ≤ #(S.filter fun v => #(S.filter (G.Adj v)) = 8 ∧
      #(S.filter (H.Adj v)) = 8 ∧ #(S.filter (K.Adj v)) = 15) := by
  change Avoid G S 3 at g
  change Avoid H S 3 at h
  change Avoid K S 4 at k
  let N (v : W) := S.filter (K.Adj v)
  have sub (v) : N v ⊆ S := filter_subset _ _
  have co {T : Finset W} (ht : T ⊆ S) :
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y ∨ H.Adj x y ∨ K.Adj x y :=
    fun x hx y hy => cov x (ht hx) y (ht hy)
  have free (v) (hv : v ∈ S) : Avoid K (N v) 3 :=
    k.nbr hv (sub v) (fun _ hw => (mem_filter.mp hw).2)
  let A := S.filter fun x => #(N x) = 16
  have asub : A ⊆ S := filter_subset _ _
  have common {x y} (hx : x ∈ S) (hy : y ∈ S) (e : K.Adj x y) :
      #(N x ∩ N y) < 6 := by
    have u : N x ∩ N y ⊆ N x := inter_subset_left
    have t := u.trans (sub x)
    exact p_2_3_3.swap.last W G H K _ (co t) (g.sub t) (h.sub t)
      ((free x hx).nbr (mem_filter.mpr ⟨hy,e⟩) u
        fun _ hw => (mem_filter.mp (mem_inter.mp hw).2).2)
  have af : Avoid K A 3 := by
    intro U hu cl
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp cl
    have hi := card_le_card (union_subset (union_subset (sub x) (sub y)) (sub z))
    have hxy := card_union_add_card_inter (N x) (N y)
    have hall := card_union_add_card_inter (N x ∪ N y) (N z)
    rw [union_inter_distrib_right] at hall
    have cap := card_union_le (N x ∩ N z) (N y ∩ N z)
    obtain ⟨sx,dx⟩ := mem_filter.mp (show x ∈ A from hu (by simp))
    obtain ⟨sy,dy⟩ := mem_filter.mp (show y ∈ A from hu (by simp))
    obtain ⟨sz,dz⟩ := mem_filter.mp (show z ∈ A from hu (by simp))
    have c1 := common sx sy xy
    have c2 := common sx sz xz
    have c3 := common sy sz yz
    omega
  have cap := p_3_3_3 W G H K A (co asub) (g.sub asub) (h.sub asub) af
  have count := card_sdiff_add_card_eq_card asub
  apply le_trans (show 16 ≤ #(S \ A) by omega)
  apply card_le_card
  intro v hv
  obtain ⟨sv,out⟩ := mem_sdiff.mp hv
  have d : #(N v) ≠ 16 := fun eq => out (mem_filter.mpr ⟨sv,eq⟩)
  have a := p_2_3_4 W G H K _ (co (filter_subset (G.Adj v) S))
    (g.nbr sv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
    (h.sub (filter_subset _ _)) (k.sub (filter_subset _ _))
  have b := p_2_3_4.swap W G H K _ (co (filter_subset (H.Adj v) S))
    (g.sub (filter_subset _ _)) (h.nbr sv (filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2))
    (k.sub (filter_subset _ _))
  have c := p_3_3_3 W G H K _ (co (sub v)) (g.sub (sub v)) (h.sub (sub v)) (free v sv)
  have tot := cover_count G H K cov sv
  apply mem_filter.mpr
  refine ⟨sv, ?_⟩
  unfold N at d c
  omega

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence

end
