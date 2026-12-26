module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import all LeapsInBounds.Proofs.RamseyRecurrence
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import LeapsInBounds.Statements.ThreeColorRamsey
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

theorem p_2_3_3 : P 2 3 3 6 := base RamseyRecurrence.p_3_3

theorem p_2_3_4 : P 2 3 4 9 := base RamseyRecurrence.p_3_4

theorem p_3_3_3 : P 3 3 3 17 :=
  step p_2_3_3 p_2_3_3.swap p_2_3_3.swap.last (by decide) (by decide)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
end
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
variable {W : Type} [DecidableEq W] {G H K : SimpleGraph W} {T S : Finset W}
def NoTri (G : SimpleGraph W) (S : Finset W) :=
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → G.Adj a b → G.Adj a c → G.Adj b c → False
structure Duo (G H : SimpleGraph W) (S : Finset W) : Prop where
  g : NoTri G S
  h : NoTri H S
  cov : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → G.Adj a b ∨ H.Adj a b
  dis : ∀ ⦃a b⦄, G.Adj a b → H.Adj a b → False
omit [DecidableEq W] in
lemma Duo.symm (p : Duo G H S) : Duo H G S :=
  ⟨p.h,p.g,fun _ _ a b n => (p.cov a b n).symm,fun _ _ x y => p.dis y x⟩
lemma Duo.cap (p : Duo G H S) [DecidableRel G.Adj] {a} (ha : a ∈ S) :
    #(S.filter (G.Adj a)) ≤ 2 := by
  by_contra! h
  obtain ⟨U,hu,sz⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ #(S.filter (G.Adj a)) by omega)
  obtain ⟨b,c,d,bc,bd,cd,rfl⟩ := card_eq_three.mp sz
  have blue {x y} (hx : x ∈ ({b,c,d} : Finset W)) (hy : y ∈ ({b,c,d} : Finset W)) (ne : x ≠ y) :
      H.Adj x y := by
    obtain ⟨sx,ex⟩ := mem_filter.mp (hu hx)
    obtain ⟨sy,ey⟩ := mem_filter.mp (hu hy)
    exact (p.cov sx sy ne).resolve_left (p.g ha sx sy ex ey)
  have ss := hu.trans (filter_subset _ _)
  exact p.h (ss (show b ∈ {b,c,d} by simp)) (ss (show c ∈ {b,c,d} by simp)) (ss (show d ∈ {b,c,d} by simp))
    (blue (by simp) (by simp) bc) (blue (by simp) (by simp) bd) (blue (by simp) (by simp) cd)
lemma Duo.total (p : Duo G H S) [DecidableRel G.Adj] [DecidableRel H.Adj] {a} (ha : a ∈ S) :
    #(S.filter (G.Adj a)) + #(S.filter (H.Adj a)) = #S - 1 := by
  have e : S.filter (G.Adj a) ∪ S.filter (H.Adj a) = S.erase a := by
    ext b
    simp only [mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩) <;> exact ⟨e.ne.symm,h⟩
    · rintro ⟨n,h⟩
      exact (p.cov ha h n.symm).imp (And.intro h) (And.intro h)
  have dis : Disjoint (S.filter (G.Adj a)) (S.filter (H.Adj a)) :=
    disjoint_left.mpr fun _ x y => p.dis (mem_filter.mp x).2 (mem_filter.mp y).2
  rw [← card_union_of_disjoint dis,e,card_erase_of_mem ha]

structure Paint (G H K : SimpleGraph W) (S : Finset W) : Prop where
  cov : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → G.Adj a b ∨ H.Adj a b ∨ K.Adj a b
  gh : ∀ ⦃a b⦄, G.Adj a b → H.Adj a b → False
  gk : ∀ ⦃a b⦄, G.Adj a b → K.Adj a b → False
  hk : ∀ ⦃a b⦄, H.Adj a b → K.Adj a b → False
  g : NoTri G S
  h : NoTri H S
omit [DecidableEq W] in
lemma Paint.flip (p : Paint G H K S) : Paint H G K S :=
  ⟨fun _ _ a b n => or_left_comm.mp (p.cov a b n),fun _ _ x y => p.gh y x,p.hk,p.gk,p.h,p.g⟩
omit [DecidableEq W] in
lemma Paint.rot (p : Paint G H K S) (k : NoTri K S) : Paint H K G S :=
  ⟨fun _ _ a b n => or_assoc.mp (p.cov a b n).symm,p.hk,fun _ _ x y => p.gh y x,
    fun _ _ x y => p.gk y x,p.h,k⟩
omit [DecidableEq W] in
lemma Paint.sub (p : Paint G H K S) (u : T ⊆ S) : Paint G H K T :=
  ⟨fun _ _ a b => p.cov (u a) (u b),p.gh,p.gk,p.hk,
    fun _ _ _ a b c => p.g (u a) (u b) (u c),fun _ _ _ a b c => p.h (u a) (u b) (u c)⟩
omit [DecidableEq W] in
lemma Paint.duo (p : Paint G H K S) {v} (hv : v ∈ S) (k : NoTri K S)
    [DecidableRel K.Adj] : Duo G H (S.filter (K.Adj v)) := by
  have q := p.sub (filter_subset (K.Adj v) S)
  refine ⟨q.g,q.h,?_,p.gh⟩
  intro x y hx hy ne
  exact (or_assoc.mpr (q.cov hx hy ne)).resolve_right
    (k hv (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

omit [DecidableEq W] in
lemma Paint.total (p : Paint G H K S) {v} (hv : v ∈ S) [DecidableEq W] :
    #(S.filter (G.Adj v)) + #(S.filter (H.Adj v)) + #(S.filter (K.Adj v)) = #S - 1 := by
  have e : S.filter (G.Adj v) ∪ S.filter (H.Adj v) ∪ S.filter (K.Adj v) = S.erase v := by
    ext x
    simp only [mem_union,mem_filter,mem_erase]
    constructor
    · rintro ((⟨h,e⟩|⟨h,e⟩)|⟨h,e⟩) <;> exact ⟨e.ne.symm,h⟩
    · rintro ⟨n,h⟩
      rcases p.cov hv h n.symm with a|a|a
      · exact .inl (.inl ⟨h,a⟩)
      · exact .inl (.inr ⟨h,a⟩)
      · exact .inr ⟨h,a⟩
  have d : Disjoint (S.filter (G.Adj v)) (S.filter (H.Adj v)) :=
    disjoint_left.mpr fun _ x y => p.gh (mem_filter.mp x).2 (mem_filter.mp y).2
  have d' : Disjoint (S.filter (G.Adj v) ∪ S.filter (H.Adj v)) (S.filter (K.Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with a|a
    · exact p.gk (mem_filter.mp a).2 (mem_filter.mp hy).2
    · exact p.hk (mem_filter.mp a).2 (mem_filter.mp hy).2
  rw [← card_union_of_disjoint d,← card_union_of_disjoint d',e,card_erase_of_mem hv]

lemma Duo.size (p : Duo G H S) : #S ≤ 5 := by
  classical
  by_contra! bad
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  have := p.total hx
  have a := p.cap hx
  have b := p.symm.cap hx
  omega

def D (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) (x : W) : ℤ :=
  #(S.filter (G.Adj x))
omit [DecidableEq W] in
lemma totN (k : Avoid K S 4) {x} (hx : x ∈ S)
    [DecidableEq W] : NoTri K (S.filter (K.Adj x)) := by
  intro a b c ha hb hc ab ac bc
  have f := k.nbr hx (filter_subset (K.Adj x) S) (fun _ hw => (mem_filter.mp hw).2)
  exact f _ (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

def N (K : SimpleGraph W) [DecidableRel K.Adj] (S : Finset W) (x : W) := S.filter (K.Adj x)
omit [DecidableRel G.Adj] in
lemma NoTri.ofAvoid (h : Avoid G S 3) : NoTri G S := by
  intro a b c ha hb hc ab ac bc
  exact h _ (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
omit [DecidableRel G.Adj] in
lemma NoTri.avoid (h : NoTri G S) : Avoid G S 3 := by
  intro T u c
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp c
  exact h (u (by simp)) (u (by simp)) (u (by simp)) ab ac bc
variable [Fintype W]
lemma degreeBounds (p : Paint G H K S) (k : Avoid K S 4) (sz : #S = 31)
    {x} (hx : x ∈ S) : 6 ≤ D G S x ∧ D G S x ≤ 8 := by
  have h := p.total hx
  have a := p_2_3_4 W G H K _ (fun _ u _ v => p.cov (mem_filter.mp u).1 (mem_filter.mp v).1)
    (p.g.avoid.nbr hx (filter_subset (G.Adj x) S) (fun _ hw => (mem_filter.mp hw).2))
    (p.h.avoid.sub (filter_subset _ _)) (k.sub (filter_subset _ _))
  have b := p_2_3_4.swap W G H K _ (fun _ u _ v => p.cov (mem_filter.mp u).1 (mem_filter.mp v).1)
    (p.g.avoid.sub (filter_subset _ _))
    (p.h.avoid.nbr hx (filter_subset (H.Adj x) S) (fun _ hw => (mem_filter.mp hw).2))
    (k.sub (filter_subset _ _))
  have q := p.sub (filter_subset (K.Adj x) S)
  have c := p_3_3_3 W G H K _ (fun _ u _ v => q.cov u v)
    q.g.avoid q.h.avoid (totN k hx).avoid
  have deg : D K S x = 14 ∨ D K S x = 15 ∨ D K S x = 16 := by unfold D; omega
  unfold D at *
  omega
public def nbr31 (C : Fin 31 → Fin 31 → Fin 3) (i : Fin 3) (x : Fin 31) :=
  univ.filter fun y => x ≠ y ∧ C (min x y) (max x y) = i

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
