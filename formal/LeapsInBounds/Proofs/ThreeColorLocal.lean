module
import LeapsInBounds.Proofs.ThreeColorLocalCheck
import all LeapsInBounds.Proofs.ThreeColorBase
/-!
## Local cycle obstruction

At a vertex with four neighbors in one color, the other two neighborhoods
have size five and carry two complementary five-cycles each. If the four
neighbors contained a monochromatic square, the resulting partial coloring
would contradict the kernel-checked refutation in ThreeColorLocalCheck.
-/
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open LocalSat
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

def Ring5 (G H : SimpleGraph W) (S : Finset W) :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S,
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj a e ∧
  H.Adj a c ∧ H.Adj a d ∧ H.Adj b d ∧ H.Adj b e ∧ H.Adj c e
def Square (G H : SimpleGraph W) (S : Finset W) :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj a d ∧ H.Adj a c ∧ H.Adj b d
lemma Duo.ring (p : Duo G H S) (sz : #S = 5) : Ring5 G H S := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #S by omega)
  have t := p.total ha
  have g := p.cap ha
  have h := p.symm.cap ha
  obtain ⟨b,e,be,eq⟩ := card_eq_two.mp (show #(S.filter (G.Adj a)) = 2 by omega)
  obtain ⟨c,d,cd,eq'⟩ := card_eq_two.mp (show #(S.filter (H.Adj a)) = 2 by omega)
  obtain ⟨hb,ab⟩ := mem_filter.mp (show b ∈ S.filter (G.Adj a) by rw [eq];simp)
  obtain ⟨he,ae⟩ := mem_filter.mp (show e ∈ S.filter (G.Adj a) by rw [eq];simp)
  obtain ⟨hc,ac⟩ := mem_filter.mp (show c ∈ S.filter (H.Adj a) by rw [eq'];simp)
  obtain ⟨hd,ad⟩ := mem_filter.mp (show d ∈ S.filter (H.Adj a) by rw [eq'];simp)
  have hbe := (p.cov hb he be).resolve_left (p.g ha hb he ab ae)
  have gcd := (p.cov hc hd cd).resolve_right (p.h ha hc hd ac ad)
  have bc := p.cov hb hc (fun q => p.dis (q ▸ ab : G.Adj a c) ac)
  have bd := p.cov hb hd (fun q => p.dis (q ▸ ab : G.Adj a d) ad)
  have ce := p.cov hc he (fun q => p.dis ae (q ▸ ac : H.Adj a e))
  have de := p.cov hd he (fun q => p.dis ae (q ▸ ad : H.Adj a e))
  rcases bc with z|z
  · have y := bd.resolve_left (fun l => p.g hb hc hd z l gcd)
    have gg := de.resolve_right (fun r => p.h hd hb he y.symm r hbe)
    have w := ce.resolve_left (fun l => p.g he hc hd l.symm gg.symm gcd)
    exact ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,z,gcd,
      de.resolve_right (fun r => p.h hd hb he y.symm r hbe),ae,ac,ad,y,hbe,w⟩
  · have w := ce.resolve_right (fun r => p.h hb hc he z hbe r)
    have y := de.resolve_left (fun l => p.g he hc hd w.symm l.symm gcd)
    have u := bd.resolve_right (fun r => p.h hb hd he r hbe y)
    exact ⟨a,ha,b,hb,d,hd,c,hc,e,he,ab,u,gcd.symm,w,ae,ad,ac,z,hbe,y⟩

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

set_option maxHeartbeats 3000000 in
lemma noSquare (p : Paint G H K S) (k : NoTri K S) (sz : #S = 15)
    {v} (hv : v ∈ S) (nv : #(S.filter (K.Adj v)) = 4) :
    ¬ Square G H (S.filter (K.Adj v)) := by
  have r := ((p.rot k).duo hv p.g).symm
  have b := ((p.flip.rot k).duo hv p.h).symm
  have t := p.total hv
  have sr := r.size
  have sb := b.size
  obtain ⟨a1,m1,a2,m2,a3,m3,a4,m4,a5,m5,h12,h23,h34,h45,h15,h13,h14,h24,h25,h35⟩ :=
    r.ring (by omega)
  obtain ⟨a6,m6,a7,m7,a8,m8,a9,m9,a10,m10,h67,h78,h89,h910,h610,h68,h69,h79,h710,h810⟩ :=
    b.ring (by omega)
  rintro ⟨a11,m11,a12,m12,a13,m13,a14,m14,h1112,h1213,h1314,h1114,h1113,h1214⟩
  obtain ⟨s1,e1⟩ := mem_filter.mp m1
  obtain ⟨s2,e2⟩ := mem_filter.mp m2
  obtain ⟨s3,e3⟩ := mem_filter.mp m3
  obtain ⟨s4,e4⟩ := mem_filter.mp m4
  obtain ⟨s5,e5⟩ := mem_filter.mp m5
  obtain ⟨s6,e6⟩ := mem_filter.mp m6
  obtain ⟨s7,e7⟩ := mem_filter.mp m7
  obtain ⟨s8,e8⟩ := mem_filter.mp m8
  obtain ⟨s9,e9⟩ := mem_filter.mp m9
  obtain ⟨s10,e10⟩ := mem_filter.mp m10
  obtain ⟨s11,e11⟩ := mem_filter.mp m11
  obtain ⟨s12,e12⟩ := mem_filter.mp m12
  obtain ⟨s13,e13⟩ := mem_filter.mp m13
  obtain ⟨s14,e14⟩ := mem_filter.mp m14
  let f : ℕ → W := fun i => match i with
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
    | 6 => a6
    | 7 => a7
    | 8 => a8
    | 9 => a9
    | 10 => a10
    | 11 => a11
    | 12 => a12
    | 13 => a13
    | 14 => a14
    | _ => v
  let P : Var → Prop := fun (.e i j c) =>
    if c = 0 then G.Adj (f i) (f j) else if c = 1 then H.Adj (f i) (f j) else K.Adj (f i) (f j)
  have fs (i) (hi : i < 15) : f i ∈ S := by
    have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [f]; assumption
  have g0 (i) (h : 1 ≤ i) (h' : i < 6) : G.Adj v (f i) := by
    have eq : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases eq with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [f]; assumption
  have g1 (i) (h : 6 ≤ i) (h' : i < 11) : H.Adj v (f i) := by
    have eq : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases eq with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [f]; assumption
  have g2 (i) (h : 11 ≤ i) (h' : i < 15) : K.Adj v (f i) := by
    have eq : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases eq with rfl|rfl|rfl|rfl
    all_goals simp only [f]; assumption
  have unit (i j : ℕ) (ij : i < j) (hj : j < 15) (pr : preset i j < 3) :
      P (.e i j (preset i j)) := by
    by_cases z : i = 0
    · subst i
      by_cases a : j ≤ 5
      · simpa [P,preset,a,f] using g0 j (by omega) (by omega)
      by_cases b : j ≤ 10
      · simpa [P,preset,a,b,f] using g1 j (by omega) (by omega)
      simpa [P,preset,a,b,f] using g2 j (by omega) (by omega)
    have enum : ∀ a b : Fin 15, a.val < b.val → a.val ≠ 0 → preset a.val b.val < 3 →
        a.val = 1 ∧ b.val = 2 ∨
        a.val = 1 ∧ b.val = 3 ∨
        a.val = 1 ∧ b.val = 4 ∨
        a.val = 1 ∧ b.val = 5 ∨
        a.val = 2 ∧ b.val = 3 ∨
        a.val = 2 ∧ b.val = 4 ∨
        a.val = 2 ∧ b.val = 5 ∨
        a.val = 3 ∧ b.val = 4 ∨
        a.val = 3 ∧ b.val = 5 ∨
        a.val = 4 ∧ b.val = 5 ∨
        a.val = 6 ∧ b.val = 7 ∨
        a.val = 6 ∧ b.val = 8 ∨
        a.val = 6 ∧ b.val = 9 ∨
        a.val = 6 ∧ b.val = 10 ∨
        a.val = 7 ∧ b.val = 8 ∨
        a.val = 7 ∧ b.val = 9 ∨
        a.val = 7 ∧ b.val = 10 ∨
        a.val = 8 ∧ b.val = 9 ∨
        a.val = 8 ∧ b.val = 10 ∨
        a.val = 9 ∧ b.val = 10 ∨
        a.val = 11 ∧ b.val = 12 ∨
        a.val = 11 ∧ b.val = 13 ∨
        a.val = 11 ∧ b.val = 14 ∨
        a.val = 12 ∧ b.val = 13 ∨
        a.val = 12 ∧ b.val = 14 ∨
        a.val = 13 ∧ b.val = 14 := by decide +kernel
    have pairs := enum ⟨i,by omega⟩ ⟨j,hj⟩ ij z pr
    simp only at pairs
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h23
    · exact h24
    · exact h25
    · exact h34
    · exact h35
    · exact h45
    · exact h67
    · exact h68
    · exact h69
    · exact h610
    · exact h78
    · exact h79
    · exact h710
    · exact h89
    · exact h810
    · exact h910
    · exact h1112
    · exact h1113
    · exact h1114
    · exact h1213
    · exact h1214
    · exact h1314
  apply impossible P
  constructor
  · intro i j h x y z
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ij,hj⟩ := h
    have ne : f i ≠ f j := by
      intro eq
      by_cases pr : preset i j < 3
      · have q := unit i j ij hj pr
        simp only [P,eq] at q
        split_ifs at q <;> exact q.ne rfl
      have a : (1 ≤ i ∧ i < 6 ∧ 6 ≤ j) ∨ (6 ≤ i ∧ i < 11 ∧ 11 ≤ j) := by
        unfold preset at pr
        split_ifs at pr <;> simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at * <;> omega
      rcases a with ⟨l,u,m⟩|⟨l,u,m⟩
      · have e := g0 i l u
        rw [eq] at e
        by_cases c : j < 11
        · exact p.gh e (g1 j m c)
        · exact p.gk e (g2 j (by omega) hj)
      · exact p.hk (eq ▸ g1 i l u) (g2 j m hj)
    exact (p.cov (fs i (by omega)) (fs j hj) ne).elim x (fun w => w.elim y z)
  · intro i j l c h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have si := fs i (by omega)
    have sj := fs j (by omega)
    have sl := fs l (by omega)
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact p.g si sj sl
    · exact p.h si sj sl
    · exact k si sj sl
  · intro i j h no
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact no (unit i j h.1.1 h.1.2 h.2)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
