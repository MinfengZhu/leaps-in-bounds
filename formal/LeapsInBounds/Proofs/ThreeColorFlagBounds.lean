module
public import LeapsInBounds.Proofs.ThreeColorFlagCover
import all LeapsInBounds.Proofs.ThreeColorFlagCover
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlagCount
import all LeapsInBounds.Proofs.ThreeColor31
import all LeapsInBounds.Proofs.ThreeColor32
import all LeapsInBounds.Proofs.ThreeColorLocal
import all LeapsInBounds.Proofs.ThreeColorBalance
import all LeapsInBounds.Proofs.ThreeColorBase
open Finset SimpleGraph
namespace LeapsInBounds.Proofs.ThreeColorFlag
open ThreeColorRamseyRecurrence ThreeColorRamsey

lemma rowSum (C : Coloring) (x y : V) (ne : x ≠ y) (i : Fin 3) :
    matrix C x y (3*i.val+0) + matrix C x y (3*i.val+1) + matrix C x y (3*i.val+2) +
    (if edgeColor C x y = i then 1 else 0) = #(nbr31 C i x) := by
  let U := nbr31 C i x
  have line (j : Fin 3) : matrix C x y (3*i.val+j.val) =
      ∑ z ∈ U, if y ≠ z ∧ edgeColor C y z = j then 1 else 0 := by
    rw [matIntersect,← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext z
    simp [U,nbr31,edgeColor]
  have extra : (if edgeColor C x y = i then 1 else 0) =
      ∑ z ∈ U, if y = z then 1 else 0 := by
    rw [sum_ite_eq]
    simp [U,nbr31,ne,edgeColor]
    rfl
  have tot : #(nbr31 C i x) = ∑ _z ∈ U, 1 := by simp [U]
  rw [show matrix C x y (3*i.val+0) = _ from line 0,
    show matrix C x y (3*i.val+1) = _ from line 1,
    show matrix C x y (3*i.val+2) = _ from line 2,extra,tot,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases u : y = z
  · simp [u]
  have cs : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases cs (edgeColor C y z) with e|e|e <;> simp [u,e]

lemma smallRow {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] (p : Paint G H K univ) (k : Avoid K univ 4) {x y} (xy : G.Adj x y) :
    #(N G univ x ∩ N G univ y) = 0 ∧ #(N G univ x ∩ N H univ y) ≤ 3 ∧
    #(N G univ x ∩ N K univ y) ≤ 5 := by
  have cov {a b} (i : a ∈ N G univ x) (j : b ∈ N G univ x) (ne : a ≠ b) :
      H.Adj a b ∨ K.Adj a b :=
    (p.cov (mem_univ _) (mem_univ _) ne).resolve_left
      (p.g (mem_univ x) (mem_univ _) (mem_univ _) (mem_filter.mp i).2 (mem_filter.mp j).2)
  refine ⟨card_eq_zero.mpr ?_,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨i,j⟩ := mem_inter.mp hz
    exact p.g (mem_univ _) (mem_univ _) (mem_univ _) xy (mem_filter.mp i).2 (mem_filter.mp j).2
  · by_contra! h
    obtain ⟨T,t,m⟩ := le_card_iff_exists_subset_card.mp (show 4 ≤ _ from h)
    apply k T (subset_univ _)
    refine ⟨?_,m⟩
    intro a i b j ne
    obtain ⟨ai,aj⟩ := mem_inter.mp (t i)
    obtain ⟨bi,bj⟩ := mem_inter.mp (t j)
    exact (cov ai bi ne).resolve_left
      (p.h (mem_univ _) (mem_univ _) (mem_univ _) (mem_filter.mp aj).2 (mem_filter.mp bj).2)
  · have d : Duo H K (N G univ x ∩ N K univ y) :=
      ⟨(p.sub (subset_univ _)).h,fun _ _ _ i j l =>
        totN k (mem_univ y) (mem_inter.mp i).2 (mem_inter.mp j).2 (mem_inter.mp l).2,
        fun _ _ i j => cov (mem_inter.mp i).1 (mem_inter.mp j).1,p.hk⟩
    exact d.size

lemma largeRow {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] (p : Paint G H K univ) (k : Avoid K univ 4) {x y} (xy : K.Adj x y) :
    #(N K univ x ∩ N G univ y) ≤ 5 ∧ #(N K univ x ∩ N H univ y) ≤ 5 ∧
    #(N K univ x ∩ N K univ y) ≤ 5 := by
  have e (F : SimpleGraph V) [DecidableRel F.Adj] :
      N K univ x ∩ N F univ y = (N K univ x).filter (F.Adj y) := by
    ext z
    simp [N]
  have r := p.sub (filter_subset (K.Adj x) univ)
  have g := totN k (mem_univ x)
  have t : y ∈ N K univ x := mem_filter.mpr ⟨mem_univ _,xy⟩
  rw [e G,e H,e K]
  exact ⟨((r.rot g).duo t r.g).size, ((r.flip.rot g).duo t r.h).size, (r.duo t g).size⟩

lemma bounds (C : Coloring) (h : Avoids31 C) (x y : V) (ne : x ≠ y) :
    let m := matrix C x y
    (edgeColor C x y = 0 → m 0 = 0 ∧ m 1 ≤ 3 ∧ m 2 ≤ 5) ∧
    (edgeColor C x y = 1 → m 4 = 0 ∧ m 3 ≤ 3 ∧ m 5 ≤ 5) ∧
    (edgeColor C x y = 2 → m 6 ≤ 5 ∧ m 7 ≤ 5 ∧ m 8 ≤ 5) := by
  obtain ⟨r,b,g⟩ := h
  let inst (i : Fin 3) : DecidableRel (colorGraph C i).Adj :=
    fun x y => inferInstanceAs (Decidable (x ≠ y ∧ C (min x y) (max x y) = i))
  have avoid (i : Fin 3) (m : ℕ) (hm : ¬ HasMonoClique 31 C i m) :
      Avoid (colorGraph C i) univ m := by
    intro T _ cl
    apply hm
    refine ⟨T, cl.2, ?_⟩
    intro x hx y hy lt
    have e : C (min x y) (max x y) = i := (cl.1 hx hy lt.ne).2
    rwa [min_eq_left lt.le, max_eq_right lt.le] at e
  have p : Paint (colorGraph C 0) (colorGraph C 1) (colorGraph C 2) univ := by
    refine ⟨?_,?_,?_,?_,NoTri.ofAvoid (avoid _ _ r),NoTri.ofAvoid (avoid _ _ b)⟩
    · intro x y _ _ ne
      have e : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      exact (e (C (min x y) (max x y))).imp (And.intro ne)
        (Or.imp (And.intro ne) (And.intro ne))
    all_goals
      intro x y h j
      have z := h.2.symm.trans j.2
      revert z
      decide
  have line (i j : Fin 3) : matrix C x y (3*i.val+j.val) =
      #(N (colorGraph C i) univ x ∩ N (colorGraph C j) univ y) := matIntersect _ _ _ _ _
  dsimp only
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have q := smallRow p (avoid _ _ g) (x := x) (y := y) ⟨ne,e⟩
    rw [←line 0 0,←line 0 1,←line 0 2] at q
    exact q
  · have q := smallRow p.flip (avoid _ _ g) (x := x) (y := y) ⟨ne,e⟩
    rw [←line 1 1,←line 1 0,←line 1 2] at q
    exact q
  · have q := largeRow p (avoid _ _ g) (x := x) (y := y) ⟨ne,e⟩
    rw [←line 2 0,←line 2 1,←line 2 2] at q
    exact q

lemma validMatrix (C : Coloring) (h : Avoids31 C) (x y : V) (ne : x ≠ y) :
    valid (edgeColor C x y) #(nbr31 C 0 x) #(nbr31 C 1 x) #(nbr31 C 0 y) #(nbr31 C 1 y)
      (matrix C x y) = true := by
  let m := matrix C x y
  let c := edgeColor C x y
  have e : edgeColor C y x = c := by unfold c edgeColor;rw [min_comm,max_comm]
  have d := goodDegrees C h.1 h.2.1 h.2.2 x
  have d' := goodDegrees C h.1 h.2.1 h.2.2 y
  have col (i : Fin 3) :
      m i.val + m (3+i.val) + m (6+i.val) + (if c = i then 1 else 0) = #(nbr31 C i y) := by
    have t := rowSum C y x ne.symm i
    rw [e,show matrix C y x (3*i.val+0) = _ from transpose C y x i 0,
      show matrix C y x (3*i.val+1) = _ from transpose C y x i 1,
      show matrix C y x (3*i.val+2) = _ from transpose C y x i 2] at t
    simpa [m] using t
  have r0 := rowSum C x y ne 0
  have r1 := rowSum C x y ne 1
  have r2 := rowSum C x y ne 2
  have s0 := col 0
  have s1 := col 1
  have s2 := col 2
  have a := bounds C h x y ne
  have b := bounds C h y x ne.symm
  rw [e] at b
  change (c = 0 → _ ∧ _ ∧ _) ∧ (c = 1 → _ ∧ _ ∧ _) ∧ (c = 2 → _ ∧ _ ∧ _) at b
  have t0 : matrix C y x 0 = m 0 := transpose C y x 0 0
  have t1 : matrix C y x 1 = m 3 := transpose C y x 0 1
  have t2 : matrix C y x 2 = m 6 := transpose C y x 0 2
  have t3 : matrix C y x 3 = m 1 := transpose C y x 1 0
  have t4 : matrix C y x 4 = m 4 := transpose C y x 1 1
  have t5 : matrix C y x 5 = m 7 := transpose C y x 1 2
  have t6 : matrix C y x 6 = m 2 := transpose C y x 2 0
  have t7 : matrix C y x 7 = m 5 := transpose C y x 2 1
  have t8 : matrix C y x 8 = m 8 := transpose C y x 2 2
  rw [t0,t1,t2,t3,t4,t5,t6,t7,t8] at b
  simp only [valid,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨r0,r1⟩,s0⟩,s1⟩,?_⟩,?_⟩,?_⟩
  · exact (congrArg (fun n => n + #(nbr31 C 0 x) + #(nbr31 C 1 x)) r2).trans (by omega)
  · exact (congrArg (fun n => n + #(nbr31 C 0 y) + #(nbr31 C 1 y)) s2).trans (by omega)
  · have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    unfold c m at b
    rcases cs (edgeColor C x y) with q|q|q <;> simp [q] at a b ⊢ <;> omega

end LeapsInBounds.Proofs.ThreeColorFlag
