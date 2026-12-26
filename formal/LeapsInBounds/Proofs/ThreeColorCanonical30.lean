module
public import LeapsInBounds.Proofs.ThreeColorGlue30
public import LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColorGlue30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks
import all LeapsInBounds.Proofs.ThreeColor30

/-! Normalize the two small blocks independently, preserving all cross edges. -/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open ThreeColorRamsey SmallLinks
variable {d e : Fin 3 → ℕ}

public def BlockHit (F : Blocks30 d → Blocks30 d → Fin 3) : Prop :=
  ∃ (i : Fin 3) (U : Finset (Blocks30 d)),
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → F a b = i) ∧
    (#U = (if i = 2 then 4 else 3) ∨
      (#U = (if i = 2 then 3 else 2) ∧ ∀ a ∈ U, a.1 = i))

public def NormalGlue (d : Fin 3 → ℕ) : Prop :=
  ∀ F : Blocks30 d → Blocks30 d → Fin 3, (∀ a b, F a b = F b a) →
  (∀ i : Fin 3, i ≠ 2 → ∃ m ∈ (if d i = 8 then masks8 else masks7),
    ∀ x y : Fin (d i), x ≠ y →
      F ⟨i,x⟩ ⟨i,y⟩ = if bit m x y then (if i = 0 then 1 else 0) else 2) →
  BlockHit F

lemma hitMap {F : Blocks30 d → Blocks30 d → Fin 3}
    {G : Blocks30 e → Blocks30 e → Fin 3}
    (s : Fin 3 → Fin 3) (green : ∀ i, s i = 2 ↔ i = 2)
    (f : Blocks30 d ↪ Blocks30 e) (part : ∀ a, (f a).1 = s a.1)
    (edge : ∀ a b, G (f a) (f b) = s (F a b)) (h : BlockHit F) : BlockHit G := by
  obtain ⟨i,U,cl,sz⟩ := h
  refine ⟨s i,U.map f,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    rw [edge,cl a ha b hb (fun t => ne (congrArg f t))]
  · simp only [card_map,green]
    rcases sz with h|⟨h,t⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    rw [part,t a ha]

lemma noSmallEdge {F : Blocks30 d → Blocks30 d → Fin 3} (symm : ∀ a b, F a b = F b a)
    (bad : ¬BlockHit F) (i : Fin 3) (hi : i ≠ 2) {a b : Blocks30 d}
    (ha : a.1 = i) (hb : b.1 = i) (ne : a ≠ b) : F a b ≠ i := by
  intro e
  apply bad
  refine ⟨i,{a,b},?_,.inr ⟨by simp [ne,hi],?_⟩⟩
  · simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) n
    all_goals first | exact (n rfl).elim | exact e | exact (symm _ _).trans e
  · simp [ha,hb]

lemma smallValid {F : Blocks30 d → Blocks30 d → Fin 3} (symm : ∀ a b, F a b = F b a)
    (bad : ¬BlockHit F) (i c : Fin 3) (hi : i ≠ 2) (hc : c ≠ 2) (ic : i ≠ c)
    {n : ℕ} (p : Fin n → Blocks30 d) (inj : Function.Injective p)
    (part : ∀ x, (p x).1 = i) :
    Valid (fun x y => decide (F (p x) (p y) = c)) := by
  have green {x y} (ne : x ≠ y) (h : decide (F (p x) (p y) = c) = false) :
      F (p x) (p y) = 2 := by
    have t := noSmallEdge symm bad i hi (part x) (part y) (inj.ne ne)
    simp only [decide_eq_false_iff_not] at h
    omega
  constructor
  · intro x y
    rw [symm (p x) (p y)]
  · intro x y z xy yz a b f
    simp only [decide_eq_true_eq] at a b f
    have xz := xy.trans yz
    apply bad
    refine ⟨c,{p x,p y,p z},?_,.inl (by simp [inj.ne xy.ne,inj.ne xz.ne,inj.ne yz.ne,hc])⟩
    simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl|rfl) v (rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | assumption | rwa [symm]
  · intro x y z w xy yz zw a b f r s t
    have xz := xy.trans yz
    have xw := xz.trans zw
    have yw := yz.trans zw
    have ab := green xy.ne a
    have ac := green xz.ne b
    have ad := green xw.ne f
    have bc := green yz.ne r
    have bd := green yw.ne s
    have cd := green zw.ne t
    apply bad
    refine ⟨2,{p x,p y,p z,p w},?_,.inl (by
      simp [inj.ne xy.ne,inj.ne xz.ne,inj.ne xw.ne,inj.ne yz.ne,inj.ne yw.ne,inj.ne zw.ne])⟩
    simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl|rfl|rfl) v (rfl|rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | assumption | rwa [symm]

lemma classifyLink {n : ℕ} (s : n = 7 ∨ n = 8) (g : Fin n → Fin n → Bool)
    (h : ∀ p : Fin n → Fin n, Function.Injective p → Valid (fun i j => g (p i) (p j))) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      ∃ m ∈ (if n = 8 then masks8 else masks7), ∀ i j, i ≠ j → g (p i) (p j) = bit m i j := by
  rcases s with rfl|rfl
  · exact classify7 g h
  · exact classify8 g h

lemma normalizeAt (sz : ∀ i, i ≠ 2 → d i = 7 ∨ d i = 8)
    (F : Blocks30 d → Blocks30 d → Fin 3) (symm : ∀ a b, F a b = F b a)
    (bad : ¬BlockHit F) :
    ∃ G : Blocks30 d → Blocks30 d → Fin 3, (∀ a b, G a b = G b a) ∧ ¬BlockHit G ∧
      (∀ x y, G ⟨2,x⟩ ⟨2,y⟩ = F ⟨2,x⟩ ⟨2,y⟩) ∧
      ∀ i : Fin 3, i ≠ 2 → ∃ m ∈ (if d i = 8 then masks8 else masks7),
        ∀ x y : Fin (d i), x ≠ y →
          G ⟨i,x⟩ ⟨i,y⟩ = if bit m x y then (if i = 0 then 1 else 0) else 2 := by
  have pick (i : Fin 3) : ∃ p : Fin (d i) → Fin (d i), Function.Injective p ∧ (i = 2 → p = id) ∧
      (i ≠ 2 → ∃ m ∈ (if d i = 8 then masks8 else masks7),
        ∀ x y : Fin (d i), x ≠ y →
          F ⟨i,p x⟩ ⟨i,p y⟩ = if bit m x y then (if i = 0 then 1 else 0) else 2) := by
    by_cases hi : i = 2
    · exact ⟨id,Function.injective_id,fun _ => rfl,fun ne => (ne hi).elim⟩
    let c : Fin 3 := if i = 0 then 1 else 0
    have ic : i ≠ c := by unfold c; split <;> omega
    have hc : c ≠ 2 := by unfold c; split <;> decide
    let g := fun x y : Fin (d i) => decide (F ⟨i,x⟩ ⟨i,y⟩ = c)
    have valid (p : Fin (d i) → Fin (d i)) (hp : Function.Injective p) :
        Valid (fun x y => g (p x) (p y)) := by
      apply smallValid symm bad i c hi hc ic (fun x => ⟨i,p x⟩) _ (fun _ => rfl)
      exact fun _ _ e => hp (eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨p,hp,m,hm,q⟩ := classifyLink (sz i hi) g valid
    refine ⟨p,hp,fun eq => (hi eq).elim,fun _ => ⟨m,hm,?_⟩⟩
    intro x y ne
    have z := q x y ne
    have t := noSmallEdge symm bad i hi (a := ⟨i,p x⟩) (b := ⟨i,p y⟩)
      rfl rfl (fun e => ne (hp (eq_of_heq (Sigma.mk.inj e).2)))
    change _ = if bit m x y then c else 2
    rw [← z]
    simp only [g,decide_eq_true_eq]
    split <;> omega
  choose p hp fixed props using pick
  let f : Blocks30 d ↪ Blocks30 d :=
    ⟨Sigma.map id p,Function.injective_id.sigma_map hp⟩
  refine ⟨fun x y => F (f x) (f y),fun _ _ => symm _ _,
    fun h => bad (hitMap id (fun _ => Iff.rfl) f (fun _ => rfl) (fun _ _ => rfl) h),?_,props⟩
  intro x y
  change F ⟨2,p 2 x⟩ ⟨2,p 2 y⟩ = _
  rw [fixed 2 rfl]
  rfl

lemma normalize (sz : ∀ i, i ≠ 2 → d i = 7 ∨ d i = 8) (ng : NormalGlue d) :
    NoGlue30 d := by
  intro F symm
  change BlockHit F
  by_contra bad
  obtain ⟨G,sy,no,_,h⟩ := normalizeAt sz F symm bad
  exact no (ng G sy h)

def exchange (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else 2

lemma swapBlocks (ng : NoGlue30 (blockSizes 8 7 14)) : NoGlue30 (blockSizes 7 8 14) := by
  intro F symm
  have eq : ∀ i, blockSizes 8 7 14 i = blockSizes 7 8 14 (exchange i) := by decide
  have invol : ∀ i, exchange (exchange i) = i := by decide
  have inj : Function.Injective exchange := Function.LeftInverse.injective invol
  let f : Blocks30 (blockSizes 8 7 14) ↪ Blocks30 (blockSizes 7 8 14) :=
    ⟨Sigma.map exchange (fun i => Fin.cast (eq i)),
      inj.sigma_map (fun i => fun _ _ e => Fin.ext (congrArg (fun t : Fin (blockSizes 7 8 14 (exchange i)) => t.val) e))⟩
  have h := ng (fun x y => exchange (F (f x) (f y))) (fun x y => congrArg exchange (symm _ _))
  exact hitMap exchange (by decide) f (fun _ => rfl) (fun _ _ => (invol _).symm) h

/-- Both small neighborhoods can be fixed before considering the green
neighborhood or any of the edges between different blocks. -/
public theorem upperOfNormalGlue (a : NormalGlue (blockSizes 8 8 13))
    (b : NormalGlue (blockSizes 8 7 14)) : UpperBound 3 3 4 30 := by
  have t := normalize (by decide) b
  exact upperOfGlue30 (normalize (by decide) a) (swapBlocks t) t

/-- Fix both matrices. The remaining edges are arbitrary, including all
edges within the green neighborhood. -/
public def PairCase (b g rmask bmask : ℕ) : Prop :=
  ∀ F : Blocks30 (blockSizes 8 b g) → Blocks30 (blockSizes 8 b g) → Fin 3,
    (∀ a z, F a z = F z a) →
    (∀ x y : Fin 8, x ≠ y → F ⟨0,x⟩ ⟨0,y⟩ = if bit rmask x y then 1 else 2) →
    (∀ x y : Fin b, x ≠ y → F ⟨1,x⟩ ⟨1,y⟩ = if bit bmask x y then 0 else 2) →
    BlockHit F

lemma reversePair {r b} (solved : PairCase 8 13 r b) : PairCase 8 13 b r := by
  intro F sy red blue
  let d := blockSizes 8 8 13
  have eq : ∀ i, d i = d (exchange i) := by decide
  have invol : ∀ i, exchange (exchange i) = i := by decide
  have inj : Function.Injective exchange := Function.LeftInverse.injective invol
  let f : Blocks30 d ↪ Blocks30 d :=
    ⟨Sigma.map exchange (fun i => Fin.cast (eq i)),
      inj.sigma_map (fun i => fun _ _ e =>
        Fin.ext (congrArg (fun t : Fin (d (exchange i)) => t.val) e))⟩
  let H := fun x y => exchange (F (f x) (f y))
  have out : BlockHit H := by
    apply solved H (fun x y => congrArg exchange (sy _ _))
    · intro x y ne
      change exchange (F ⟨1,x⟩ ⟨1,y⟩) = _
      rw [blue _ _ ne]
      split <;> rfl
    · intro x y ne
      change exchange (F ⟨0,x⟩ ⟨0,y⟩) = _
      rw [red _ _ ne]
      split <;> rfl
  exact hitMap exchange (by decide) f (fun _ => rfl) (fun _ _ => (invol _).symm) out

/-- Six unordered pairs in the first branch and 27 ordered pairs in the second. -/
public theorem upperOfPairs
    (h13 : ∀ r ∈ masks8, ∀ b ∈ masks8, r ≤ b → PairCase 8 13 r b)
    (h14 : ∀ r ∈ masks8, ∀ b ∈ masks7, PairCase 7 14 r b) :
    UpperBound 3 3 4 30 := by
  apply upperOfNormalGlue
  · intro F sy h
    obtain ⟨r,hr,a⟩ := h 0 (by decide)
    obtain ⟨b,hb,u⟩ := h 1 (by decide)
    have z : PairCase 8 13 r b := by
      rcases Nat.le_total r b with le|le
      · exact h13 r hr b hb le
      · exact reversePair (h13 b hb r hr le)
    exact z F sy a u
  · intro F sy h
    obtain ⟨r,hr,a⟩ := h 0 (by decide)
    obtain ⟨b,hb,u⟩ := h 1 (by decide)
    exact h14 r hr b hb F sy a u

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
