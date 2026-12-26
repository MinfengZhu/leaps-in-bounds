module
public import LeapsInBounds.Proofs.ThreeColorTarget13
public import LeapsInBounds.Proofs.ThreeColorOrient14
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorGlue30
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorStarSelect
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

/-! Fixed labels for all three blocks after choosing a root in the green link. -/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks ThreeColorRamsey
public inductive StarVertex (b : ℕ) (d : Fin 3 → ℕ) where
  | red (i : Fin 8)
  | blue (i : Fin b)
  | root
  | leaf (i : Fin 3) (u : Fin (d i))

open StarVertex
variable {b g r t : ℕ} {d m : Fin 3 → ℕ}

public def tag : StarVertex b d → Fin 3
  | .red _ => 0
  | .blue _ => 1
  | _ => 2

public def StarCase (b r t : ℕ) (d m : Fin 3 → ℕ) : Prop :=
  ∀ F : StarVertex b d → StarVertex b d → Fin 3,
    (∀ a z, F a z = F z a) →
    (∀ x y, x ≠ y → F (.red x) (.red y) = if bit r x y then 1 else 2) →
    (∀ x y, x ≠ y → F (.blue x) (.blue y) = if bit t x y then 0 else 2) →
    (∀ i u, F .root (.leaf i u) = i) →
    (∀ i u v, u ≠ v → F (.leaf i u) (.leaf i v) =
      if bit (m i) u v then nextColor i else nextColor (nextColor i)) →
    ∃ (i : Fin 3) (U : Finset (StarVertex b d)),
      (∀ a ∈ U, ∀ z ∈ U, a ≠ z → F a z = i) ∧
      (#U = (if i = 2 then 4 else 3) ∨
        (#U = (if i = 2 then 3 else 2) ∧ ∀ a ∈ U, tag a = i))

public def RootCases (b g r t : ℕ) : Prop :=
  ∀ d m : Fin 3 → ℕ, d 0 + d 1 + d 2 = g - 1 →
    (∀ i, 3 ≤ d i ∧ d i ≤ 5) → (∀ i, m i ∈ twoColorMasks (d i)) →
    (g = 13 → 4 ≤ d 0 ∧ 4 ≤ d 1) → (g = 14 → OrientedArms d m) → StarCase b r t d m

abbrev greenV (b g : ℕ) (x : Fin g) : Blocks30 (blockSizes 8 b g) := ⟨2,x⟩

lemma greenNT {F : Blocks30 (blockSizes 8 b g) → Blocks30 (blockSizes 8 b g) → Fin 3}
    (sy : ∀ i j, F i j = F j i) (bad : ¬BlockHit F) :
    NoMonoTri30 (fun i j => F (greenV b g i) (greenV b g j)) := by
  intro x y z xy xz yz h k
  let p := greenV b g
  have inj : Function.Injective p := by
    intro i j e
    exact eq_of_heq (Sigma.mk.inj e).2
  let c := F (p x) (p y)
  have a : F (p x) (p y) = c := rfl
  have u : F (p x) (p z) = c := h.symm
  have v : F (p y) (p z) = c := k.symm
  apply bad
  refine ⟨c,{p x,p y,p z},?_,?_⟩
  · simp only [mem_insert,mem_singleton]
    rintro i (rfl|rfl|rfl) j (rfl|rfl|rfl) ne
    all_goals first | exact (ne rfl).elim | assumption | exact (sy _ _).trans (by assumption)
  · by_cases hc : c = 2
    · right
      simp [hc,inj.ne xy,inj.ne xz,inj.ne yz,p,greenV]
    left
    simp [hc,inj.ne xy,inj.ne xz,inj.ne yz]

lemma starHit {F : Blocks30 (blockSizes 8 b g) → Blocks30 (blockSizes 8 b g) → Fin 3}
    (sy : ∀ a z, F a z = F z a)
    (hr : ∀ x y : Fin 8, x ≠ y → F ⟨0,x⟩ ⟨0,y⟩ = if bit r x y then 1 else 2)
    (ht : ∀ x y : Fin b, x ≠ y → F ⟨1,x⟩ ⟨1,y⟩ = if bit t x y then 0 else 2)
    {x p} (s : Star30 (fun i j => F (greenV b g i) (greenV b g j)) x d m p)
    (solved : StarCase b r t d m) : BlockHit F := by
  let C := fun i j => F (greenV b g i) (greenV b g j)
  let f : StarVertex b d → Blocks30 (blockSizes 8 b g)
    | .red i => ⟨0,i⟩
    | .blue i => ⟨1,i⟩
    | .root => greenV b g x
    | .leaf i u => greenV b g (p i u.val)
  have inj : Function.Injective f := by
    intro a z e
    have sp (i) (u : Fin (d i)) := s.spoke i u.val u.isLt
    cases a <;> cases z <;> simp only [f,greenV] at e <;> try rfl
    all_goals have t := (Sigma.mk.inj e).1
    all_goals try solve | exfalso; revert t; decide
    all_goals have h := eq_of_heq (Sigma.mk.inj e).2
    · exact congrArg red h
    · exact congrArg blue h
    · rename_i i u
      exact ((sp i u).1 h).elim
    · rename_i i u
      exact ((sp i u).1 h.symm).elim
    · rename_i i u j v
      have ij := (sp i u).2.symm.trans ((congrArg (C x) h).trans (sp j v).2)
      subst j
      have uv : u = v := Fin.ext (by by_contra ne; exact s.inj i _ _ u.isLt v.isLt ne h)
      rw [uv]
  let emb : StarVertex b d ↪ Blocks30 (blockSizes 8 b g) := ⟨f,inj⟩
  have tags (a) : (emb a).1 = tag a := by cases a <;> rfl
  obtain ⟨i,U,cl,size⟩ := solved
    (fun a z => F (emb a) (emb z)) (fun _ _ => sy _ _) hr ht
    (fun i u => (s.spoke i u.val u.isLt).2)
    (fun i u v ne => s.inside i _ _ u.isLt v.isLt (fun e => ne (Fin.ext e)))
  refine ⟨i,U.map emb,?_,?_⟩
  · intro a ha z hz ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact cl u hu v hv (fun e => ne (congrArg emb e))
  · rw [card_map]
    rcases size with h|⟨h,tg⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    exact (tags u).trans (tg u hu)

lemma solveRoot (sz : g = 13 ∨ g = 14) (cases : RootCases b g r t) : PairCase b g r t := by
  intro F sy hr ht
  by_contra bad
  let C := fun i j => F (greenV b g i) (greenV b g j)
  have nt : NoMonoTri30 C := greenNT sy bad
  have symm : ∀ i j, C i j = C j i := fun _ _ => sy _ _
  have sel : ∃ x d m p, Star30 C x d m p ∧ (∀ i, 3 ≤ d i) ∧
      (g = 13 → 4 ≤ d 0 ∧ 4 ≤ d 1) ∧ (g = 14 → OrientedArms d m) := by
    rcases sz with h|h
    · subst g
      obtain ⟨x,d,m,p,s,a,u,z⟩ := target13 symm nt
      refine ⟨x,d,m,p,s,?_,fun _ => ⟨a,u⟩,by omega⟩
      intro i
      have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
      rcases split3 i with rfl|rfl|rfl <;> omega
    · subst g
      obtain ⟨x,d,m,p,s,q⟩ := orient14 symm nt
      refine ⟨x,d,m,p,s,?_,by omega,fun _ => q⟩
      intro i
      have a := s.range 0
      have u := s.range 1
      have z := s.range 2
      have sum := s.sizes
      have split3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
      rcases split3 i with rfl|rfl|rfl <;> omega
  obtain ⟨x,d,m,p,s,l,tgt,q⟩ := sel
  exact bad (starHit sy hr ht s
    (cases d m s.sizes (fun i => ⟨l i,(s.range i).2⟩) s.mask tgt q))

public theorem upperOfRoots
    (h13 : ∀ r ∈ masks8, ∀ t ∈ masks8, r ≤ t → RootCases 8 13 r t)
    (h14 : ∀ r ∈ masks8, ∀ t ∈ masks7, RootCases 7 14 r t) :
    UpperBound 3 3 4 30 :=
  upperOfPairs (fun r hr t ht le => solveRoot (.inl rfl) (h13 r hr t ht le))
    (fun r hr t ht => solveRoot (.inr rfl) (h14 r hr t ht))

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
