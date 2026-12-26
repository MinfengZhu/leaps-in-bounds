module
public import LeapsInBounds.Proofs.ThreeColorSixEval
import all LeapsInBounds.Proofs.ThreeColorSixEval
import all LeapsInBounds.Proofs.ThreeColorLocalSix
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
public abbrev Four := Fin 6 × Fin 6 × Fin 6 × Fin 6
@[expose] public def front (t : Order) : Four := (t.1,t.2.1,t.2.2.1,t.2.2.2.1)
@[expose] public def last (t : Order) := t.2.2.2.2
@[expose] public def distinct (p : Four) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
  p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2
instance (p : Four) : Decidable (distinct p) := by unfold distinct; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 4096

public lemma orderNodup : (orders.map front).Nodup := by decide +kernel

public lemma exhaust : ∀ a b c d : Fin 6, distinct (a,b,c,d) → (a,b,c,d) ∈ orders.map front :=
  by decide +kernel

public lemma orderFacts : ∀ t ∈ orders, distinct (front t) ∧ (last t).1 ≠ (last t).2 ∧
    ∀ i : Fin 6, i ≠ (front t).1 ∧ i ≠ (front t).2.1 ∧ i ≠ (front t).2.2.1 ∧
      i ≠ (front t).2.2.2 ↔ i = (last t).1 ∨ i = (last t).2 := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag.Six
