module
public import LeapsInBounds.Proofs.ThreeColorLargeSat
meta import LeapsInBounds.Proofs.ThreeColorLargeGen

namespace LeapsInBounds.Proofs.LargeSat
open Lean Meta Elab Command SatKernel

public section
sat_problem Q1 : In1
sat_family Q1 cover := fun V (h : In1 V) => h.cover
sat_family Q1 tri := fun V (h : In1 V) => h.tri
sat_family Q1 fix := fun V (h : In1 V) => h.fix
sat_family Q1 dis := fun V (h : In1 V) => h.dis
sat_family Q1 reject := fun V (h : In1 V) => h.reject
set_option maxHeartbeats 0 in
run_cmd do
  let C ← generate 15 33622278
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q1) (ns ++ `impossible1) C #[]
end
end LeapsInBounds.Proofs.LargeSat
