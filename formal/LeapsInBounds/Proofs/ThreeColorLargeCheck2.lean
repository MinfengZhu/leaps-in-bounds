module
public import LeapsInBounds.Proofs.ThreeColorLargeSat
meta import LeapsInBounds.Proofs.ThreeColorLargeGen

namespace LeapsInBounds.Proofs.LargeSat
open Lean Meta Elab Command SatKernel

public section
sat_problem Q2 : In2
sat_family Q2 cover := fun V (h : In2 V) => h.cover
sat_family Q2 tri := fun V (h : In2 V) => h.tri
sat_family Q2 fix := fun V (h : In2 V) => h.fix
sat_family Q2 dis := fun V (h : In2 V) => h.dis
sat_family Q2 reject := fun V (h : In2 V) => h.reject
set_option maxHeartbeats 0 in
run_cmd do
  let C ← generate 15 67633410
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q2) (ns ++ `impossible2) C #[]
end
end LeapsInBounds.Proofs.LargeSat
