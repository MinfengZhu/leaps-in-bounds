module
public import LeapsInBounds.Proofs.ThreeColorLargeSat
meta import LeapsInBounds.Proofs.ThreeColorLargeGen

namespace LeapsInBounds.Proofs.LargeSat
open Lean Meta Elab Command SatKernel

public section
sat_problem Q0 : In0
sat_family Q0 cover := fun V (h : In0 V) => h.cover
sat_family Q0 tri := fun V (h : In0 V) => h.tri
sat_family Q0 fix := fun V (h : In0 V) => h.fix
sat_family Q0 dis := fun V (h : In0 V) => h.dis
sat_family Q0 reject := fun V (h : In0 V) => h.reject
set_option maxHeartbeats 0 in
run_cmd do
  let C ← generate 15 101255430
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q0) (ns ++ `impossible0) C #[]
end
end LeapsInBounds.Proofs.LargeSat
