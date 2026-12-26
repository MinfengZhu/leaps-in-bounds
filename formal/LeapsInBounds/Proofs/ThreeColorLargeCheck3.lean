module
public import LeapsInBounds.Proofs.ThreeColorLargeSat
meta import LeapsInBounds.Proofs.ThreeColorLargeGen

namespace LeapsInBounds.Proofs.LargeSat
open Lean Meta Elab Command SatKernel

public section
sat_problem Q3 : In3
sat_family Q3 cover := fun V (h : In3 V) => h.cover
sat_family Q3 tri := fun V (h : In3 V) => h.tri
sat_family Q3 fix := fun V (h : In3 V) => h.fix
sat_family Q3 dis := fun V (h : In3 V) => h.dis
sat_family Q3 reject := fun V (h : In3 V) => h.reject
set_option maxHeartbeats 0 in
run_cmd do
  let C ← generate 16 51842713862
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q3) (ns ++ `impossible3) C #[]
end
end LeapsInBounds.Proofs.LargeSat
