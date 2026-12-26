module
public import LeapsInBounds.Proofs.ThreeColorLocalSat
meta import LeapsInBounds.Proofs.ThreeColorLocalSat

namespace LeapsInBounds.Proofs.BatchLocalSat
open Lean Meta Elab Command SatKernel
public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((15*i+j)*3+c)
  for i in [0:15] do
    for j in [0:15] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
  for i in [0:15] do
    for j in [i+1:15] do
      C := {C with lits := C.lits.push #[lit i j 0,lit i j 1,lit i j 2], tag := C.tag.push (`cover, #[i,j])}
      let d := preset i j
      if d < 3 then
        C := {C with lits := C.lits.push #[lit i j d], tag := C.tag.push (`fix, #[i,j])}
      for k in [j+1:15] do
        for c in [0:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i k c+1,lit j k c+1], tag := C.tag.push (`tri, #[i,j,k,c])}
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.BatchLocalSat
