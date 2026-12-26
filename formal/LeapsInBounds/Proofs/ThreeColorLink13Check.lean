module
public import LeapsInBounds.Proofs.ThreeColorLink13Sat
meta import LeapsInBounds.Proofs.ThreeColorLink13Sat

namespace LeapsInBounds.Proofs.Link13Sat
open Lean Meta Elab Command SatKernel
public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
sat_family Q pick := fun V (h : Inputs V) => h.pick
sat_family Q cap := fun V (h : Inputs V) => h.cap
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((13*min i j+max i j)*3+c)
  for i in [0:13] do
    for j in [0:13] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
  for i in [0:13] do
    for j in [i+1:13] do
      C := {C with lits := C.lits.push #[lit i j 0,lit i j 1,lit i j 2], tag := C.tag.push (`cover, #[i,j])}
      let d := preset i j
      if d < 3 then
        C := {C with lits := C.lits.push #[lit i j d], tag := C.tag.push (`fix, #[i,j])}
      for k in [j+1:13] do
        for c in [0:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i k c+1,lit j k c+1], tag := C.tag.push (`tri, #[i,j,k,c])}
  let low := fun x c : Nat => 2*(507+3*x+c)
  for x in [0:13] do
    for c in [0:3] do
      C := {C with vars := C.vars.push (``Var.low, #[x,c])}
  for x in [1:13] do
    C := {C with lits := C.lits.push #[low x 0,low x 1,low x 2], tag := C.tag.push (`pick, #[x])}
    for c in [0:3] do
      let ok := fun i => i != x && (preset (min i x) (max i x) == 3 || preset (min i x) (max i x) == c)
      for i in [0:13] do
        if !ok i then continue
        for j in [i+1:13] do
          if !ok j then continue
          for k in [j+1:13] do
            if !ok k then continue
            for l in [k+1:13] do
              if !ok l then continue
              C := {C with lits := C.lits.push #[low x c+1, lit x i c+1, lit x j c+1, lit x k c+1, lit x l c+1], tag := C.tag.push (`cap, #[x,c,i,j,k,l])}
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.Link13Sat
