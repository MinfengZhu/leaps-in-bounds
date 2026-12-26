module
public import LeapsInBounds.Proofs.ThreeColorTarget13Sat
meta import LeapsInBounds.Proofs.ThreeColorTarget13Sat

namespace LeapsInBounds.Proofs.Target13Sat
open Lean Meta Elab Command SatKernel
public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
sat_family Q dis := fun V (h : Inputs V) => h.dis
sat_family Q pick := fun V (h : Inputs V) => h.pick
sat_family Q useMask := fun V (h : Inputs V) => h.useMask
sat_family Q choose := fun V (h : Inputs V) => h.choose
sat_family Q cap := fun V (h : Inputs V) => h.cap
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((13*min i j+max i j)*3+c)
  let mask := fun (s k : Nat) => 2*(507+3*s+k)
  for i in [0:13] do
    for j in [0:13] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
  for s in [0:3] do
    for k in [0:3] do
      C := {C with vars := C.vars.push (``Var.mask, #[s,k])}
  for i in [0:13] do
    for j in [i+1:13] do
      C := {C with lits := C.lits.push #[lit i j 0,lit i j 1,lit i j 2], tag := C.tag.push (`cover, #[i,j])}
      for c in [0:3] do
        for d in [c+1:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i j d+1], tag := C.tag.push (`dis, #[i,j,c,d])}
      let d := preset i j
      if d < 3 then
        C := {C with lits := C.lits.push #[lit i j d], tag := C.tag.push (`fix, #[i,j])}
      for k in [j+1:13] do
        for c in [0:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i k c+1,lit j k c+1], tag := C.tag.push (`tri, #[i,j,k,c])}
  for s in [1:3] do
    C := {C with lits := C.lits.push #[mask s 0,mask s 1,mask s 2], tag := C.tag.push (`pick, #[s])}
    for k in [0:3] do
      let size := if s == 1 then 4 else 3
      for i in [0:size] do
        for j in [i+1:size] do
          C := {C with lits := C.lits.push #[mask s k+1,lit (start s+i) (start s+j) (entry s k i j)], tag := C.tag.push (`useMask, #[s,k,i,j])}
  let low := fun x c : Nat => 2*(516+3*x+c)
  for x in [0:13] do
    for c in [0:3] do
      C := {C with vars := C.vars.push (``Var.low, #[x,c])}
  for x in [1:13] do
    C := {C with lits := C.lits.push #[low x 1,low x 2], tag := C.tag.push (`choose, #[x])}
    for c in [1:3] do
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
end LeapsInBounds.Proofs.Target13Sat
