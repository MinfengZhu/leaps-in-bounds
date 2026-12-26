module
public import LeapsInBounds.Proofs.ThreeColorSquareSat
meta import LeapsInBounds.Proofs.ThreeColorSquareSat

namespace LeapsInBounds.Proofs.SquareSat
open Lean Meta Elab Command SatKernel
public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
sat_family Q dis := fun V (h : Inputs V) => h.dis
sat_family Q pick := fun V (h : Inputs V) => h.pick
sat_family Q useMask := fun V (h : Inputs V) => h.useMask
sat_family Q select := fun V (h : Inputs V) => h.select
sat_family Q fork := fun V (h : Inputs V) => h.fork
sat_family Q lower := fun V (h : Inputs V) => h.lower
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((14*min i j+max i j)*3+c)
  let mask := fun (s k : Nat) => 2*(588+3*s+k)
  let arm := fun (x c d : Nat) => 2*(597+9*x+3*c+d)
  for i in [0:14] do
    for j in [0:14] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
  for s in [0:3] do
    for k in [0:3] do
      C := {C with vars := C.vars.push (``Var.mask, #[s,k])}
  for x in [0:14] do
    for c in [0:3] do
      for d in [0:3] do
        C := {C with vars := C.vars.push (``Var.arm, #[x,c,d])}
  for i in [0:14] do
    for j in [i+1:14] do
      C := {C with lits := C.lits.push #[lit i j 0,lit i j 1,lit i j 2], tag := C.tag.push (`cover, #[i,j])}
      for c in [0:3] do
        for d in [c+1:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i j d+1], tag := C.tag.push (`dis, #[i,j,c,d])}
      let d := preset i j
      if d < 3 then
        C := {C with lits := C.lits.push #[lit i j d], tag := C.tag.push (`fix, #[i,j])}
      for k in [j+1:14] do
        for c in [0:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i k c+1,lit j k c+1], tag := C.tag.push (`tri, #[i,j,k,c])}
  for s in [1:3] do
    C := {C with lits := C.lits.push #[mask s 0,mask s 1,mask s 2], tag := C.tag.push (`pick, #[s])}
    for k in [0:3] do
      for i in [0:4] do
        for j in [i+1:4] do
          C := {C with lits := C.lits.push #[mask s k+1,lit (start s+i) (start s+j) (entry s k i j)], tag := C.tag.push (`useMask, #[s,k,i,j])}
  let possible := fun i j c =>
    let a := preset (min i j) (max i j)
    a == 3 || a == c
  for x in [0:14] do
    C := {C with lits := C.lits.push #[arm x 0 1,arm x 0 2,arm x 1 0,arm x 1 2,arm x 2 0,arm x 2 1], tag := C.tag.push (`select, #[x])}
    for c in [0:3] do
      for d in [0:3] do
        if c == d then continue
        for i in [0:14] do
          if i == x || !possible x i c then continue
          for j in [0:14] do
            if j == x || i == j || !possible x j c || !possible i j d then continue
            for k in [j+1:14] do
              if k == x || i == k || !possible x k c || !possible i k d then continue
              C := {C with lits := C.lits.push #[arm x c d+1,lit x i c+1,lit x j c+1,lit x k c+1,lit i j d+1,lit i k d+1], tag := C.tag.push (`fork, #[x,c,d,i,j,k])}
      for a in [0:14] do
        for b in [a+1:14] do
          for z in [b+1:14] do
            if a == x || b == x || z == x then continue
            let ys := outside x a b z
            if ys.any (fun y => preset (min x y) (max x y) == c) then continue
            C := {C with lits := C.lits.push (ys.toArray.map fun y => lit x y c), tag := C.tag.push (`lower, #[x,c,a,b,z])}
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.SquareSat
