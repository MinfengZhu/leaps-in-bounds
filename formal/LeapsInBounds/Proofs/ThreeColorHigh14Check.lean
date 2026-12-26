module
public import LeapsInBounds.Proofs.ThreeColorHigh14Sat
meta import LeapsInBounds.Proofs.ThreeColorHigh14Sat

namespace LeapsInBounds.Proofs.High14Sat
open Lean Meta Elab Command SatKernel
public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
sat_family Q dis := fun V (h : Inputs V) => h.dis
sat_family Q select := fun V (h : Inputs V) => h.select
sat_family Q fork := fun V (h : Inputs V) => h.fork
sat_family Q cnt0 := fun V (h : Inputs V) => h.cnt0
sat_family Q prev := fun V (h : Inputs V) => h.prev
sat_family Q add := fun V (h : Inputs V) => h.add
sat_family Q skip := fun V (h : Inputs V) => h.skip
sat_family Q high0 := fun V (h : Inputs V) => h.high0
sat_family Q back := fun V (h : Inputs V) => h.back
sat_family Q step := fun V (h : Inputs V) => h.step
sat_family Q goal := fun V (h : Inputs V) => h.goal
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((14*min i j+max i j)*3+c)
  let arm := fun (x c d : Nat) => 2*(588+9*x+3*c+d)
  for i in [0:14] do
    for j in [0:14] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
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
  let count := fun x c i k : Nat => 2*(714+((3*x+c)*15+i)*6+k)
  let high := fun c i k : Nat => 2*(4494+(15*c+i)*8+k)
  for x in [0:14] do
    for c in [0:3] do
      for i in [0:15] do
        for k in [0:6] do
          C := {C with vars := C.vars.push (``Var.cnt, #[x,c,i,k])}
      for k in [0:5] do
        C := {C with lits := C.lits.push #[count x c 0 (k+1)+1], tag := C.tag.push (`cnt0, #[x,c,k])}
        for i in [0:14] do
          let a := count x c (i+1) (k+1)+1
          if k > 0 then
            C := {C with lits := C.lits.push #[a,count x c i k], tag := C.tag.push (`prev, #[x,c,i,k])}
          if x == i then
            C := {C with lits := C.lits.push #[a,count x c i (k+1)], tag := C.tag.push (`skip, #[x,c,k])}
          else
            C := {C with lits := C.lits.push #[a,count x c i (k+1),lit x i c], tag := C.tag.push (`add, #[x,c,i,k])}
  for c in [0:3] do
    for i in [0:15] do
      for k in [0:8] do
        C := {C with vars := C.vars.push (``Var.high, #[c,i,k])}
    for k in [0:7] do
      C := {C with lits := C.lits.push #[high c 0 (k+1)+1], tag := C.tag.push (`high0, #[c,k])}
      for i in [0:14] do
        let a := high c (i+1) (k+1)+1
        if k > 0 then
          C := {C with lits := C.lits.push #[a,high c i k], tag := C.tag.push (`back, #[c,i,k])}
        C := {C with lits := C.lits.push #[a,high c i (k+1),count i c 14 5], tag := C.tag.push (`step, #[c,i,k])}
  C := {C with lits := C.lits.push #[high 0 14 7,high 1 14 7,high 2 14 7], tag := C.tag.push (`goal, #[])}
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.High14Sat
