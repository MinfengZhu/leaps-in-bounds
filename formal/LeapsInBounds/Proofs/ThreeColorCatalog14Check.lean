module
public import LeapsInBounds.Proofs.ThreeColorCatalog14Sat
meta import LeapsInBounds.Proofs.ThreeColorCatalog14Sat

namespace LeapsInBounds.Proofs.Catalog14Sat
open Lean Meta Elab Command SatKernel
private meta def ordersOf (a : List Nat) : List (List Nat) :=
  a.foldr (fun i rows => rows.flatMap fun row =>
    (List.range (row.length+1)).map fun j => row.take j ++ [i] ++ row.drop j) [[]]

public section
sat_problem Q : Inputs
sat_family Q cover := fun V (h : Inputs V) => h.cover
sat_family Q tri := fun V (h : Inputs V) => h.tri
sat_family Q fix := fun V (h : Inputs V) => h.fix
sat_family Q dis := fun V (h : Inputs V) => h.dis
sat_family Q select := fun V (h : Inputs V) => h.select
sat_family Q fork := fun V (h : Inputs V) => h.fork
sat_family Q reject := fun V (h : Inputs V) => h.reject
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
  -- Only the matching representatives need clauses. Completeness of
  -- this generator is checked by the refutation itself.
  let mut count := 0
  for k in [0:6] do
    let color := fun i j => tint k (template i j)
    for x in [0:14] do
      let mut orders : Array (List (List Nat)) := #[]
      for side in [0:3] do
        let arm := (List.range 14).filter fun y => color x y == side
        if arm.length != (if side == 2 then 3 else 5) then break
        let perms := (ordersOf arm).filter fun order =>
          (List.range 1).any fun _ =>
            let mask := if side == 2 then 258 else 51842713862
            (List.range arm.length).all fun i => (List.range arm.length).all fun j =>
              i == j || (color order[i]! order[j]! == (side+1)%3) == mask.testBit (8*i+j)
        orders := orders.push perms
      if orders.size != 3 then continue
      for a in orders[0]! do
        for b in orders[1]! do
          for g in orders[2]! do
            let p := (x :: (a ++ b ++ g)).foldr (fun y p => 16*p+y) 0
            let clause := pairs.toArray.map fun (i,j) => lit i j (color (label p i) (label p j))+1
            C := {C with lits := C.lits.push clause, tag := C.tag.push (`reject, #[p,k])}
            count := count + 1
  logInfo m!"generated {count} labelings"
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.Catalog14Sat
