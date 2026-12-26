module
public import LeapsInBounds.Proofs.ThreeColorFull14Sat
meta import LeapsInBounds.Proofs.ThreeColorFull14Sat

namespace LeapsInBounds.Proofs.Full14Sat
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
sat_family Q minimal := fun V (h : Inputs V) => h.minimal
sat_family Q reject := fun V (h : Inputs V) => h.reject
set_option maxHeartbeats 0 in
run_cmd do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((14*min i j+max i j)*3+c)
  for i in [0:14] do
    for j in [0:14] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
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
  for a in [0:3] do
    for b in [0:3] do
      for c in [0:3] do
        for d in [0:3] do
          for t in [0:3] do
            for r in [0:10] do
              if improves a b c d t r then
                C := {C with lits := C.lits.push #[lit 1 9 a+1,lit 1 10 b+1,lit 1 11 c+1,
                  lit 1 12 d+1,lit 1 13 t+1], tag := C.tag.push (`minimal, #[a,b,c,d,t,r])}
                break
  let mut seen : Std.HashSet (Array Nat) := {}
  for k in [0:words.length] do
    let color := template k
    for x in [0:14] do
      let mut orders : Array (List (List Nat)) := #[]
      for side in [0:3] do
        let arm := (List.range 14).filter fun y => color x y == side
        if arm.length != (if side == 2 then 5 else 4) then break
        let perms := (ordersOf arm).filter fun order =>
          (List.range 1).any fun _ =>
            let mask := if side == 2 then 51842713862 else 33622278
            (List.range arm.length).all fun i => (List.range arm.length).all fun j =>
              i == j || (color order[i]! order[j]! == (side+1)%3) == mask.testBit (8*i+j)
        orders := orders.push perms
      if orders.size != 3 then continue
      for a in orders[0]! do
        for b in orders[1]! do
          for g in orders[2]! do
            let p := (x :: (a ++ b ++ g)).foldr (fun y p => 16*p+y) 0
            let f := fun i => color (label p 1) (label p (9+i))
            if (List.range 10).any (improves (f 0) (f 1) (f 2) (f 3) (f 4)) then continue
            let clause := pairs.toArray.map fun (i,j) => lit i j (color (label p i) (label p j))+1
            if seen.contains clause then continue
            seen := seen.insert clause
            C := {C with lits := C.lits.push clause, tag := C.tag.push (`reject, #[p,k])}
  logInfo m!"generated {seen.size} labelings"
  let ns ← getCurrNamespace
  liftTermElabM do refute (ns ++ `Q) (ns ++ `impossible) C #[]
end
end LeapsInBounds.Proofs.Full14Sat
