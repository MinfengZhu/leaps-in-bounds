module
public import LeapsInBounds.Proofs.ThreeColorLargeSat
meta import LeapsInBounds.Proofs.ThreeColorLargeSat

namespace LeapsInBounds.Proofs.LargeSat
open Lean Meta Elab Command SatKernel
private meta def ordersOf (a : List Nat) : List (List Nat) :=
  a.foldr (fun i rows => rows.flatMap fun row =>
    (List.range (row.length+1)).map fun j => row.take j ++ [i] ++ row.drop j) [[]]

public section
meta def generate (n m : Nat) : CommandElabM Cnf := do
  let mut C : Cnf := {}
  let lit := fun i j c : Nat => 2*((n*min i j+max i j)*3+c)
  for i in [0:n] do
    for j in [0:n] do
      for c in [0:3] do
        C := {C with vars := C.vars.push (``Var.e, #[i,j,c])}
  for i in [0:n] do
    for j in [i+1:n] do
      C := {C with lits := C.lits.push #[lit i j 0,lit i j 1,lit i j 2], tag := C.tag.push (`cover, #[i,j])}
      for c in [0:3] do
        for d in [c+1:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i j d+1], tag := C.tag.push (`dis, #[i,j,c,d])}
      let d := preset m i j
      if d < 3 then
        C := {C with lits := C.lits.push #[lit i j d], tag := C.tag.push (`fix, #[i,j])}
      for k in [j+1:n] do
        for c in [0:3] do
          C := {C with lits := C.lits.push #[lit i j c+1,lit i k c+1,lit j k c+1], tag := C.tag.push (`tri, #[i,j,k,c])}
  let mut seen : Std.HashSet (Array Nat) := {}
  for z in [0:2] do
   for k in [0:6] do
    let color := fun i j => tint k (template n z i j)
    for x in [0:n] do
      let mut orders : Array (List (List Nat)) := #[]
      for side in [0:3] do
        let arm := (List.range n).filter fun y => color x y == side
        if arm.length != (if side == 2 then n-11 else 5) then break
        let mask := if side == 2 then m else 51842713862
        let perms := (ordersOf arm).filter fun order =>
          (List.range arm.length).all fun i => (List.range arm.length).all fun j =>
            i == j || (color order[i]! order[j]! == (side+1)%3) == mask.testBit (8*i+j)
        orders := orders.push perms
      if orders.size != 3 then continue
      for a in orders[0]! do
        for b in orders[1]! do
          for g in orders[2]! do
            let p := (x :: (a ++ b ++ g)).foldr (fun y p => 16*p+y) 0
            let clause := (pairs n).toArray.map fun (i,j) => lit i j (color (label n p i) (label n p j))+1
            if seen.contains clause then continue
            seen := seen.insert clause
            C := {C with lits := C.lits.push clause, tag := C.tag.push (`reject, #[z,p,k])}
  logInfo m!"generated {seen.size} labelings"
  return C

end
end LeapsInBounds.Proofs.LargeSat
