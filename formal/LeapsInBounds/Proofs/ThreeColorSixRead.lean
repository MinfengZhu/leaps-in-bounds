module
public meta import Lean
public meta import LeapsInBounds.Proofs.ThreeColorPacked31
public import LeapsInBounds.Proofs.ThreeColorSixSound
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six

open Lean Packed31
/- A preorder trace. Branches have three children, survivors use the
next catalog index. Other leaves give a permutation and the first
improved edge, or the vertices of a forbidden clique. -/
meta def permutation (p : Nat) : Nat := Id.run do
  let mut left := [0,1,2,3,4,5]
  let mut code := 0
  for i in [:6] do
    let j := p / [120,24,6,2,1,1][i]! % (6-i)
    code := code + (left[j]! <<< (3*i))
    left := left.eraseIdx j
  return code

meta partial def parseTrace (w k : Nat) : MacroM (Term × Nat × Nat) := do
  let n := w >>> 2
  match w%4 with
  | 0 =>
    let (r,n,i) ← parseTrace n k
    let (b,n,i) ← parseTrace n i
    let (g,n,i) ← parseTrace n i
    return (← `(Trace.branch $r $b $g),n,i)
  | 1 => return (← `(Trace.keep $(quote (k/64)) $(quote (k%64))),n,k+1)
  | 2 => return (← `(Trace.perm $(quote (permutation (n%1024))) $(quote (bits n 10 4))), n >>> 14,k)
  | _ =>
    let xs := (List.range 6).filter n.testBit
    let a := quote xs[0]!
    let b := quote xs[1]!
    let c := quote xs[2]!
    if xs.length = 3 then return (← `(Trace.tri $a $b $c), n >>> 6,k)
    return (← `(Trace.quad $a $b $c $(quote xs[3]!)), n >>> 6,k)

macro "tree% " k:num s:str : term => do
  let (t,_,_) ← parseTrace (unpack s.getString) k.getNat
  return t
end LeapsInBounds.Proofs.ThreeColorFlag.Six
