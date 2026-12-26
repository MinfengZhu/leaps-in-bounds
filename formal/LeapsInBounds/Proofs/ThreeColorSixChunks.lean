module
public import LeapsInBounds.Proofs.ThreeColorSixData
public meta import Lean
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six

public theorem join (l : List ℕ) (a : (l.take 8).all ok = true)
    (b : (l.drop 8).all ok = true) : l.all ok = true := by
  simpa only [List.take_append_drop] using
    (show (l.take 8 ++ l.drop 8).all ok = true by rw [List.all_append,a,b];rfl)

open Lean Elab Command in
elab "checkBlocks " lo:num : command => do
  for i in [lo.getNat:lo.getNat+4] do
    let name := mkIdent (.mkSimple s!"check{i}")
    let block := mkIdent (.mkSimple s!"block{i}")
    let mut tail : Term := block
    let mut proofs : Array Ident := #[]
    for k in [:8] do
      let t := mkIdent (.mkSimple s!"part{i}_{k}")
      elabCommand (← `(private theorem $t : (($tail : List ℕ).take 8).all ok = true := by decide +kernel))
      proofs := proofs.push t
      tail ← `(List.drop 8 $tail)
    let mut proof ← `(show ($tail : List ℕ).all ok = true by decide +kernel)
    for t in proofs.reverse do
      proof ← `(join _ $t $proof)
    elabCommand (← `(public theorem $name : ($block : List ℕ).all ok = true := $proof))
end LeapsInBounds.Proofs.ThreeColorFlag.Six
