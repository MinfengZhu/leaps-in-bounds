module
public import LeapsInBounds.Proofs.ThreeColor31Masks
public meta import Lean
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
open Lean Elab Command in
elab "checkMasks " first:num : command => do
  for i in [first.getNat:66:8] do
    let t := mkIdent (.mkSimple s!"num14_{i}")
    let j := quote i
    elabCommand (← `(public theorem $t : score 14 ((masks31 14).getD $j 0) ≤ linkCap 14 := by decide +kernel))
end LeapsInBounds.Proofs.ThreeColorFlag.Links
