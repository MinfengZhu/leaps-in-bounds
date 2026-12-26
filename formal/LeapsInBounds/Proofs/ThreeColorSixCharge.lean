module
public import LeapsInBounds.Proofs.ThreeColorSixEval
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
@[expose] public def rest (x : Fin 6) := (List.finRange 6).filter (· != x)

@[expose] public def vertex (g : Graph) (x : Fin 6) : ℤ :=
  let t := rest x
  if t.all (fun y => g x y == 2) then
    greenWeight (t.map fun i => 6 ^ (t.filter fun j => i != j && g i j == 2).length).sum
  else 0

@[expose] public def directed (g : Graph) (x y : Fin 6) : ℤ :=
  weight31 (g x y) (((rest x).filter (· != y)).map fun z =>
    key (3*(g x z).val + (g y z).val)).sum

@[expose] public def charge (g : Graph) : ℤ :=
  ((List.finRange 6).map (vertex g)).sum +
  ((List.finRange 6).map fun x => ((rest x).map (directed g x)).sum).sum

@[expose] public def ok (m : ℕ) : Bool :=
  decide (-9000000000000 + total (color m) ≤ charge (color m))
end LeapsInBounds.Proofs.ThreeColorFlag.Six
