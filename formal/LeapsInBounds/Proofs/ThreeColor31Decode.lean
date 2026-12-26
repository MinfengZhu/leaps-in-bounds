module
public meta import LeapsInBounds.Proofs.ThreeColorPacked31
public import LeapsInBounds.Proofs.ThreeColorPacked31
namespace LeapsInBounds.Proofs.Packed31
open Lean

/- Decode upper triangles in order of increasing larger endpoint.
The six-vertex words are delta-coded in groups of 64. -/
public meta def triangle (n diag code : Nat) : Nat := Id.run do
  let mut u := code
  let mut m := 0
  for a in [:n] do
    let j := n-1-a
    m := m + (diag <<< (2*(n*j+j)))
    for b in [:j] do
      let i := j-1-b
      m := m + ((u%3) <<< (2*(n*i+j))) + ((u%3) <<< (2*(n*j+i)))
      u := u/3
  return m

macro "matrices% " s:str : term => do
  let data := unpack s.getString
  return quote ((List.range 527).map fun i => triangle 14 3 (bits data (145*i) 145))

macro "graphs% " s:str : term => do
  let mut a := unpack s.getString
  let mut x := 0
  let mut out := #[]
  while a != 0 do
    let k := a%8
    let w := if k = 0 then 24 else k
    x := x + bits a 3 w
    out := out.push (triangle 6 0 x)
    a := a >>> (3+w)
  return quote out.toList

macro "witnesses% " s:str : term => do
  let a := unpack s.getString
  let mut out : Array (List (Nat × Nat)) := #[]
  for i in [:22] do
    out := out.push ((List.range 3).map fun j =>
      let o := (3*i+j)*63
      (bits a o 7, bits a (o+7) 56))
  return quote out.toList
end LeapsInBounds.Proofs.Packed31
