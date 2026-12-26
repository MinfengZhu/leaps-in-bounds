module
public meta import Lean
public import Lean
namespace LeapsInBounds.Proofs.Packed31
open Lean
/- Numeric data use little-endian six-bit digits starting at ASCII 48.
The vertical bar encodes the backslash digit. Macros only generate
numerals and lookup expressions. The kernel verifies every bound. -/
public meta def unpack (s : String) : Nat :=
  s.toList.foldr (fun c n => 64*n + (if c == '|' then 44 else c.toNat-48)) 0

public meta def bits (n i w : Nat) := (n >>> i) % 2^w

public meta partial def table (v : Array Nat) (x : Term) (lo hi : Nat) : MacroM Term := do
  if hi ≤ lo+1 then return quote v[lo]!
  let m := (lo+hi)/2
  let a ← table v x lo m
  let b ← table v x m hi
  `(if $x < $(quote m) then $a else $b)

public meta def weights (s : String) : Array Nat := Id.run do
  let mut v := Array.replicate 200 0
  let mut n := unpack s
  while n != 0 do
    let i := n % 8192
    v := v.set! (i/32) (v[i/32]! + ((bits n 13 64) <<< (64*(i%32))))
    n := n >>> 77
  return v

public meta def factors (s : String) : Array Nat := Id.run do
  let n := unpack s
  let mut t := 86
  let mut v := Array.replicate 81 0
  for k in [:n%32] do
    let w := bits n t 5
    t := t + 5
    for i in [:81] do
      if n.testBit (5+i) then
        let c := bits n t w
        v := v.set! i (v[i]! + (c <<< (17*k)))
        t := t+w
  return v

macro "weights% " x:ident s:str : term => table (weights s.getString) x 0 200
macro "factors% " x:ident s:str : term => table (factors s.getString) x 0 81
end LeapsInBounds.Proofs.Packed31
