module
public import LeapsInBounds.Proofs.ThreeColorFlagWeights
import all LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlagCount
import all LeapsInBounds.Proofs.ThreeColorFlagFast
import all LeapsInBounds.Proofs.ThreeColorFlagWeights

namespace LeapsInBounds.Proofs.ThreeColorFlag
public section
@[expose] def grid (aa ab ac ba bb bc ca cb cc : ℕ) (n : ℕ) : ℕ :=
  if n < 3 then (if n = 0 then aa else if n = 1 then ab else ac)
  else if n < 6 then (if n = 3 then ba else if n = 4 then bb else bc)
  else if n = 6 then ca else if n = 7 then cb else cc

@[expose] def build (c : Fin 3) (a b d e i j k t : ℕ) : ℕ → ℕ :=
  if c = 0 then
    grid 0 i (a-1-i) j t (b-j-t) (d-1-j) (e-i-t) (30-a-b-(d-1-j)-(e-i-t))
  else if c = 1 then
    grid t j (a-j-t) i 0 (b-1-i) (d-i-t) (e-1-j) (30-a-b-(e-1-j)-(d-i-t))
  else
    grid t (a-j-t) j (d-i-t) (b-(d-i-t)-(29-d-e-k-j)) (29-d-e-k-j)
      i (29-a-b-k-i) k

@[expose] def valid (c : Fin 3) (a b d e : ℕ) (m : ℕ → ℕ) : Bool :=
  let r := if c = 0 then 1 else 0
  let s := if c = 1 then 1 else 0
  let u := if c = 2 then 1 else 0
  (m 0 + m 1 + m 2 + r == a) && (m 3 + m 4 + m 5 + s == b) &&
  (m 0 + m 3 + m 6 + r == d) && (m 1 + m 4 + m 7 + s == e) &&
  (m 6 + m 7 + m 8 + u + a + b == 30) && (m 2 + m 5 + m 8 + u + d + e == 30) &&
  (if c = 0 then (m 0 == 0 && m 1 ≤ 3 && m 3 ≤ 3 && m 2 ≤ 5 && m 6 ≤ 5)
   else if c = 1 then (m 4 == 0 && m 1 ≤ 3 && m 3 ≤ 3 && m 5 ≤ 5 && m 7 ≤ 5)
   else (m 2 ≤ 5 && m 5 ≤ 5 && m 6 ≤ 5 && m 7 ≤ 5 && m 8 ≤ 5))

@[expose] def flipGrid (m : ℕ → ℕ) : ℕ → ℕ :=
  grid (m 0) (m 3) (m 6) (m 1) (m 4) (m 7) (m 2) (m 5) (m 8)

@[expose] def run (c : Fin 3) (m : ℕ → ℕ) : ℤ :=
  quick m key (weight31 c) [0,1,2,3,4,5,6,7,8] 4 0

@[expose] def checkGrid (c : Fin 3) (a b d e i j k t : ℕ) : Bool :=
  let m := build c a b d e i j k t
  if valid c a b d e m then
    decide (run c m + run c (flipGrid m) ≤ 2 * price c + 1047259950390)
  else true

@[expose] def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => below f n && f n

theorem below_ok {f : ℕ → Bool} {n x : ℕ} (h : below f n = true) (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below,Bool.and_eq_true] at h
    by_cases e : x = n
    · exact e.symm ▸ h.2
    exact ih h.1 (by omega)

@[expose] def block (c : Fin 3) (a b d e : ℕ) : Bool :=
  let l := if c = 2 then 3 else 0
  let r := if c = 2 then 3 else 4
  let u := if c = 2 then 3 else 1
  below (fun i => below (fun j => below (fun k =>
    below (checkGrid c a b d e (i+l) (j+l) (k+l)) 9) u) r) r

end
end LeapsInBounds.Proofs.ThreeColorFlag
