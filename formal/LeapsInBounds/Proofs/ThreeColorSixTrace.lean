module
public import LeapsInBounds.Proofs.ThreeColorSixData
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
set_option maxHeartbeats 0
set_option maxRecDepth 4096

public abbrev X := Fin 6
@[expose] public def edges : List (X × X) := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]
@[expose] public def ends (i : ℕ) := edges.getD i (0,0)
@[expose] public def ix (x y : X) :=
  let j := max x.val y.val
  j * (j-1) / 2 + min x.val y.val
@[expose] public def digit (g : Graph) (i : ℕ) := (g (ends i).1 (ends i).2).val
@[expose] public def word (g : Graph) := (List.range 15).map (digit g)
@[expose] public def point (n : ℕ) : X := ⟨n%6,by omega⟩
@[expose] public def move (p : ℕ) (x : X) := point ((p >>> (3*x.val)) % 8)
@[expose] public def atEdge (l : List ℕ) (x y : X) := l.getD (ix x y) 3
@[expose] public def permEdge (l : List ℕ) (p i : ℕ) :=
  atEdge l (move p (ends i).1) (move p (ends i).2)
@[expose] public def blocks : List (List ℕ) := [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47, block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71, block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83, block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95]
@[expose] public def lookup (b i : ℕ) := (blocks.getD b []).getD i 0

public inductive Trace where
  | branch (r b g : Trace)
  | keep (b i : ℕ)
  | tri (x y z : X)
  | quad (x y z w : X)
  | perm (p i : ℕ)

@[expose] public def test : Trace → List ℕ → Bool
  | .branch r b g,l => test r (l ++ [0]) && test b (l ++ [1]) && test g (l ++ [2])
  | .keep b i,l => b < blocks.length && i < (blocks.getD b []).length &&
      l == word (color (lookup b i)) &&
      decide (∀ x y : X, color (lookup b i) x y = color (lookup b i) y x)
  | .tri x y z,l =>
      x != y && x != z && y != z && atEdge l x y < 2 &&
      atEdge l x y == atEdge l x z && atEdge l x y == atEdge l y z
  | .quad x y z w,l =>
      x != y && x != z && x != w && y != z && y != w && z != w &&
      atEdge l x y == 2 && atEdge l x z == 2 && atEdge l x w == 2 &&
      atEdge l y z == 2 && atEdge l y w == 2 && atEdge l z w == 2
  | .perm p i,l =>
      decide (∀ x y : X, move p x = move p y → x = y) &&
      i < 15 && l.getD i 3 < 3 && permEdge l p i < l.getD i 3 &&
      (List.range i).all (fun j => l.getD j 3 < 3 && permEdge l p j == l.getD j 3)

end LeapsInBounds.Proofs.ThreeColorFlag.Six
