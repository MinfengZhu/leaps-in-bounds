module
import all LeapsInBounds.Proofs.ThreeColorLeanBase31
public import LeapsInBounds.Proofs.ThreeColorFlagBounds
import all LeapsInBounds.Proofs.ThreeColorFlagBounds
import all LeapsInBounds.Proofs.ThreeColorFlagCover
import all LeapsInBounds.Proofs.ThreeColorFlag31
import LeapsInBounds.Proofs.Flag31.Row068
import LeapsInBounds.Proofs.Flag31.Row077
import LeapsInBounds.Proofs.Flag31.Row078
import LeapsInBounds.Proofs.Flag31.Row086
import LeapsInBounds.Proofs.Flag31.Row087
import LeapsInBounds.Proofs.Flag31.Row088
import LeapsInBounds.Proofs.Flag31.Row168
import LeapsInBounds.Proofs.Flag31.Row177
import LeapsInBounds.Proofs.Flag31.Row178
import LeapsInBounds.Proofs.Flag31.Row186
import LeapsInBounds.Proofs.Flag31.Row187
import LeapsInBounds.Proofs.Flag31.Row188
import LeapsInBounds.Proofs.Flag31.Row268
import LeapsInBounds.Proofs.Flag31.Row277
import LeapsInBounds.Proofs.Flag31.Row278
import LeapsInBounds.Proofs.Flag31.Row286
import LeapsInBounds.Proofs.Flag31.Row287
import LeapsInBounds.Proofs.Flag31.Row288

/-!
## The edge inequality for order 31

Each endpoint has one of six pairs of red and blue degrees. For each
of the three edge colors the imported blocks exhaust the feasible
color-pair matrices, in both orientations.
-/
open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag
open ThreeColorRamseyRecurrence

lemma degrees {a b : ℕ} (ha : a ≤ 8) (hb : b ≤ 8) (h : 14 ≤ a+b) :
    (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨
    (a = 8 ∧ b = 6) ∨ (a = 8 ∧ b = 7) ∨ (a = 8 ∧ b = 8) := by omega

set_option maxHeartbeats 2000000 in
theorem allBlocks (c : Fin 3) (a b d e : ℕ)
    (ha : a ≤ 8) (hb : b ≤ 8) (h : 14 ≤ a+b)
    (hd : d ≤ 8) (he : e ≤ 8) (k : 14 ≤ d+e) :
    block c a b d e = true := by
  have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cs c with rfl|rfl|rfl <;>
    rcases degrees ha hb h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases degrees hd he k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok06868
  · exact ok06877
  · exact ok06878
  · exact ok06886
  · exact ok06887
  · exact ok06888
  · exact ok07768
  · exact ok07777
  · exact ok07778
  · exact ok07786
  · exact ok07787
  · exact ok07788
  · exact ok07868
  · exact ok07877
  · exact ok07878
  · exact ok07886
  · exact ok07887
  · exact ok07888
  · exact ok08668
  · exact ok08677
  · exact ok08678
  · exact ok08686
  · exact ok08687
  · exact ok08688
  · exact ok08768
  · exact ok08777
  · exact ok08778
  · exact ok08786
  · exact ok08787
  · exact ok08788
  · exact ok08868
  · exact ok08877
  · exact ok08878
  · exact ok08886
  · exact ok08887
  · exact ok08888
  · exact ok16868
  · exact ok16877
  · exact ok16878
  · exact ok16886
  · exact ok16887
  · exact ok16888
  · exact ok17768
  · exact ok17777
  · exact ok17778
  · exact ok17786
  · exact ok17787
  · exact ok17788
  · exact ok17868
  · exact ok17877
  · exact ok17878
  · exact ok17886
  · exact ok17887
  · exact ok17888
  · exact ok18668
  · exact ok18677
  · exact ok18678
  · exact ok18686
  · exact ok18687
  · exact ok18688
  · exact ok18768
  · exact ok18777
  · exact ok18778
  · exact ok18786
  · exact ok18787
  · exact ok18788
  · exact ok18868
  · exact ok18877
  · exact ok18878
  · exact ok18886
  · exact ok18887
  · exact ok18888
  · exact ok26868
  · exact ok26877
  · exact ok26878
  · exact ok26886
  · exact ok26887
  · exact ok26888
  · exact ok27768
  · exact ok27777
  · exact ok27778
  · exact ok27786
  · exact ok27787
  · exact ok27788
  · exact ok27868
  · exact ok27877
  · exact ok27878
  · exact ok27886
  · exact ok27887
  · exact ok27888
  · exact ok28668
  · exact ok28677
  · exact ok28678
  · exact ok28686
  · exact ok28687
  · exact ok28688
  · exact ok28768
  · exact ok28777
  · exact ok28778
  · exact ok28786
  · exact ok28787
  · exact ok28788
  · exact ok28868
  · exact ok28877
  · exact ok28878
  · exact ok28886
  · exact ok28887
  · exact ok28888

public theorem edgeBound31 (C : Coloring) (h : Avoids31 C) (x y : V) (ne : x ≠ y) :
    edgeSum x y (tablePattern weight31 C) ≤ 2 * price (edgeColor C x y) + 1047259950390 := by
  obtain ⟨a,b,_,t,q⟩ := goodDegrees C h.1 h.2.1 h.2.2 x
  obtain ⟨d,e,_,u,r⟩ := goodDegrees C h.1 h.2.1 h.2.2 y
  rw [evalBoth,flipEval C x y,normalEval]
  exact blockSound a b d e (validMatrix C h x y ne)
    (allBlocks _ _ _ _ _ a b (by omega) d e (by omega))

end LeapsInBounds.Proofs.ThreeColorFlag
