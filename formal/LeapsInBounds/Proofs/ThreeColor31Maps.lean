module
import Mathlib.Tactic.FinCases
public import LeapsInBounds.Proofs.ThreeColor31Maps0
public import LeapsInBounds.Proofs.ThreeColor31Maps1
public import LeapsInBounds.Proofs.ThreeColor31Maps2
public import LeapsInBounds.Proofs.ThreeColor31Maps3
public import LeapsInBounds.Proofs.ThreeColor31Maps4
public import LeapsInBounds.Proofs.ThreeColor31Maps5
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096

public theorem mapsAll14 (k : ℕ) (hk : k < 528) : ∃ L, Checked 14 k L := by
  have all : ∀ b : Fin 24, ∀ i : Fin 22, ∃ L, Checked 14 (22*b.val+i.val) L := by
    intro b
    fin_cases b
    · exact maps0
    · exact maps1
    · exact maps2
    · exact maps3
    · exact maps4
    · exact maps5
    · exact maps6
    · exact maps7
    · exact maps8
    · exact maps9
    · exact maps10
    · exact maps11
    · exact maps12
    · exact maps13
    · exact maps14
    · exact maps15
    · exact maps16
    · exact maps17
    · exact maps18
    · exact maps19
    · exact maps20
    · exact maps21
    · exact maps22
    · exact maps23
  have h := all ⟨k/22,by omega⟩ ⟨k%22,by omega⟩
  change ∃ L, Checked 14 (22*(k/22)+k%22) L at h
  rwa [show 22*(k/22)+k%22 = k by omega] at h
public theorem maps15_0 : ∃ L, Checked 15 0 L := by
  exact ⟨[(0, 605679851735888400), (0, 147089976448563045), (0, 163945278390327960)],by decide +kernel⟩
public theorem maps15_1 : ∃ L, Checked 15 1 L := by
  exact ⟨[(0, 609847126214849040), (0, 183997793011804005), (0, 91694297798073240)],by decide +kernel⟩
public theorem maps16_0 : ∃ L, Checked 16 0 L := by
  exact ⟨[(0, 18274075103036977680), (0, 10495447841663540400), (0, 2259631965230172000)],by decide +kernel⟩
public theorem maps16_1 : ∃ L, Checked 16 1 L := by
  exact ⟨[(0, 10011393929180885520), (0, 1914985808087932080), (0, 2230622898377820000)],by decide +kernel⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
