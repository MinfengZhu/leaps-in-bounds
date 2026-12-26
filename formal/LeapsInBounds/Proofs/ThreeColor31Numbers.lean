module
public import LeapsInBounds.Proofs.ThreeColor31Numbers0
public import LeapsInBounds.Proofs.ThreeColor31Numbers1
public import LeapsInBounds.Proofs.ThreeColor31Numbers2
public import LeapsInBounds.Proofs.ThreeColor31Numbers3
public import LeapsInBounds.Proofs.ThreeColor31Numbers4
public import LeapsInBounds.Proofs.ThreeColor31Numbers5
public import LeapsInBounds.Proofs.ThreeColor31Numbers6
public import LeapsInBounds.Proofs.ThreeColor31Numbers7
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
public theorem numbers (n w : ℕ) (h : w ∈ masks31 n) : score n w ≤ linkCap n := by
  unfold masks31 at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact num14_0
    · exact num14_1
    · exact num14_2
    · exact num14_3
    · exact num14_4
    · exact num14_5
    · exact num14_6
    · exact num14_7
    · exact num14_8
    · exact num14_9
    · exact num14_10
    · exact num14_11
    · exact num14_12
    · exact num14_13
    · exact num14_14
    · exact num14_15
    · exact num14_16
    · exact num14_17
    · exact num14_18
    · exact num14_19
    · exact num14_20
    · exact num14_21
    · exact num14_22
    · exact num14_23
    · exact num14_24
    · exact num14_25
    · exact num14_26
    · exact num14_27
    · exact num14_28
    · exact num14_29
    · exact num14_30
    · exact num14_31
    · exact num14_32
    · exact num14_33
    · exact num14_34
    · exact num14_35
    · exact num14_36
    · exact num14_37
    · exact num14_38
    · exact num14_39
    · exact num14_40
    · exact num14_41
    · exact num14_42
    · exact num14_43
    · exact num14_44
    · exact num14_45
    · exact num14_46
    · exact num14_47
    · exact num14_48
    · exact num14_49
    · exact num14_50
    · exact num14_51
    · exact num14_52
    · exact num14_53
    · exact num14_54
    · exact num14_55
    · exact num14_56
    · exact num14_57
    · exact num14_58
    · exact num14_59
    · exact num14_60
    · exact num14_61
    · exact num14_62
    · exact num14_63
    · exact num14_64
    · exact num14_65
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact num15_0
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact num16_0
  · simp at h
end LeapsInBounds.Proofs.ThreeColorFlag.Links
