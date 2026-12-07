module

public import SixReplay.C0011121233_1302
public import SixReplay.C0011232300_2013
public import SixReplay.C0011021233_1302
public import SixReplay.C0010120233_0312
public import SixReplay.C0011123200_3012
public import SixReplay.C0010120311_2103
public import SixReplay.C0011122033_1320
public import SixReplay.C0011022311_0123
public import SixReplay.C0011011233_0312
public import SixReplay.C0011222033_1320
public import SixReplay.C0011222133_0321
public import SixReplay.C0011123200_1032
public import SixReplay.C0011021233_0312
public import SixReplay.C0011232300_1023
public import SixReplay.C0011121233_0312
public import SixReplay.C0011012233_1302

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket51 : List Nat := [379914,380069,380426,380448,380581,385434,387087,387152,387232,387599,387824,388101,388256,388613,388768,389642]
theorem sound51 (n : Nat) (h : n ∈ bucket51) : Excluded n := by
  simp only [bucket51,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121233_1302
  · exact excluded_0011232300_2013
  · exact excluded_0011021233_1302
  · exact excluded_0010120233_0312
  · exact excluded_0011123200_3012
  · exact excluded_0010120311_2103
  · exact excluded_0011122033_1320
  · exact excluded_0011022311_0123
  · exact excluded_0011011233_0312
  · exact excluded_0011222033_1320
  · exact excluded_0011222133_0321
  · exact excluded_0011123200_1032
  · exact excluded_0011021233_0312
  · exact excluded_0011232300_1023
  · exact excluded_0011121233_0312
  · exact excluded_0011012233_1302
end Erdos831.RankedPlane.Replay
