module

public import SixReplay.C0011023311_0321
public import SixReplay.C0010120311_2301
public import SixReplay.C0011123200_1230
public import SixReplay.C0010120233_1203
public import SixReplay.C0011021233_0213
public import SixReplay.C0011232300_1320
public import SixReplay.C0011121233_0213
public import SixReplay.C0011122033_1023
public import SixReplay.C0011011233_0213
public import SixReplay.C0011022311_0321
public import SixReplay.C0011222033_1023
public import SixReplay.C0011222133_0123
public import SixReplay.C0011222033_2103
public import SixReplay.C0011222133_2013
public import SixReplay.C0011011233_1023
public import SixReplay.C0011122033_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket143 : List Nat := [1005808,1008570,1008655,1008778,1008800,1009167,1009312,1009669,1009824,1009904,1010181,1010256,1015898,1015973,1016069,1016154]
theorem sound143 (n : Nat) (h : n ∈ bucket143) : Excluded n := by
  simp only [bucket143,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011023311_0321
  · exact excluded_0010120311_2301
  · exact excluded_0011123200_1230
  · exact excluded_0010120233_1203
  · exact excluded_0011021233_0213
  · exact excluded_0011232300_1320
  · exact excluded_0011121233_0213
  · exact excluded_0011122033_1023
  · exact excluded_0011011233_0213
  · exact excluded_0011022311_0321
  · exact excluded_0011222033_1023
  · exact excluded_0011222133_0123
  · exact excluded_0011222033_2103
  · exact excluded_0011222133_2013
  · exact excluded_0011011233_1023
  · exact excluded_0011122033_2103
end Erdos831.RankedPlane.Replay
