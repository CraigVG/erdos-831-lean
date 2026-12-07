module

public import SixReplay.C0011123200_2013
public import SixReplay.C0010120233_2310
public import SixReplay.C0011021233_2301
public import SixReplay.C0011232300_3012
public import SixReplay.C0011121233_2301
public import SixReplay.C0010120311_3120
public import SixReplay.C0011022311_3102
public import SixReplay.C0011122033_0312
public import SixReplay.C0011011233_2301
public import SixReplay.C0011222133_1302
public import SixReplay.C0011222033_0312
public import SixReplay.C0011222133_2310
public import SixReplay.C0011222033_2301
public import SixReplay.C0011011233_1320
public import SixReplay.C0011022311_2130
public import SixReplay.C0011122033_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket48 : List Nat := [340645,340719,340730,340901,340986,342495,343642,343712,343802,343818,343968,360623,360698,361231,361311,361466]
theorem sound48 (n : Nat) (h : n ∈ bucket48) : Excluded n := by
  simp only [bucket48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123200_2013
  · exact excluded_0010120233_2310
  · exact excluded_0011021233_2301
  · exact excluded_0011232300_3012
  · exact excluded_0011121233_2301
  · exact excluded_0010120311_3120
  · exact excluded_0011022311_3102
  · exact excluded_0011122033_0312
  · exact excluded_0011011233_2301
  · exact excluded_0011222133_1302
  · exact excluded_0011222033_0312
  · exact excluded_0011222133_2310
  · exact excluded_0011222033_2301
  · exact excluded_0011011233_1320
  · exact excluded_0011022311_2130
  · exact excluded_0011122033_2301
end Erdos831.RankedPlane.Replay
