module

public import SixReplay.C0010120311_3210
public import SixReplay.C0011122033_0132
public import SixReplay.C0011022311_3012
public import SixReplay.C0011011233_2031
public import SixReplay.C0011222133_1032
public import SixReplay.C0011222033_0132
public import SixReplay.C0011222133_2130
public import SixReplay.C0011222033_2031
public import SixReplay.C0011011233_1230
public import SixReplay.C0011022311_2310
public import SixReplay.C0011122033_2031
public import SixReplay.C0011121233_1230
public import SixReplay.C0011232300_2301
public import SixReplay.C0011021233_1230
public import SixReplay.C0010120233_0231
public import SixReplay.C0011123200_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket95 : List Nat := [669423,671056,671141,671221,671493,671568,671839,671989,672527,672687,672757,672783,673018,673551,673584,673786]
theorem sound95 (n : Nat) (h : n ∈ bucket95) : Excluded n := by
  simp only [bucket95,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120311_3210
  · exact excluded_0011122033_0132
  · exact excluded_0011022311_3012
  · exact excluded_0011011233_2031
  · exact excluded_0011222133_1032
  · exact excluded_0011222033_0132
  · exact excluded_0011222133_2130
  · exact excluded_0011222033_2031
  · exact excluded_0011011233_1230
  · exact excluded_0011022311_2310
  · exact excluded_0011122033_2031
  · exact excluded_0011121233_1230
  · exact excluded_0011232300_2301
  · exact excluded_0011021233_1230
  · exact excluded_0010120233_0231
  · exact excluded_0011123200_3201
end Erdos831.RankedPlane.Replay
