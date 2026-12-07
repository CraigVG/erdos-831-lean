module

public import SixReplay.C0011123200_1023
public import SixReplay.C0010120233_1320
public import SixReplay.C0011021233_0321
public import SixReplay.C0011232300_1032
public import SixReplay.C0011121233_0321
public import SixReplay.C0011122033_1302
public import SixReplay.C0011022311_0132
public import SixReplay.C0011011233_0321
public import SixReplay.C0011222033_1302
public import SixReplay.C0011222133_0312
public import SixReplay.C0011222033_2310
public import SixReplay.C0011222133_2301
public import SixReplay.C0011011233_1302
public import SixReplay.C0011022311_2103
public import SixReplay.C0011122033_2310
public import SixReplay.C0010120311_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket50 : List Nat := [374789,374991,375024,375557,375792,375818,375888,376048,376586,376736,377007,377082,377354,377434,377519,379152]
theorem sound50 (n : Nat) (h : n ∈ bucket50) : Excluded n := by
  simp only [bucket50,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123200_1023
  · exact excluded_0010120233_1320
  · exact excluded_0011021233_0321
  · exact excluded_0011232300_1032
  · exact excluded_0011121233_0321
  · exact excluded_0011122033_1302
  · exact excluded_0011022311_0132
  · exact excluded_0011011233_0321
  · exact excluded_0011222033_1302
  · exact excluded_0011222133_0312
  · exact excluded_0011222033_2310
  · exact excluded_0011222133_2301
  · exact excluded_0011011233_1302
  · exact excluded_0011022311_2103
  · exact excluded_0011122033_2310
  · exact excluded_0010120311_0123
end Erdos831.RankedPlane.Replay
