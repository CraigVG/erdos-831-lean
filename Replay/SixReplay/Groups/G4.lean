module

public import SixReplay.C0011222133_3201
public import SixReplay.C0011022311_1203
public import SixReplay.C0011011233_3102
public import SixReplay.C0011122033_3210
public import SixReplay.C0010120311_1023
public import SixReplay.C0011121233_3102
public import SixReplay.C0011232300_0213
public import SixReplay.C0011021233_3102
public import SixReplay.C0010120233_3012
public import SixReplay.C0011123200_0312
public import SixReplay.C0010120311_1203
public import SixReplay.C0011022311_1023
public import SixReplay.C0011122033_3120
public import SixReplay.C0011011233_3012
public import SixReplay.C0011222033_3120
public import SixReplay.C0011222133_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket4 : List Nat := [54778,54794,54874,54959,55365,56666,56736,56922,56933,56992,58506,59653,59743,59813,59999,60149]
theorem sound4 (n : Nat) (h : n ∈ bucket4) : Excluded n := by
  simp only [bucket4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011222133_3201
  · exact excluded_0011022311_1203
  · exact excluded_0011011233_3102
  · exact excluded_0011122033_3210
  · exact excluded_0010120311_1023
  · exact excluded_0011121233_3102
  · exact excluded_0011232300_0213
  · exact excluded_0011021233_3102
  · exact excluded_0010120233_3012
  · exact excluded_0011123200_0312
  · exact excluded_0010120311_1203
  · exact excluded_0011022311_1023
  · exact excluded_0011122033_3120
  · exact excluded_0011011233_3012
  · exact excluded_0011222033_3120
  · exact excluded_0011222133_3021
end Erdos831.RankedPlane.Replay
