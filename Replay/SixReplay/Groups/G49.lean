module

public import SixReplay.C0011121233_1320
public import SixReplay.C0011232300_2031
public import SixReplay.C0011021233_1320
public import SixReplay.C0011123200_3021
public import SixReplay.C0010120311_0132
public import SixReplay.C0011012233_1320
public import SixReplay.C0011023311_2130
public import SixReplay.C0011021133_2310
public import SixReplay.C0011122233_1320
public import SixReplay.C0011022233_0321
public import SixReplay.C0011022233_1320
public import SixReplay.C0011122233_0321
public import SixReplay.C0011023311_0132
public import SixReplay.C0011021133_0312
public import SixReplay.C0011012233_0321
public import SixReplay.C0010120311_2130

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket49 : List Nat := [362511,362741,363279,363509,363792,369423,369503,369583,370703,370928,371471,371696,371792,371872,371952,373215]
theorem sound49 (n : Nat) (h : n ∈ bucket49) : Excluded n := by
  simp only [bucket49,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121233_1320
  · exact excluded_0011232300_2031
  · exact excluded_0011021233_1320
  · exact excluded_0011123200_3021
  · exact excluded_0010120311_0132
  · exact excluded_0011012233_1320
  · exact excluded_0011023311_2130
  · exact excluded_0011021133_2310
  · exact excluded_0011122233_1320
  · exact excluded_0011022233_0321
  · exact excluded_0011022233_1320
  · exact excluded_0011122233_0321
  · exact excluded_0011023311_0132
  · exact excluded_0011021133_0312
  · exact excluded_0011012233_0321
  · exact excluded_0010120311_2130
end Erdos831.RankedPlane.Replay
