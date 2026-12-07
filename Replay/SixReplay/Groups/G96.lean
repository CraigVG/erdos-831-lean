module

public import SixReplay.C0010120311_0312
public import SixReplay.C0011012233_1230
public import SixReplay.C0011021133_2130
public import SixReplay.C0011023311_2310
public import SixReplay.C0011122233_1230
public import SixReplay.C0011022233_0231
public import SixReplay.C0011022233_1230
public import SixReplay.C0011122233_0231
public import SixReplay.C0011021133_0132
public import SixReplay.C0011023311_0312
public import SixReplay.C0011012233_0231
public import SixReplay.C0010120311_2310
public import SixReplay.C0011123200_1203
public import SixReplay.C0010120233_1230
public import SixReplay.C0011021233_0231
public import SixReplay.C0011232300_1302

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket96 : List Nat := [675360,676623,676703,676783,676879,677104,677647,677872,678992,679072,679152,684783,685066,685263,685296,685834]
theorem sound96 (n : Nat) (h : n ∈ bucket96) : Excluded n := by
  simp only [bucket96,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120311_0312
  · exact excluded_0011012233_1230
  · exact excluded_0011021133_2130
  · exact excluded_0011023311_2310
  · exact excluded_0011122233_1230
  · exact excluded_0011022233_0231
  · exact excluded_0011022233_1230
  · exact excluded_0011122233_0231
  · exact excluded_0011021133_0132
  · exact excluded_0011023311_0312
  · exact excluded_0011012233_0231
  · exact excluded_0010120311_2310
  · exact excluded_0011123200_1203
  · exact excluded_0010120233_1230
  · exact excluded_0011021233_0231
  · exact excluded_0011232300_1302
end Erdos831.RankedPlane.Replay
