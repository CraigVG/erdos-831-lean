module

public import SixReplay.C0010120311_2013
public import SixReplay.C0011122033_1230
public import SixReplay.C0011011233_0132
public import SixReplay.C0011022311_0213
public import SixReplay.C0011222033_1230
public import SixReplay.C0011222133_0231
public import SixReplay.C0011123200_1302
public import SixReplay.C0010120233_1032
public import SixReplay.C0011232300_1203
public import SixReplay.C0011121233_0132
public import SixReplay.C0011012233_1032
public import SixReplay.C0011023311_2013
public import SixReplay.C0011021133_2031
public import SixReplay.C0011012233_0132
public import SixReplay.C0011023311_0213
public import SixReplay.C0011021133_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket98 : List Nat := [709221,709647,709712,709792,709903,710128,711690,711749,711946,712016,717061,717221,717301,717904,717984,718064]
theorem sound98 (n : Nat) (h : n ∈ bucket98) : Excluded n := by
  simp only [bucket98,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120311_2013
  · exact excluded_0011122033_1230
  · exact excluded_0011011233_0132
  · exact excluded_0011022311_0213
  · exact excluded_0011222033_1230
  · exact excluded_0011222133_0231
  · exact excluded_0011123200_1302
  · exact excluded_0010120233_1032
  · exact excluded_0011232300_1203
  · exact excluded_0011121233_0132
  · exact excluded_0011012233_1032
  · exact excluded_0011023311_2013
  · exact excluded_0011021133_2031
  · exact excluded_0011012233_0132
  · exact excluded_0011023311_0213
  · exact excluded_0011021133_0231
end Erdos831.RankedPlane.Replay
