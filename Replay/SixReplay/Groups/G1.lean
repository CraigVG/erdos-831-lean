module

public import SixReplay.C0011022311_1320
public import SixReplay.C0011011233_3210
public import SixReplay.C0011122033_3021
public import SixReplay.C0010120311_1302
public import SixReplay.C0011123200_0213
public import SixReplay.C0010120233_3210
public import SixReplay.C0011021233_3201
public import SixReplay.C0011232300_0312
public import SixReplay.C0011121233_3201
public import SixReplay.C0010120311_1320
public import SixReplay.C0011022311_1302
public import SixReplay.C0011122033_3012
public import SixReplay.C0011011233_3201
public import SixReplay.C0011222133_3102
public import SixReplay.C0011222033_3012
public import SixReplay.C0011222133_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket1 : List Nat := [27407,27567,27637,27786,30368,30447,30458,30624,30714,30927,32266,32421,32506,32602,32677,38319]
theorem sound1 (n : Nat) (h : n ∈ bucket1) : Excluded n := by
  simp only [bucket1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022311_1320
  · exact excluded_0011011233_3210
  · exact excluded_0011122033_3021
  · exact excluded_0010120311_1302
  · exact excluded_0011123200_0213
  · exact excluded_0010120233_3210
  · exact excluded_0011021233_3201
  · exact excluded_0011232300_0312
  · exact excluded_0011121233_3201
  · exact excluded_0010120311_1320
  · exact excluded_0011022311_1302
  · exact excluded_0011122033_3012
  · exact excluded_0011011233_3201
  · exact excluded_0011222133_3102
  · exact excluded_0011222033_3012
  · exact excluded_0011222133_3210
end Erdos831.RankedPlane.Replay
