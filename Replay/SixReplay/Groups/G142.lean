module

public import SixReplay.C0011022311_2301
public import SixReplay.C0011121233_1203
public import SixReplay.C0011232300_2310
public import SixReplay.C0011021233_1203
public import SixReplay.C0010120233_0213
public import SixReplay.C0011123200_3210
public import SixReplay.C0010120311_0321
public import SixReplay.C0011012233_1203
public import SixReplay.C0011021133_2103
public import SixReplay.C0011023311_2301
public import SixReplay.C0011122233_1203
public import SixReplay.C0011022233_0213
public import SixReplay.C0011022233_1203
public import SixReplay.C0011122233_0213
public import SixReplay.C0011021133_0123
public import SixReplay.C0011012233_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket142 : List Nat := [1000186,1000458,1000623,1000970,1000992,1001135,1002288,1004042,1004122,1004282,1004554,1004704,1005066,1005216,1005648,1005728]
theorem sound142 (n : Nat) (h : n ∈ bucket142) : Excluded n := by
  simp only [bucket142,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022311_2301
  · exact excluded_0011121233_1203
  · exact excluded_0011232300_2310
  · exact excluded_0011021233_1203
  · exact excluded_0010120233_0213
  · exact excluded_0011123200_3210
  · exact excluded_0010120311_0321
  · exact excluded_0011012233_1203
  · exact excluded_0011021133_2103
  · exact excluded_0011023311_2301
  · exact excluded_0011122233_1203
  · exact excluded_0011022233_0213
  · exact excluded_0011022233_1203
  · exact excluded_0011122233_0213
  · exact excluded_0011021133_0123
  · exact excluded_0011012233_0213
end Erdos831.RankedPlane.Replay
