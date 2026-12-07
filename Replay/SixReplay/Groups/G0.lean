module

public import SixReplay.C0011122233_3210
public import SixReplay.C0011022233_3201
public import SixReplay.C0011022233_3210
public import SixReplay.C0011122233_3201
public import SixReplay.C0011023311_1320
public import SixReplay.C0011021133_3120
public import SixReplay.C0011012233_3210
public import SixReplay.C0011023311_1302
public import SixReplay.C0011021133_3102
public import SixReplay.C0011012233_3201
public import SixReplay.C0011121233_3210
public import SixReplay.C0011232300_0321
public import SixReplay.C0010120233_3201
public import SixReplay.C0011123200_0231
public import SixReplay.C0011222133_3120
public import SixReplay.C0011222033_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket0 : List Nat := [22191,22266,22447,22522,23311,23391,23471,24074,24154,24314,26287,26352,26554,26608,27231,27381]
theorem sound0 (n : Nat) (h : n ∈ bucket0) : Excluded n := by
  simp only [bucket0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122233_3210
  · exact excluded_0011022233_3201
  · exact excluded_0011022233_3210
  · exact excluded_0011122233_3201
  · exact excluded_0011023311_1320
  · exact excluded_0011021133_3120
  · exact excluded_0011012233_3210
  · exact excluded_0011023311_1302
  · exact excluded_0011021133_3102
  · exact excluded_0011012233_3201
  · exact excluded_0011121233_3210
  · exact excluded_0011232300_0321
  · exact excluded_0010120233_3201
  · exact excluded_0011123200_0231
  · exact excluded_0011222133_3120
  · exact excluded_0011222033_3021
end Erdos831.RankedPlane.Replay
