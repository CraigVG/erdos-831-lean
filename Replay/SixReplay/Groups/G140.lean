module

public import SixReplay.C0011122233_2013
public import SixReplay.C0011021133_1203
public import SixReplay.C0011012233_2103
public import SixReplay.C0011023311_3201
public import SixReplay.C0011021133_1023
public import SixReplay.C0011012233_2013
public import SixReplay.C0011023311_3021
public import SixReplay.C0011121233_2103
public import SixReplay.C0011232300_3210
public import SixReplay.C0011021233_2103
public import SixReplay.C0010120233_2013
public import SixReplay.C0011123200_2310
public import SixReplay.C0011222133_1203
public import SixReplay.C0011222033_0213
public import SixReplay.C0011011233_2103
public import SixReplay.C0011122033_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket140 : List Nat := [983717,984586,984666,984826,985349,985509,985589,987482,987567,987738,987749,987823,988426,988576,988762,988832]
theorem sound140 (n : Nat) (h : n ∈ bucket140) : Excluded n := by
  simp only [bucket140,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122233_2013
  · exact excluded_0011021133_1203
  · exact excluded_0011012233_2103
  · exact excluded_0011023311_3201
  · exact excluded_0011021133_1023
  · exact excluded_0011012233_2013
  · exact excluded_0011023311_3021
  · exact excluded_0011121233_2103
  · exact excluded_0011232300_3210
  · exact excluded_0011021233_2103
  · exact excluded_0010120233_2013
  · exact excluded_0011123200_2310
  · exact excluded_0011222133_1203
  · exact excluded_0011222033_0213
  · exact excluded_0011011233_2103
  · exact excluded_0011122033_0213
end Erdos831.RankedPlane.Replay
