module

public import SixReplay.C0011123200_0132
public import SixReplay.C0011021233_3012
public import SixReplay.C0011232300_0123
public import SixReplay.C0011121233_3012
public import SixReplay.C0011023311_1203
public import SixReplay.C0011012233_3102
public import SixReplay.C0011021133_3201
public import SixReplay.C0011023311_1023
public import SixReplay.C0011012233_3012
public import SixReplay.C0011021133_3021
public import SixReplay.C0011122233_3102
public import SixReplay.C0011022233_3012
public import SixReplay.C0011022233_3102
public import SixReplay.C0011122233_3012
public import SixReplay.C0011122323_3210
public import SixReplay.C0011022323_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket5 : List Nat := [60752,60837,61008,61093,62986,63066,63226,63749,63909,63989,64858,64933,65114,65189,71343,71418]
theorem sound5 (n : Nat) (h : n ∈ bucket5) : Excluded n := by
  simp only [bucket5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123200_0132
  · exact excluded_0011021233_3012
  · exact excluded_0011232300_0123
  · exact excluded_0011121233_3012
  · exact excluded_0011023311_1203
  · exact excluded_0011012233_3102
  · exact excluded_0011021133_3201
  · exact excluded_0011023311_1023
  · exact excluded_0011012233_3012
  · exact excluded_0011021133_3021
  · exact excluded_0011122233_3102
  · exact excluded_0011022233_3012
  · exact excluded_0011022233_3102
  · exact excluded_0011122233_3012
  · exact excluded_0011122323_3210
  · exact excluded_0011022323_3201
end Erdos831.RankedPlane.Replay
