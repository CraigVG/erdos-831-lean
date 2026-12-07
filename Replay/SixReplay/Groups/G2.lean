module

public import SixReplay.C0011222033_3201
public import SixReplay.C0011022311_1230
public import SixReplay.C0011011233_3120
public import SixReplay.C0011122033_3201
public import SixReplay.C0011121233_3120
public import SixReplay.C0011232300_0231
public import SixReplay.C0011021233_3120
public import SixReplay.C0010120233_3021
public import SixReplay.C0011123200_0321
public import SixReplay.C0010120311_1032
public import SixReplay.C0011023311_1230
public import SixReplay.C0011012233_3120
public import SixReplay.C0011021133_3210
public import SixReplay.C0011122233_3120
public import SixReplay.C0011022233_3021
public import SixReplay.C0011022233_3120

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket2 : List Nat := [38394,38671,38751,38906,39263,39408,39775,39797,39920,40005,42767,42847,42927,43359,43509,43871]
theorem sound2 (n : Nat) (h : n ∈ bucket2) : Excluded n := by
  simp only [bucket2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011222033_3201
  · exact excluded_0011022311_1230
  · exact excluded_0011011233_3120
  · exact excluded_0011122033_3201
  · exact excluded_0011121233_3120
  · exact excluded_0011232300_0231
  · exact excluded_0011021233_3120
  · exact excluded_0010120233_3021
  · exact excluded_0011123200_0321
  · exact excluded_0010120311_1032
  · exact excluded_0011023311_1230
  · exact excluded_0011012233_3120
  · exact excluded_0011021133_3210
  · exact excluded_0011122233_3120
  · exact excluded_0011022233_3021
  · exact excluded_0011022233_3120
end Erdos831.RankedPlane.Replay
