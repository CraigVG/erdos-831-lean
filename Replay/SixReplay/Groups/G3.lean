module

public import SixReplay.C0011122233_3021
public import SixReplay.C0011023311_1032
public import SixReplay.C0011021133_3012
public import SixReplay.C0011012233_3021
public import SixReplay.C0010120311_1230
public import SixReplay.C0011123200_0123
public import SixReplay.C0010120233_3120
public import SixReplay.C0011021233_3021
public import SixReplay.C0011232300_0132
public import SixReplay.C0011121233_3021
public import SixReplay.C0011022311_1032
public import SixReplay.C0011122033_3102
public import SixReplay.C0011011233_3021
public import SixReplay.C0011222033_3102
public import SixReplay.C0011222133_3012
public import SixReplay.C0011222033_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket3 : List Nat := [44021,44293,44453,44533,46287,47440,47583,47605,47952,48117,48389,48474,48629,48986,49061,54703]
theorem sound3 (n : Nat) (h : n ∈ bucket3) : Excluded n := by
  simp only [bucket3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122233_3021
  · exact excluded_0011023311_1032
  · exact excluded_0011021133_3012
  · exact excluded_0011012233_3021
  · exact excluded_0010120311_1230
  · exact excluded_0011123200_0123
  · exact excluded_0010120233_3120
  · exact excluded_0011021233_3021
  · exact excluded_0011232300_0132
  · exact excluded_0011121233_3021
  · exact excluded_0011022311_1032
  · exact excluded_0011122033_3102
  · exact excluded_0011011233_3021
  · exact excluded_0011222033_3102
  · exact excluded_0011222133_3012
  · exact excluded_0011222033_3210
end Erdos831.RankedPlane.Replay
