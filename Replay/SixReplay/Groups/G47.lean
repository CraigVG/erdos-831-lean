module

public import SixReplay.C0011023311_3120
public import SixReplay.C0011012233_2310
public import SixReplay.C0011021133_1302
public import SixReplay.C0011023311_3102
public import SixReplay.C0011012233_2301
public import SixReplay.C0011121233_2310
public import SixReplay.C0011232300_3021
public import SixReplay.C0011021233_2310
public import SixReplay.C0010120233_2301
public import SixReplay.C0011123200_2031
public import SixReplay.C0011222133_1320
public import SixReplay.C0011222033_0321
public import SixReplay.C0011022311_3120
public import SixReplay.C0011011233_2310
public import SixReplay.C0011122033_0321
public import SixReplay.C0010120311_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket47 : List Nat := [330591,330671,331274,331354,331514,336559,336629,336815,336826,336885,338447,338672,338783,338863,338928,339354]
theorem sound47 (n : Nat) (h : n ∈ bucket47) : Excluded n := by
  simp only [bucket47,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011023311_3120
  · exact excluded_0011012233_2310
  · exact excluded_0011021133_1302
  · exact excluded_0011023311_3102
  · exact excluded_0011012233_2301
  · exact excluded_0011121233_2310
  · exact excluded_0011232300_3021
  · exact excluded_0011021233_2310
  · exact excluded_0010120233_2301
  · exact excluded_0011123200_2031
  · exact excluded_0011222133_1320
  · exact excluded_0011222033_0321
  · exact excluded_0011022311_3120
  · exact excluded_0011011233_2310
  · exact excluded_0011122033_0321
  · exact excluded_0010120311_3102
end Erdos831.RankedPlane.Replay
