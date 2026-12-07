module

public import SixReplay.C0011123013_0123
public import SixReplay.C0011022302_3012
public import SixReplay.C0011022312_3102
public import SixReplay.C0011122032_0312
public import SixReplay.C0011122302_3012
public import SixReplay.C0012333220_3210
public import SixReplay.C0011222330_2310
public import SixReplay.C0011011223_1203
public import SixReplay.C0012133220_3210
public import SixReplay.C0011122330_2310
public import SixReplay.C0011022331_2301
public import SixReplay.C0011022330_2310
public import SixReplay.C0011121223_1203
public import SixReplay.C0011221223_1203
public import SixReplay.C0011021223_1203
public import SixReplay.C0010120223_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket122 : List Nat := [866640,867749,867930,868000,868005,868463,868527,868874,868975,869039,869114,869295,869386,869642,869898,869920]
theorem sound122 (n : Nat) (h : n ∈ bucket122) : Excluded n := by
  simp only [bucket122,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123013_0123
  · exact excluded_0011022302_3012
  · exact excluded_0011022312_3102
  · exact excluded_0011122032_0312
  · exact excluded_0011122302_3012
  · exact excluded_0012333220_3210
  · exact excluded_0011222330_2310
  · exact excluded_0011011223_1203
  · exact excluded_0012133220_3210
  · exact excluded_0011122330_2310
  · exact excluded_0011022331_2301
  · exact excluded_0011022330_2310
  · exact excluded_0011121223_1203
  · exact excluded_0011221223_1203
  · exact excluded_0011021223_1203
  · exact excluded_0010120223_0213
end Erdos831.RankedPlane.Replay
