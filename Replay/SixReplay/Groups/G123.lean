module

public import SixReplay.C0011221330_1320
public import SixReplay.C0011021330_1320
public import SixReplay.C0011121332_1302
public import SixReplay.C0011021332_1302
public import SixReplay.C0011221330_2310
public import SixReplay.C0011021330_2310
public import SixReplay.C0010120223_1203
public import SixReplay.C0011021223_0213
public import SixReplay.C0011221223_0213
public import SixReplay.C0011121223_0213
public import SixReplay.C0011122330_1320
public import SixReplay.C0012133220_1230
public import SixReplay.C0011011223_0213
public import SixReplay.C0011022331_0321
public import SixReplay.C0011222330_1320
public import SixReplay.C0012333220_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket123 : List Nat := [870927,871183,871434,871946,876719,877487,877706,877728,877984,878240,878607,878671,878752,878832,879119,879183]
theorem sound123 (n : Nat) (h : n ∈ bucket123) : Excluded n := by
  simp only [bucket123,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221330_1320
  · exact excluded_0011021330_1320
  · exact excluded_0011121332_1302
  · exact excluded_0011021332_1302
  · exact excluded_0011221330_2310
  · exact excluded_0011021330_2310
  · exact excluded_0010120223_1203
  · exact excluded_0011021223_0213
  · exact excluded_0011221223_0213
  · exact excluded_0011121223_0213
  · exact excluded_0011122330_1320
  · exact excluded_0012133220_1230
  · exact excluded_0011011223_0213
  · exact excluded_0011022331_0321
  · exact excluded_0011222330_1320
  · exact excluded_0012333220_1230
end Erdos831.RankedPlane.Replay
