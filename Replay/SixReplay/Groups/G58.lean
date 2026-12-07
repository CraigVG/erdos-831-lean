module

public import SixReplay.C0011121223_1320
public import SixReplay.C0011221223_1320
public import SixReplay.C0011021223_1320
public import SixReplay.C0010120223_0321
public import SixReplay.C0011021330_1032
public import SixReplay.C0011221330_1032
public import SixReplay.C0011122332_1230
public import SixReplay.C0011022332_0231
public import SixReplay.C0011022332_1230
public import SixReplay.C0011122332_0231
public import SixReplay.C0011123223_1320
public import SixReplay.C0011123223_0321
public import SixReplay.C0011002332_1230
public import SixReplay.C0011221330_2031
public import SixReplay.C0011021330_2031
public import SixReplay.C0011021332_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket58 : List Nat := [428047,428559,428815,428848,429317,429829,431119,431344,431887,432112,432143,433136,433935,438517,438773,439536]
theorem sound58 (n : Nat) (h : n ∈ bucket58) : Excluded n := by
  simp only [bucket58,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121223_1320
  · exact excluded_0011221223_1320
  · exact excluded_0011021223_1320
  · exact excluded_0010120223_0321
  · exact excluded_0011021330_1032
  · exact excluded_0011221330_1032
  · exact excluded_0011122332_1230
  · exact excluded_0011022332_0231
  · exact excluded_0011022332_1230
  · exact excluded_0011122332_0231
  · exact excluded_0011123223_1320
  · exact excluded_0011123223_0321
  · exact excluded_0011002332_1230
  · exact excluded_0011221330_2031
  · exact excluded_0011021330_2031
  · exact excluded_0011021332_0231
end Erdos831.RankedPlane.Replay
