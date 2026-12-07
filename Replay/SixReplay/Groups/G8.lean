module

public import SixReplay.C0011022332_2310
public import SixReplay.C0011122332_2301
public import SixReplay.C0011123223_3210
public import SixReplay.C0011123223_3201
public import SixReplay.C0011002332_2301
public import SixReplay.C0011002332_2310
public import SixReplay.C0011121332_2310
public import SixReplay.C0011021332_2310
public import SixReplay.C0011121223_3210
public import SixReplay.C0011021223_3210
public import SixReplay.C0010120223_3201
public import SixReplay.C0011022330_0321
public import SixReplay.C0012333220_0231
public import SixReplay.C0011222330_0321
public import SixReplay.C0011022331_1320
public import SixReplay.C0012133220_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket8 : List Nat := [82863,82938,83631,83962,84730,85935,90799,91055,91823,92079,92090,92400,92784,92912,92943,93040]
theorem sound8 (n : Nat) (h : n ∈ bucket8) : Excluded n := by
  simp only [bucket8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022332_2310
  · exact excluded_0011122332_2301
  · exact excluded_0011123223_3210
  · exact excluded_0011123223_3201
  · exact excluded_0011002332_2301
  · exact excluded_0011002332_2310
  · exact excluded_0011121332_2310
  · exact excluded_0011021332_2310
  · exact excluded_0011121223_3210
  · exact excluded_0011021223_3210
  · exact excluded_0010120223_3201
  · exact excluded_0011022330_0321
  · exact excluded_0012333220_0231
  · exact excluded_0011222330_0321
  · exact excluded_0011022331_1320
  · exact excluded_0012133220_0231
end Erdos831.RankedPlane.Replay
