module

public import SixReplay.C0011221330_1302
public import SixReplay.C0011123223_1230
public import SixReplay.C0011123223_0231
public import SixReplay.C0011122332_1320
public import SixReplay.C0011022332_0321
public import SixReplay.C0011022332_1320
public import SixReplay.C0011122332_0321
public import SixReplay.C0011002332_1320
public import SixReplay.C0011221330_2301
public import SixReplay.C0011021330_2301
public import SixReplay.C0010120223_1230
public import SixReplay.C0011021223_0231
public import SixReplay.C0011121223_0231
public import SixReplay.C0011021332_0321
public import SixReplay.C0011121332_0321
public import SixReplay.C0011122330_1302

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket87 : List Nat := [610058,615439,616432,616463,616688,617231,617456,618255,618746,619258,619727,619760,620528,620784,621552,621578]
theorem sound87 (n : Nat) (h : n ∈ bucket87) : Excluded n := by
  simp only [bucket87,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221330_1302
  · exact excluded_0011123223_1230
  · exact excluded_0011123223_0231
  · exact excluded_0011122332_1320
  · exact excluded_0011022332_0321
  · exact excluded_0011022332_1320
  · exact excluded_0011122332_0321
  · exact excluded_0011002332_1320
  · exact excluded_0011221330_2301
  · exact excluded_0011021330_2301
  · exact excluded_0010120223_1230
  · exact excluded_0011021223_0231
  · exact excluded_0011121223_0231
  · exact excluded_0011021332_0321
  · exact excluded_0011121332_0321
  · exact excluded_0011122330_1302
end Erdos831.RankedPlane.Replay
