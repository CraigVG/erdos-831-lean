module

public import SixReplay.C0011022332_2031
public import SixReplay.C0011022332_2130
public import SixReplay.C0011122332_2031
public import SixReplay.C0011002332_2031
public import SixReplay.C0011123223_3120
public import SixReplay.C0011123223_3021
public import SixReplay.C0011002332_2130
public import SixReplay.C0011121332_2130
public import SixReplay.C0011021332_2130
public import SixReplay.C0011022330_0231
public import SixReplay.C0012333220_0321
public import SixReplay.C0011222330_0231
public import SixReplay.C0011022331_1230
public import SixReplay.C0011011223_3120
public import SixReplay.C0012133220_0321
public import SixReplay.C0011122330_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket21 : List Nat := [164341,164703,164853,165365,166239,166901,167775,168287,168799,169200,169392,169456,169743,169823,169904,169968]
theorem sound21 (n : Nat) (h : n ∈ bucket21) : Excluded n := by
  simp only [bucket21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022332_2031
  · exact excluded_0011022332_2130
  · exact excluded_0011122332_2031
  · exact excluded_0011002332_2031
  · exact excluded_0011123223_3120
  · exact excluded_0011123223_3021
  · exact excluded_0011002332_2130
  · exact excluded_0011121332_2130
  · exact excluded_0011021332_2130
  · exact excluded_0011022330_0231
  · exact excluded_0012333220_0321
  · exact excluded_0011222330_0231
  · exact excluded_0011022331_1230
  · exact excluded_0011011223_3120
  · exact excluded_0012133220_0321
  · exact excluded_0011122330_0231
end Erdos831.RankedPlane.Replay
