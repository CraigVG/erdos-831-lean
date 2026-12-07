module

public import SixReplay.C0011021223_2130
public import SixReplay.C0010120223_2031
public import SixReplay.C0012333220_2301
public import SixReplay.C0011222330_3201
public import SixReplay.C0011022330_3201
public import SixReplay.C0012133220_2301
public import SixReplay.C0011011223_2130
public import SixReplay.C0011022331_3210
public import SixReplay.C0011122330_3201
public import SixReplay.C0011121332_3120
public import SixReplay.C0011021332_3120
public import SixReplay.C0011021330_3102
public import SixReplay.C0011221330_3102
public import SixReplay.C0011123223_2130
public import SixReplay.C0011123223_2031
public import SixReplay.C0011002332_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket73 : List Nat := [529247,529269,529722,529914,530170,530234,530271,530351,530426,530783,531295,532058,532314,532831,533493,534005]
theorem sound73 (n : Nat) (h : n ∈ bucket73) : Excluded n := by
  simp only [bucket73,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021223_2130
  · exact excluded_0010120223_2031
  · exact excluded_0012333220_2301
  · exact excluded_0011222330_3201
  · exact excluded_0011022330_3201
  · exact excluded_0012133220_2301
  · exact excluded_0011011223_2130
  · exact excluded_0011022331_3210
  · exact excluded_0011122330_3201
  · exact excluded_0011121332_3120
  · exact excluded_0011021332_3120
  · exact excluded_0011021330_3102
  · exact excluded_0011221330_3102
  · exact excluded_0011123223_2130
  · exact excluded_0011123223_2031
  · exact excluded_0011002332_3021
end Erdos831.RankedPlane.Replay
