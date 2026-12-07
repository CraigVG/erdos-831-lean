module

public import SixReplay.C0011022330_1320
public import SixReplay.C0011021332_0312
public import SixReplay.C0011121332_0312
public import SixReplay.C0011002332_0312
public import SixReplay.C0011123223_1203
public import SixReplay.C0011123223_0213
public import SixReplay.C0011002332_1302
public import SixReplay.C0011122332_1302
public import SixReplay.C0011022332_0312
public import SixReplay.C0011022332_1302
public import SixReplay.C0011122332_0312
public import SixReplay.C0011222130_2310
public import SixReplay.C0011011203_1023
public import SixReplay.C0011122013_2103
public import SixReplay.C0011122310_2130
public import SixReplay.C0011022301_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket124 : List Nat := [879375,879776,880288,880800,881674,882336,883210,883722,883872,884234,884384,884911,884997,885082,885087,885237]
theorem sound124 (n : Nat) (h : n ∈ bucket124) : Excluded n := by
  simp only [bucket124,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022330_1320
  · exact excluded_0011021332_0312
  · exact excluded_0011121332_0312
  · exact excluded_0011002332_0312
  · exact excluded_0011123223_1203
  · exact excluded_0011123223_0213
  · exact excluded_0011002332_1302
  · exact excluded_0011122332_1302
  · exact excluded_0011022332_0312
  · exact excluded_0011022332_1302
  · exact excluded_0011122332_0312
  · exact excluded_0011222130_2310
  · exact excluded_0011011203_1023
  · exact excluded_0011122013_2103
  · exact excluded_0011122310_2130
  · exact excluded_0011022301_2031
end Erdos831.RankedPlane.Replay
