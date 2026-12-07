module

public import SixReplay.C0011021332_3012
public import SixReplay.C0011121332_3012
public import SixReplay.C0011123223_2103
public import SixReplay.C0011123223_2013
public import SixReplay.C0011002332_3102
public import SixReplay.C0011122332_3102
public import SixReplay.C0011022332_3012
public import SixReplay.C0011022332_3102
public import SixReplay.C0011122332_3012
public import SixReplay.C0011122023_2013
public import SixReplay.C0011021213_1203
public import SixReplay.C0012032321_2301
public import SixReplay.C0011232120_2130
public import SixReplay.C0011021310_1320
public import SixReplay.C0011021312_1302
public import SixReplay.C0011123032_3012

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket111 : List Nat := [798117,798373,799066,799397,801370,802138,802213,802394,802469,803493,804362,804410,804959,805647,806410,806565]
theorem sound111 (n : Nat) (h : n ∈ bucket111) : Excluded n := by
  simp only [bucket111,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021332_3012
  · exact excluded_0011121332_3012
  · exact excluded_0011123223_2103
  · exact excluded_0011123223_2013
  · exact excluded_0011002332_3102
  · exact excluded_0011122332_3102
  · exact excluded_0011022332_3012
  · exact excluded_0011022332_3102
  · exact excluded_0011122332_3012
  · exact excluded_0011122023_2013
  · exact excluded_0011021213_1203
  · exact excluded_0012032321_2301
  · exact excluded_0011232120_2130
  · exact excluded_0011021310_1320
  · exact excluded_0011021312_1302
  · exact excluded_0011123032_3012
end Erdos831.RankedPlane.Replay
