module

public import SixReplay.C0012032321_0213
public import SixReplay.C0011123013_2130
public import SixReplay.C0011123023_1230
public import SixReplay.C0011223023_1230
public import SixReplay.C0011122302_1023
public import SixReplay.C0011122032_1320
public import SixReplay.C0011022312_0123
public import SixReplay.C0011022302_1023
public import SixReplay.C0011123203_1032
public import SixReplay.C0011232302_1023
public import SixReplay.C0011123310_2103
public import SixReplay.C0011023301_2013
public import SixReplay.C0011123320_1203
public import SixReplay.C0011021123_0231
public import SixReplay.C0011023312_0123
public import SixReplay.C0011023302_1023

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket92 : List Nat := [646240,647519,648207,648463,649221,649231,649296,649477,650245,650757,651610,651685,652298,652528,653392,653573]
theorem sound92 (n : Nat) (h : n ∈ bucket92) : Excluded n := by
  simp only [bucket92,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032321_0213
  · exact excluded_0011123013_2130
  · exact excluded_0011123023_1230
  · exact excluded_0011223023_1230
  · exact excluded_0011122302_1023
  · exact excluded_0011122032_1320
  · exact excluded_0011022312_0123
  · exact excluded_0011022302_1023
  · exact excluded_0011123203_1032
  · exact excluded_0011232302_1023
  · exact excluded_0011123310_2103
  · exact excluded_0011023301_2013
  · exact excluded_0011123320_1203
  · exact excluded_0011021123_0231
  · exact excluded_0011023312_0123
  · exact excluded_0011023302_1023
end Erdos831.RankedPlane.Replay
