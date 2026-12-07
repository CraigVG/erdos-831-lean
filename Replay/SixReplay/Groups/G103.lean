module

public import SixReplay.C0010120213_0231
public import SixReplay.C0011021302_1320
public import SixReplay.C0011232130_2103
public import SixReplay.C0011021320_1302
public import SixReplay.C0011023301_2310
public import SixReplay.C0011123310_2301
public import SixReplay.C0011122230_1203
public import SixReplay.C0011122203_1230
public import SixReplay.C0012033321_0312
public import SixReplay.C0011022213_0231
public import SixReplay.C0011022203_1230
public import SixReplay.C0011023312_0321
public import SixReplay.C0011232213_0231
public import SixReplay.C0011023302_1320
public import SixReplay.C0011123320_1302
public import SixReplay.C0011021123_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket103 : List Nat := [739120,740111,740442,740874,742319,742394,742410,742415,742624,742640,743183,743664,743920,744207,744458,744528]
theorem sound103 (n : Nat) (h : n ∈ bucket103) : Excluded n := by
  simp only [bucket103,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120213_0231
  · exact excluded_0011021302_1320
  · exact excluded_0011232130_2103
  · exact excluded_0011021320_1302
  · exact excluded_0011023301_2310
  · exact excluded_0011123310_2301
  · exact excluded_0011122230_1203
  · exact excluded_0011122203_1230
  · exact excluded_0012033321_0312
  · exact excluded_0011022213_0231
  · exact excluded_0011022203_1230
  · exact excluded_0011023312_0321
  · exact excluded_0011232213_0231
  · exact excluded_0011023302_1320
  · exact excluded_0011123320_1302
  · exact excluded_0011021123_0132
end Erdos831.RankedPlane.Replay
