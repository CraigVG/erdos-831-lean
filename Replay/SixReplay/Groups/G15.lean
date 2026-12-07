module

public import SixReplay.C0010230321_1203
public import SixReplay.C0010120213_3102
public import SixReplay.C0011231320_0213
public import SixReplay.C0011021203_3012
public import SixReplay.C0011232301_1023
public import SixReplay.C0011232310_0123
public import SixReplay.C0011221230_0312
public import SixReplay.C0011023302_2013
public import SixReplay.C0011023312_2103
public import SixReplay.C0011232213_3102
public import SixReplay.C0011123320_0213
public import SixReplay.C0011021123_3201
public import SixReplay.C0011023301_1023
public import SixReplay.C0011123310_0123
public import SixReplay.C0011022203_3012
public import SixReplay.C0012033321_1203

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket15 : List Nat := [126346,126362,126368,126373,126469,126544,126880,127397,127578,127834,128672,128762,129285,129360,130469,130634]
theorem sound15 (n : Nat) (h : n ∈ bucket15) : Excluded n := by
  simp only [bucket15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010230321_1203
  · exact excluded_0010120213_3102
  · exact excluded_0011231320_0213
  · exact excluded_0011021203_3012
  · exact excluded_0011232301_1023
  · exact excluded_0011232310_0123
  · exact excluded_0011221230_0312
  · exact excluded_0011023302_2013
  · exact excluded_0011023312_2103
  · exact excluded_0011232213_3102
  · exact excluded_0011123320_0213
  · exact excluded_0011021123_3201
  · exact excluded_0011023301_1023
  · exact excluded_0011123310_0123
  · exact excluded_0011022203_3012
  · exact excluded_0012033321_1203
end Erdos831.RankedPlane.Replay
