module

public import SixReplay.C0011122313_1023
public import SixReplay.C0011022303_0123
public import SixReplay.C0011022313_1023
public import SixReplay.C0011122303_0123
public import SixReplay.C0011011232_3012
public import SixReplay.C0011021232_3012
public import SixReplay.C0011121232_3012
public import SixReplay.C0011022203_2013
public import SixReplay.C0011022213_2103
public import SixReplay.C0012033321_3201
public import SixReplay.C0011122203_2013
public import SixReplay.C0011122230_2310
public import SixReplay.C0011021123_1203
public import SixReplay.C0011123320_3210
public import SixReplay.C0011123310_3120
public import SixReplay.C0011023301_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket119 : List Nat := [845829,845904,846085,846160,846245,847269,847525,852389,852570,852602,852645,852655,853514,853679,854367,854517]
theorem sound119 (n : Nat) (h : n ∈ bucket119) : Excluded n := by
  simp only [bucket119,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122313_1023
  · exact excluded_0011022303_0123
  · exact excluded_0011022313_1023
  · exact excluded_0011122303_0123
  · exact excluded_0011011232_3012
  · exact excluded_0011021232_3012
  · exact excluded_0011121232_3012
  · exact excluded_0011022203_2013
  · exact excluded_0011022213_2103
  · exact excluded_0012033321_3201
  · exact excluded_0011122203_2013
  · exact excluded_0011122230_2310
  · exact excluded_0011021123_1203
  · exact excluded_0011123320_3210
  · exact excluded_0011123310_3120
  · exact excluded_0011023301_3021
end Erdos831.RankedPlane.Replay
