module

public import SixReplay.C0011123032_2130
public import SixReplay.C0011021312_2013
public import SixReplay.C0011021310_0213
public import SixReplay.C0011232120_0321
public import SixReplay.C0011022321_1023
public import SixReplay.C0011122023_3120
public import SixReplay.C0011123230_0132
public import SixReplay.C0012032321_1023
public import SixReplay.C0011021213_3012
public import SixReplay.C0011023312_2013
public import SixReplay.C0011023302_2103
public import SixReplay.C0011232213_3012
public import SixReplay.C0011023301_1203
public import SixReplay.C0011123310_0213
public import SixReplay.C0011123320_0123
public import SixReplay.C0011021123_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket25 : List Nat := [188767,188837,189600,190192,190725,190815,191824,191877,191909,192933,193114,193445,194058,194208,194896,195061]
theorem sound25 (n : Nat) (h : n ∈ bucket25) : Excluded n := by
  simp only [bucket25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123032_2130
  · exact excluded_0011021312_2013
  · exact excluded_0011021310_0213
  · exact excluded_0011232120_0321
  · exact excluded_0011022321_1023
  · exact excluded_0011122023_3120
  · exact excluded_0011123230_0132
  · exact excluded_0012032321_1023
  · exact excluded_0011021213_3012
  · exact excluded_0011023312_2013
  · exact excluded_0011023302_2103
  · exact excluded_0011232213_3012
  · exact excluded_0011023301_1203
  · exact excluded_0011123310_0213
  · exact excluded_0011123320_0123
  · exact excluded_0011021123_3021
end Erdos831.RankedPlane.Replay
