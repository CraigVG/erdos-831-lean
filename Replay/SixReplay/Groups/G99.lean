module

public import SixReplay.C0011122233_1032
public import SixReplay.C0011022233_0132
public import SixReplay.C0011022233_1032
public import SixReplay.C0011122233_0132
public import SixReplay.C0011122230_2103
public import SixReplay.C0011122203_2130
public import SixReplay.C0012033321_3012
public import SixReplay.C0011022213_2031
public import SixReplay.C0011022203_2130
public import SixReplay.C0011023301_3210
public import SixReplay.C0011123310_3201
public import SixReplay.C0011232213_2031
public import SixReplay.C0011023312_3021
public import SixReplay.C0011023302_3120
public import SixReplay.C0011021123_1032
public import SixReplay.C0011123320_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket99 : List Nat := [719877,719952,720133,720208,721242,721247,721381,721397,721759,722863,722938,723189,723445,723807,724229,724314]
theorem sound99 (n : Nat) (h : n ∈ bucket99) : Excluded n := by
  simp only [bucket99,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122233_1032
  · exact excluded_0011022233_0132
  · exact excluded_0011022233_1032
  · exact excluded_0011122233_0132
  · exact excluded_0011122230_2103
  · exact excluded_0011122203_2130
  · exact excluded_0012033321_3012
  · exact excluded_0011022213_2031
  · exact excluded_0011022203_2130
  · exact excluded_0011023301_3210
  · exact excluded_0011123310_3201
  · exact excluded_0011232213_2031
  · exact excluded_0011023312_3021
  · exact excluded_0011023302_3120
  · exact excluded_0011021123_1032
  · exact excluded_0011123320_3102
end Erdos831.RankedPlane.Replay
