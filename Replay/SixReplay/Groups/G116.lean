module

public import SixReplay.C0011021230_3120
public import SixReplay.C0011021302_0132
public import SixReplay.C0011123320_2130
public import SixReplay.C0011021123_2013
public import SixReplay.C0011123310_1230
public import SixReplay.C0011023301_0231
public import SixReplay.C0011022203_0123
public import SixReplay.C0011022213_1023
public import SixReplay.C0012033321_2031
public import SixReplay.C0011122203_0123
public import SixReplay.C0011122230_3120
public import SixReplay.C0011023302_0132
public import SixReplay.C0011023312_1032
public import SixReplay.C0011232213_1023
public import SixReplay.C0011223023_2103
public import SixReplay.C0011123023_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket116 : List Nat := [826207,826448,827743,827813,828431,828656,829520,829701,829749,829776,829791,830544,830725,830981,831578,831834]
theorem sound116 (n : Nat) (h : n ∈ bucket116) : Excluded n := by
  simp only [bucket116,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021230_3120
  · exact excluded_0011021302_0132
  · exact excluded_0011123320_2130
  · exact excluded_0011021123_2013
  · exact excluded_0011123310_1230
  · exact excluded_0011023301_0231
  · exact excluded_0011022203_0123
  · exact excluded_0011022213_1023
  · exact excluded_0012033321_2031
  · exact excluded_0011122203_0123
  · exact excluded_0011122230_3120
  · exact excluded_0011023302_0132
  · exact excluded_0011023312_1032
  · exact excluded_0011232213_1023
  · exact excluded_0011223023_2103
  · exact excluded_0011123023_2103
end Erdos831.RankedPlane.Replay
