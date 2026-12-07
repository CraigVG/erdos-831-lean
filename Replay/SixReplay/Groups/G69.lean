module

public import SixReplay.C0011022302_1230
public import SixReplay.C0011123203_1320
public import SixReplay.C0011232302_1230
public import SixReplay.C0011123023_1302
public import SixReplay.C0011223023_1302
public import SixReplay.C0011023301_2130
public import SixReplay.C0011123310_2031
public import SixReplay.C0011023312_0231
public import SixReplay.C0011232213_0321
public import SixReplay.C0011122230_1023
public import SixReplay.C0011122203_1320
public import SixReplay.C0012033321_0132
public import SixReplay.C0011022213_0321
public import SixReplay.C0011123320_1032
public import SixReplay.C0011021123_0312
public import SixReplay.C0011021310_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket69 : List Nat := [497423,497679,497935,498698,499466,500575,500725,500976,501488,501765,501775,501968,502000,502789,502944,504309]
theorem sound69 (n : Nat) (h : n ∈ bucket69) : Excluded n := by
  simp only [bucket69,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022302_1230
  · exact excluded_0011123203_1320
  · exact excluded_0011232302_1230
  · exact excluded_0011123023_1302
  · exact excluded_0011223023_1302
  · exact excluded_0011023301_2130
  · exact excluded_0011123310_2031
  · exact excluded_0011023312_0231
  · exact excluded_0011232213_0321
  · exact excluded_0011122230_1023
  · exact excluded_0011122203_1320
  · exact excluded_0012033321_0132
  · exact excluded_0011022213_0321
  · exact excluded_0011123320_1032
  · exact excluded_0011021123_0312
  · exact excluded_0011021310_2031
end Erdos831.RankedPlane.Replay
