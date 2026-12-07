module

public import SixReplay.C0011122203_0132
public import SixReplay.C0011122230_3102
public import SixReplay.C0011022203_2031
public import SixReplay.C0011022213_2130
public import SixReplay.C0012033321_3210
public import SixReplay.C0011122203_2031
public import SixReplay.C0011122230_2301
public import SixReplay.C0011021123_1230
public import SixReplay.C0011123320_3201
public import SixReplay.C0011232213_2130
public import SixReplay.C0011023302_3021
public import SixReplay.C0011023312_3120
public import SixReplay.C0011123310_3102
public import SixReplay.C0011023301_3012
public import SixReplay.C0011021213_2130
public import SixReplay.C0012032321_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket83 : List Nat := [589136,589146,590325,590687,590703,590837,590842,591631,591866,591967,592373,592735,593242,593317,594783,594799]
theorem sound83 (n : Nat) (h : n ∈ bucket83) : Excluded n := by
  simp only [bucket83,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122203_0132
  · exact excluded_0011122230_3102
  · exact excluded_0011022203_2031
  · exact excluded_0011022213_2130
  · exact excluded_0012033321_3210
  · exact excluded_0011122203_2031
  · exact excluded_0011122230_2301
  · exact excluded_0011021123_1230
  · exact excluded_0011123320_3201
  · exact excluded_0011232213_2130
  · exact excluded_0011023302_3021
  · exact excluded_0011023312_3120
  · exact excluded_0011123310_3102
  · exact excluded_0011023301_3012
  · exact excluded_0011021213_2130
  · exact excluded_0012032321_3210
end Erdos831.RankedPlane.Replay
