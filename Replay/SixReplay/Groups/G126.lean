module

public import SixReplay.C0011123230_1320
public import SixReplay.C0011021213_0123
public import SixReplay.C0012032321_0231
public import SixReplay.C0011123032_1302
public import SixReplay.C0011021312_0132
public import SixReplay.C0011123310_2130
public import SixReplay.C0011023301_2031
public import SixReplay.C0011123320_1230
public import SixReplay.C0011021123_0213
public import SixReplay.C0011122203_1023
public import SixReplay.C0011122230_1320
public import SixReplay.C0011022213_0123
public import SixReplay.C0012033321_0231
public import SixReplay.C0011022203_1023
public import SixReplay.C0011023312_0132
public import SixReplay.C0011023302_1032

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket126 : List Nat := [890895,890960,890992,891914,891984,893279,893429,893967,894112,894981,894991,895056,895088,895237,896080,896261]
theorem sound126 (n : Nat) (h : n ∈ bucket126) : Excluded n := by
  simp only [bucket126,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123230_1320
  · exact excluded_0011021213_0123
  · exact excluded_0012032321_0231
  · exact excluded_0011123032_1302
  · exact excluded_0011021312_0132
  · exact excluded_0011123310_2130
  · exact excluded_0011023301_2031
  · exact excluded_0011123320_1230
  · exact excluded_0011021123_0213
  · exact excluded_0011122203_1023
  · exact excluded_0011122230_1320
  · exact excluded_0011022213_0123
  · exact excluded_0012033321_0231
  · exact excluded_0011022203_1023
  · exact excluded_0011023312_0132
  · exact excluded_0011023302_1032
end Erdos831.RankedPlane.Replay
