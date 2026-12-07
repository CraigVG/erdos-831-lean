module

public import SixReplay.C0011123013_1230
public import SixReplay.C0011022302_0123
public import SixReplay.C0011022312_1023
public import SixReplay.C0011122302_0123
public import SixReplay.C0011122032_3120
public import SixReplay.C0011123203_0132
public import SixReplay.C0011123320_2103
public import SixReplay.C0011021123_2031
public import SixReplay.C0011123310_1203
public import SixReplay.C0011023301_0213
public import SixReplay.C0011023302_0123
public import SixReplay.C0011023312_1023
public import SixReplay.C0011232213_1032
public import SixReplay.C0011022203_0132
public import SixReplay.C0011022213_1032
public import SixReplay.C0012033321_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket82 : List Nat := [582671,583760,583941,584016,584031,585040,586074,586229,586762,586912,587856,588037,588549,588880,589061,589093]
theorem sound82 (n : Nat) (h : n ∈ bucket82) : Excluded n := by
  simp only [bucket82,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123013_1230
  · exact excluded_0011022302_0123
  · exact excluded_0011022312_1023
  · exact excluded_0011122302_0123
  · exact excluded_0011122032_3120
  · exact excluded_0011123203_0132
  · exact excluded_0011123320_2103
  · exact excluded_0011021123_2031
  · exact excluded_0011123310_1203
  · exact excluded_0011023301_0213
  · exact excluded_0011023302_0123
  · exact excluded_0011023312_1023
  · exact excluded_0011232213_1032
  · exact excluded_0011022203_0132
  · exact excluded_0011022213_1032
  · exact excluded_0012033321_2013
end Erdos831.RankedPlane.Replay
