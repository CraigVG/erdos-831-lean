module

public import SixReplay.C0011122230_0123
public import SixReplay.C0011122203_3120
public import SixReplay.C0012033321_1032
public import SixReplay.C0011022213_3021
public import SixReplay.C0011022203_3120
public import SixReplay.C0011123320_0132
public import SixReplay.C0011021123_3012
public import SixReplay.C0011123032_2103
public import SixReplay.C0011021312_2031
public import SixReplay.C0011021310_0231
public import SixReplay.C0011232120_0312
public import SixReplay.C0011123230_0123
public import SixReplay.C0012032321_1032
public import SixReplay.C0011021213_3021
public import SixReplay.C0011022321_1032
public import SixReplay.C0011122023_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket33 : List Nat := [239952,239967,240069,240117,240479,240976,241061,242010,242165,242928,243616,244048,244165,244213,244997,245082]
theorem sound33 (n : Nat) (h : n ∈ bucket33) : Excluded n := by
  simp only [bucket33,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122230_0123
  · exact excluded_0011122203_3120
  · exact excluded_0012033321_1032
  · exact excluded_0011022213_3021
  · exact excluded_0011022203_3120
  · exact excluded_0011123320_0132
  · exact excluded_0011021123_3012
  · exact excluded_0011123032_2103
  · exact excluded_0011021312_2031
  · exact excluded_0011021310_0231
  · exact excluded_0011232120_0312
  · exact excluded_0011123230_0123
  · exact excluded_0012032321_1032
  · exact excluded_0011021213_3021
  · exact excluded_0011022321_1032
  · exact excluded_0011122023_3102
end Erdos831.RankedPlane.Replay
