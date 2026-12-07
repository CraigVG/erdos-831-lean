module

public import SixReplay.C0012032321_1230
public import SixReplay.C0011021213_3120
public import SixReplay.C0011123230_0321
public import SixReplay.C0011021310_0132
public import SixReplay.C0011232120_0213
public import SixReplay.C0011023302_2031
public import SixReplay.C0011232213_3120
public import SixReplay.C0011023312_2130
public import SixReplay.C0011021123_3210
public import SixReplay.C0011123320_0231
public import SixReplay.C0011022203_3021
public import SixReplay.C0012033321_1230
public import SixReplay.C0011022213_3120
public import SixReplay.C0011122230_0321
public import SixReplay.C0011122203_3021
public import SixReplay.C0011023301_1032

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket11 : List Nat := [105295,105311,105456,105552,105888,106997,107103,107359,108463,108528,109045,109391,109407,109552,109557,109829]
theorem sound11 (n : Nat) (h : n ∈ bucket11) : Excluded n := by
  simp only [bucket11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032321_1230
  · exact excluded_0011021213_3120
  · exact excluded_0011123230_0321
  · exact excluded_0011021310_0132
  · exact excluded_0011232120_0213
  · exact excluded_0011023302_2031
  · exact excluded_0011232213_3120
  · exact excluded_0011023312_2130
  · exact excluded_0011021123_3210
  · exact excluded_0011123320_0231
  · exact excluded_0011022203_3021
  · exact excluded_0012033321_1230
  · exact excluded_0011022213_3120
  · exact excluded_0011122230_0321
  · exact excluded_0011122203_3021
  · exact excluded_0011023301_1032
end Erdos831.RankedPlane.Replay
