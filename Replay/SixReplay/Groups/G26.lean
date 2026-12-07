module

public import SixReplay.C0011122230_0132
public import SixReplay.C0011122203_3102
public import SixReplay.C0012033321_1023
public import SixReplay.C0011022213_3012
public import SixReplay.C0011022203_3102
public import SixReplay.C0011121232_2103
public import SixReplay.C0011021232_2103
public import SixReplay.C0011011232_2103
public import SixReplay.C0011122303_3210
public import SixReplay.C0011022303_3210
public import SixReplay.C0011123010_0321
public import SixReplay.C0011121323_3102
public import SixReplay.C0011021323_3102
public import SixReplay.C0010120323_3012
public import SixReplay.C0011021232_2013
public import SixReplay.C0011121232_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket26 : List Nat := [195920,195930,195973,196005,196186,201050,201306,202330,202415,202671,203760,204122,204378,204389,205221,205477]
theorem sound26 (n : Nat) (h : n ∈ bucket26) : Excluded n := by
  simp only [bucket26,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122230_0132
  · exact excluded_0011122203_3102
  · exact excluded_0012033321_1023
  · exact excluded_0011022213_3012
  · exact excluded_0011022203_3102
  · exact excluded_0011121232_2103
  · exact excluded_0011021232_2103
  · exact excluded_0011011232_2103
  · exact excluded_0011122303_3210
  · exact excluded_0011022303_3210
  · exact excluded_0011123010_0321
  · exact excluded_0011121323_3102
  · exact excluded_0011021323_3102
  · exact excluded_0010120323_3012
  · exact excluded_0011021232_2013
  · exact excluded_0011121232_2013
end Erdos831.RankedPlane.Replay
