module

public import SixReplay.C0011021123_2301
public import SixReplay.C0011023302_0213
public import SixReplay.C0011023312_1203
public import SixReplay.C0011232213_1302
public import SixReplay.C0011123310_1023
public import SixReplay.C0011023301_0123
public import SixReplay.C0011022203_0312
public import SixReplay.C0011022213_1302
public import SixReplay.C0012033321_2103
public import SixReplay.C0011122203_0312
public import SixReplay.C0011122230_3012
public import SixReplay.C0011122233_2310
public import SixReplay.C0011022233_2301
public import SixReplay.C0011022233_2310
public import SixReplay.C0011122233_2301
public import SixReplay.C0011021133_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket46 : List Nat := [324346,324768,325130,325386,325637,325712,326816,327178,327194,327328,327333,328367,328442,328623,328698,330511]
theorem sound46 (n : Nat) (h : n ∈ bucket46) : Excluded n := by
  simp only [bucket46,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021123_2301
  · exact excluded_0011023302_0213
  · exact excluded_0011023312_1203
  · exact excluded_0011232213_1302
  · exact excluded_0011123310_1023
  · exact excluded_0011023301_0123
  · exact excluded_0011022203_0312
  · exact excluded_0011022213_1302
  · exact excluded_0012033321_2103
  · exact excluded_0011122203_0312
  · exact excluded_0011122230_3012
  · exact excluded_0011122233_2310
  · exact excluded_0011022233_2301
  · exact excluded_0011022233_2310
  · exact excluded_0011122233_2301
  · exact excluded_0011021133_1320
end Erdos831.RankedPlane.Replay
