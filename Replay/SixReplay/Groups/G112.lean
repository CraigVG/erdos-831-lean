module

public import SixReplay.C0011021123_2103
public import SixReplay.C0011123320_2310
public import SixReplay.C0011022203_0213
public import SixReplay.C0011022213_1203
public import SixReplay.C0012033321_2301
public import SixReplay.C0011122203_0213
public import SixReplay.C0011122230_3210
public import SixReplay.C0011123310_1320
public import SixReplay.C0011023301_0321
public import SixReplay.C0011023302_0312
public import SixReplay.C0011232213_1203
public import SixReplay.C0011023312_1302
public import SixReplay.C0011232130_3120
public import SixReplay.C0011021320_2310
public import SixReplay.C0010120213_1203
public import SixReplay.C0011021203_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket112 : List Nat := [807514,807599,808096,808458,808506,808608,808623,808975,809200,810144,810250,810506,811615,811951,812170,812192]
theorem sound112 (n : Nat) (h : n ∈ bucket112) : Excluded n := by
  simp only [bucket112,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021123_2103
  · exact excluded_0011123320_2310
  · exact excluded_0011022203_0213
  · exact excluded_0011022213_1203
  · exact excluded_0012033321_2301
  · exact excluded_0011122203_0213
  · exact excluded_0011122230_3210
  · exact excluded_0011123310_1320
  · exact excluded_0011023301_0321
  · exact excluded_0011023302_0312
  · exact excluded_0011232213_1203
  · exact excluded_0011023312_1302
  · exact excluded_0011232130_3120
  · exact excluded_0011021320_2310
  · exact excluded_0010120213_1203
  · exact excluded_0011021203_0213
end Erdos831.RankedPlane.Replay
