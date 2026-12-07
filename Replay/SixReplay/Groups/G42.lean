module

public import SixReplay.C0011232213_1320
public import SixReplay.C0011023312_1230
public import SixReplay.C0011022203_0321
public import SixReplay.C0011022213_1320
public import SixReplay.C0012033321_2130
public import SixReplay.C0011122203_0321
public import SixReplay.C0011122230_3021
public import SixReplay.C0011123310_1032
public import SixReplay.C0011023301_0132
public import SixReplay.C0011021320_2031
public import SixReplay.C0011232130_3012
public import SixReplay.C0011021302_0231
public import SixReplay.C0010120213_1320
public import SixReplay.C0012032301_0132
public import SixReplay.C0010230321_2130
public import SixReplay.C0011021203_0321

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket42 : List Nat := [304655,304911,305392,305935,305951,306160,306165,306181,306256,307701,308133,308464,309455,309456,309471,309488]
theorem sound42 (n : Nat) (h : n ∈ bucket42) : Excluded n := by
  simp only [bucket42,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232213_1320
  · exact excluded_0011023312_1230
  · exact excluded_0011022203_0321
  · exact excluded_0011022213_1320
  · exact excluded_0012033321_2130
  · exact excluded_0011122203_0321
  · exact excluded_0011122230_3021
  · exact excluded_0011123310_1032
  · exact excluded_0011023301_0132
  · exact excluded_0011021320_2031
  · exact excluded_0011232130_3012
  · exact excluded_0011021302_0231
  · exact excluded_0010120213_1320
  · exact excluded_0012032301_0132
  · exact excluded_0010230321_2130
  · exact excluded_0011021203_0321
end Erdos831.RankedPlane.Replay
