module

public import SixReplay.C0011123310_0132
public import SixReplay.C0011021302_2031
public import SixReplay.C0011021320_0231
public import SixReplay.C0011232130_0312
public import SixReplay.C0011021230_0321
public import SixReplay.C0012032301_1032
public import SixReplay.C0010230321_1230
public import SixReplay.C0010120213_3120
public import SixReplay.C0011231320_0231
public import SixReplay.C0011021203_3021
public import SixReplay.C0011221230_0321
public import SixReplay.C0011232301_1032
public import SixReplay.C0011232310_0132
public import SixReplay.C0011022310_0132
public import SixReplay.C0011022301_1032
public import SixReplay.C0011122310_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket12 : List Nat := [109904,111093,111856,112544,112880,113093,113103,113119,113136,113141,113392,113413,113488,113744,113925,114000]
theorem sound12 (n : Nat) (h : n ∈ bucket12) : Excluded n := by
  simp only [bucket12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123310_0132
  · exact excluded_0011021302_2031
  · exact excluded_0011021320_0231
  · exact excluded_0011232130_0312
  · exact excluded_0011021230_0321
  · exact excluded_0012032301_1032
  · exact excluded_0010230321_1230
  · exact excluded_0010120213_3120
  · exact excluded_0011231320_0231
  · exact excluded_0011021203_3021
  · exact excluded_0011221230_0321
  · exact excluded_0011232301_1032
  · exact excluded_0011232310_0132
  · exact excluded_0011022310_0132
  · exact excluded_0011022301_1032
  · exact excluded_0011122310_0132
end Erdos831.RankedPlane.Replay
