module

public import SixReplay.C0011021310_0123
public import SixReplay.C0011232120_0231
public import SixReplay.C0012032321_1203
public import SixReplay.C0011021213_3102
public import SixReplay.C0011123230_0312
public import SixReplay.C0011021302_2013
public import SixReplay.C0011021320_0213
public import SixReplay.C0011232130_0321
public import SixReplay.C0011022310_0123
public import SixReplay.C0011022301_1023
public import SixReplay.C0011122310_0123
public import SixReplay.C0011122013_3120
public import SixReplay.C0011011203_3012
public import SixReplay.C0011222130_0321
public import SixReplay.C0011021230_0312
public import SixReplay.C0012032301_1023

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket14 : List Nat := [120912,121328,122442,122458,122528,123301,124064,124656,125008,125189,125264,125279,125349,125680,126112,126341]
theorem sound14 (n : Nat) (h : n ∈ bucket14) : Excluded n := by
  simp only [bucket14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021310_0123
  · exact excluded_0011232120_0231
  · exact excluded_0012032321_1203
  · exact excluded_0011021213_3102
  · exact excluded_0011123230_0312
  · exact excluded_0011021302_2013
  · exact excluded_0011021320_0213
  · exact excluded_0011232130_0321
  · exact excluded_0011022310_0123
  · exact excluded_0011022301_1023
  · exact excluded_0011122310_0123
  · exact excluded_0011122013_3120
  · exact excluded_0011011203_3012
  · exact excluded_0011222130_0321
  · exact excluded_0011021230_0312
  · exact excluded_0012032301_1023
end Erdos831.RankedPlane.Replay
