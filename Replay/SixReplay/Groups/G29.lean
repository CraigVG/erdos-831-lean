module

public import SixReplay.C0011022203_3210
public import SixReplay.C0011023301_1320
public import SixReplay.C0011123310_0321
public import SixReplay.C0011021123_3102
public import SixReplay.C0011123320_0312
public import SixReplay.C0011021302_2310
public import SixReplay.C0011021230_0213
public import SixReplay.C0011221230_0213
public import SixReplay.C0011232301_1320
public import SixReplay.C0011232310_0321
public import SixReplay.C0010230321_1302
public import SixReplay.C0012032301_1320
public import SixReplay.C0011231320_0312
public import SixReplay.C0011021203_3210
public import SixReplay.C0010120213_3201
public import SixReplay.C0011022310_0321

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket29 : List Nat := [219055,219919,220144,220762,220832,222127,222368,222624,222735,222960,223114,223119,223136,223151,223162,223472]
theorem sound29 (n : Nat) (h : n ∈ bucket29) : Excluded n := by
  simp only [bucket29,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022203_3210
  · exact excluded_0011023301_1320
  · exact excluded_0011123310_0321
  · exact excluded_0011021123_3102
  · exact excluded_0011123320_0312
  · exact excluded_0011021302_2310
  · exact excluded_0011021230_0213
  · exact excluded_0011221230_0213
  · exact excluded_0011232301_1320
  · exact excluded_0011232310_0321
  · exact excluded_0010230321_1302
  · exact excluded_0012032301_1320
  · exact excluded_0011231320_0312
  · exact excluded_0011021203_3210
  · exact excluded_0010120213_3201
  · exact excluded_0011022310_0321
end Erdos831.RankedPlane.Replay
