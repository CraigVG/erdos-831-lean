module

public import SixReplay.C0011222130_0231
public import SixReplay.C0011022301_1203
public import SixReplay.C0011011203_3102
public import SixReplay.C0011122310_0213
public import SixReplay.C0011122013_3210
public import SixReplay.C0011021320_0123
public import SixReplay.C0011232130_0231
public import SixReplay.C0011021230_0132
public import SixReplay.C0011232301_1203
public import SixReplay.C0011232310_0213
public import SixReplay.C0010230321_1023
public import SixReplay.C0012032301_1203
public import SixReplay.C0011231320_0123
public import SixReplay.C0011021203_3102
public import SixReplay.C0010120213_3012
public import SixReplay.C0011221230_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket24 : List Nat := [185840,185866,185946,186016,186031,186448,186864,187472,187658,187808,187973,187978,187984,187994,188005,188240]
theorem sound24 (n : Nat) (h : n ∈ bucket24) : Excluded n := by
  simp only [bucket24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011222130_0231
  · exact excluded_0011022301_1203
  · exact excluded_0011011203_3102
  · exact excluded_0011122310_0213
  · exact excluded_0011122013_3210
  · exact excluded_0011021320_0123
  · exact excluded_0011232130_0231
  · exact excluded_0011021230_0132
  · exact excluded_0011232301_1203
  · exact excluded_0011232310_0213
  · exact excluded_0010230321_1023
  · exact excluded_0012032301_1203
  · exact excluded_0011231320_0123
  · exact excluded_0011021203_3102
  · exact excluded_0010120213_3012
  · exact excluded_0011221230_0132
end Erdos831.RankedPlane.Replay
