module

public import SixReplay.C0011221230_2301
public import SixReplay.C0010120213_2130
public import SixReplay.C0012032301_3012
public import SixReplay.C0010230321_3210
public import SixReplay.C0011021203_2031
public import SixReplay.C0011231320_3201
public import SixReplay.C0011021230_2301
public import SixReplay.C0011232310_3102
public import SixReplay.C0011232301_3012
public import SixReplay.C0011021320_3201
public import SixReplay.C0011232130_1302
public import SixReplay.C0011021302_3021
public import SixReplay.C0011122013_0132
public import SixReplay.C0011122310_3102
public import SixReplay.C0011022301_3012
public import SixReplay.C0011011203_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket85 : List Nat := [602362,602591,602597,602607,602613,602618,602874,602970,603045,603898,603914,604661,605520,605530,605605,605685]
theorem sound85 (n : Nat) (h : n ∈ bucket85) : Excluded n := by
  simp only [bucket85,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221230_2301
  · exact excluded_0010120213_2130
  · exact excluded_0012032301_3012
  · exact excluded_0010230321_3210
  · exact excluded_0011021203_2031
  · exact excluded_0011231320_3201
  · exact excluded_0011021230_2301
  · exact excluded_0011232310_3102
  · exact excluded_0011232301_3012
  · exact excluded_0011021320_3201
  · exact excluded_0011232130_1302
  · exact excluded_0011021302_3021
  · exact excluded_0011122013_0132
  · exact excluded_0011122310_3102
  · exact excluded_0011022301_3012
  · exact excluded_0011011203_2031
end Erdos831.RankedPlane.Replay
