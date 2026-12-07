module

public import SixReplay.C0011221230_2103
public import SixReplay.C0011232301_3210
public import SixReplay.C0011232310_3201
public import SixReplay.C0011021230_2103
public import SixReplay.C0011231320_3102
public import SixReplay.C0011021203_2130
public import SixReplay.C0010230321_3012
public import SixReplay.C0012032301_3210
public import SixReplay.C0010120213_2031
public import SixReplay.C0011222130_1203
public import SixReplay.C0011022310_3201
public import SixReplay.C0011011203_2130
public import SixReplay.C0011022301_3210
public import SixReplay.C0011122013_0231
public import SixReplay.C0011021302_3120
public import SixReplay.C0011232130_1203

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket100 : List Nat := [725082,725423,725498,725594,725850,725855,725861,725871,725877,726282,726778,726879,726959,727024,727903,728330]
theorem sound100 (n : Nat) (h : n ∈ bucket100) : Excluded n := by
  simp only [bucket100,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221230_2103
  · exact excluded_0011232301_3210
  · exact excluded_0011232310_3201
  · exact excluded_0011021230_2103
  · exact excluded_0011231320_3102
  · exact excluded_0011021203_2130
  · exact excluded_0010230321_3012
  · exact excluded_0012032301_3210
  · exact excluded_0010120213_2031
  · exact excluded_0011222130_1203
  · exact excluded_0011022310_3201
  · exact excluded_0011011203_2130
  · exact excluded_0011022301_3210
  · exact excluded_0011122013_0231
  · exact excluded_0011021302_3120
  · exact excluded_0011232130_1203
end Erdos831.RankedPlane.Replay
