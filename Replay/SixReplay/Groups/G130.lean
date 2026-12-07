module

public import SixReplay.C0011023301_3201
public import SixReplay.C0011021123_1023
public import SixReplay.C0011123320_3120
public import SixReplay.C0011232213_2013
public import SixReplay.C0011023312_3012
public import SixReplay.C0011023302_3102
public import SixReplay.C0011221230_2130
public import SixReplay.C0011232310_3210
public import SixReplay.C0011232301_3201
public import SixReplay.C0011021203_2103
public import SixReplay.C0011231320_3120
public import SixReplay.C0010120213_2013
public import SixReplay.C0010230321_3021
public import SixReplay.C0012032301_3201
public import SixReplay.C0011021230_2130
public import SixReplay.C0011222130_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket130 : List Nat := [919290,919813,919903,920741,920997,921178,921695,922031,922106,922202,922207,922213,922229,922234,922463,922895]
theorem sound130 (n : Nat) (h : n ∈ bucket130) : Excluded n := by
  simp only [bucket130,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011023301_3201
  · exact excluded_0011021123_1023
  · exact excluded_0011123320_3120
  · exact excluded_0011232213_2013
  · exact excluded_0011023312_3012
  · exact excluded_0011023302_3102
  · exact excluded_0011221230_2130
  · exact excluded_0011232310_3210
  · exact excluded_0011232301_3201
  · exact excluded_0011021203_2103
  · exact excluded_0011231320_3120
  · exact excluded_0010120213_2013
  · exact excluded_0010230321_3021
  · exact excluded_0012032301_3201
  · exact excluded_0011021230_2130
  · exact excluded_0011222130_1230
end Erdos831.RankedPlane.Replay
