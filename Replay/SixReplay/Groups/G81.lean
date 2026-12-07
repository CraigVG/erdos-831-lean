module

public import SixReplay.C0011011203_0132
public import SixReplay.C0011022301_0213
public import SixReplay.C0011222130_3201
public import SixReplay.C0011022310_1203
public import SixReplay.C0011021302_0123
public import SixReplay.C0010120213_1032
public import SixReplay.C0011021203_0132
public import SixReplay.C0011231320_2103
public import SixReplay.C0012032301_0213
public import SixReplay.C0010230321_2013
public import SixReplay.C0011232310_1203
public import SixReplay.C0011232301_0213
public import SixReplay.C0011021230_3102
public import SixReplay.C0011221230_3102
public import SixReplay.C0011223023_2130
public import SixReplay.C0011123023_2130

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket81 : List Nat := [578640,578720,579066,579082,579664,580677,580688,580698,580704,580709,580874,581024,581210,581466,581727,581983]
theorem sound81 (n : Nat) (h : n ∈ bucket81) : Excluded n := by
  simp only [bucket81,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011203_0132
  · exact excluded_0011022301_0213
  · exact excluded_0011222130_3201
  · exact excluded_0011022310_1203
  · exact excluded_0011021302_0123
  · exact excluded_0010120213_1032
  · exact excluded_0011021203_0132
  · exact excluded_0011231320_2103
  · exact excluded_0012032301_0213
  · exact excluded_0010230321_2013
  · exact excluded_0011232310_1203
  · exact excluded_0011232301_0213
  · exact excluded_0011021230_3102
  · exact excluded_0011221230_3102
  · exact excluded_0011223023_2130
  · exact excluded_0011123023_2130
end Erdos831.RankedPlane.Replay
