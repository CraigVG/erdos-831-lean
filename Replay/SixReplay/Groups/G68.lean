module

public import SixReplay.C0011021302_1230
public import SixReplay.C0011232301_2130
public import SixReplay.C0011232310_2031
public import SixReplay.C0011021230_1023
public import SixReplay.C0011221230_1023
public import SixReplay.C0011231320_1032
public import SixReplay.C0011021203_1320
public import SixReplay.C0010230321_0132
public import SixReplay.C0012032301_2130
public import SixReplay.C0010120213_0321
public import SixReplay.C0011232130_2013
public import SixReplay.C0011021320_1032
public import SixReplay.C0011123013_2301
public import SixReplay.C0011122032_1203
public import SixReplay.C0011122302_1230
public import SixReplay.C0011022312_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket68 : List Nat := [493327,493663,493813,493829,494085,494341,494351,494352,494367,494384,494757,494853,496634,496650,496655,496880]
theorem sound68 (n : Nat) (h : n ∈ bucket68) : Excluded n := by
  simp only [bucket68,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021302_1230
  · exact excluded_0011232301_2130
  · exact excluded_0011232310_2031
  · exact excluded_0011021230_1023
  · exact excluded_0011221230_1023
  · exact excluded_0011231320_1032
  · exact excluded_0011021203_1320
  · exact excluded_0010230321_0132
  · exact excluded_0012032301_2130
  · exact excluded_0010120213_0321
  · exact excluded_0011232130_2013
  · exact excluded_0011021320_1032
  · exact excluded_0011123013_2301
  · exact excluded_0011122032_1203
  · exact excluded_0011122302_1230
  · exact excluded_0011022312_0231
end Erdos831.RankedPlane.Replay
