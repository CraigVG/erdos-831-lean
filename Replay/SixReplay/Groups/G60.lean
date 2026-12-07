module

public import SixReplay.C0011122310_2013
public import SixReplay.C0011122013_2310
public import SixReplay.C0011021302_1203
public import SixReplay.C0011232130_2031
public import SixReplay.C0011021320_1023
public import SixReplay.C0011232301_2103
public import SixReplay.C0011232310_2013
public import SixReplay.C0011021230_1032
public import SixReplay.C0011231320_1023
public import SixReplay.C0011021203_1302
public import SixReplay.C0010230321_0123
public import SixReplay.C0012032301_2103
public import SixReplay.C0010120213_0312
public import SixReplay.C0011221230_1032
public import SixReplay.C0011123013_2310
public import SixReplay.C0011122302_1203

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket60 : List Nat := [443045,443055,443914,444661,444677,445530,445605,445701,445957,445962,445968,445978,445984,446213,447151,447498]
theorem sound60 (n : Nat) (h : n ∈ bucket60) : Excluded n := by
  simp only [bucket60,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122310_2013
  · exact excluded_0011122013_2310
  · exact excluded_0011021302_1203
  · exact excluded_0011232130_2031
  · exact excluded_0011021320_1023
  · exact excluded_0011232301_2103
  · exact excluded_0011232310_2013
  · exact excluded_0011021230_1032
  · exact excluded_0011231320_1023
  · exact excluded_0011021203_1302
  · exact excluded_0010230321_0123
  · exact excluded_0012032301_2103
  · exact excluded_0010120213_0312
  · exact excluded_0011221230_1032
  · exact excluded_0011123013_2310
  · exact excluded_0011122302_1203
end Erdos831.RankedPlane.Replay
