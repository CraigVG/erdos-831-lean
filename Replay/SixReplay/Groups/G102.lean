module

public import SixReplay.C0011122023_0132
public import SixReplay.C0011022321_3012
public import SixReplay.C0011222130_2103
public import SixReplay.C0011022310_2301
public import SixReplay.C0011011203_1230
public import SixReplay.C0011022301_2310
public import SixReplay.C0011122013_2031
public import SixReplay.C0011122310_2301
public import SixReplay.C0011232301_2310
public import SixReplay.C0011232310_2301
public import SixReplay.C0011221230_1203
public import SixReplay.C0011021230_1203
public import SixReplay.C0011231320_1302
public import SixReplay.C0011021203_1230
public import SixReplay.C0010230321_0312
public import SixReplay.C0012032301_2310

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket102 : List Nat := [736592,736677,737370,738042,738063,738223,738293,738298,738479,738554,738570,738826,739082,739087,739104,739119]
theorem sound102 (n : Nat) (h : n ∈ bucket102) : Excluded n := by
  simp only [bucket102,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122023_0132
  · exact excluded_0011022321_3012
  · exact excluded_0011222130_2103
  · exact excluded_0011022310_2301
  · exact excluded_0011011203_1230
  · exact excluded_0011022301_2310
  · exact excluded_0011122013_2031
  · exact excluded_0011122310_2301
  · exact excluded_0011232301_2310
  · exact excluded_0011232310_2301
  · exact excluded_0011221230_1203
  · exact excluded_0011021230_1203
  · exact excluded_0011231320_1302
  · exact excluded_0011021203_1230
  · exact excluded_0010230321_0312
  · exact excluded_0012032301_2310
end Erdos831.RankedPlane.Replay
