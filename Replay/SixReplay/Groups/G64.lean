module

public import SixReplay.C0011221230_2013
public import SixReplay.C0011021230_2013
public import SixReplay.C0011232301_3120
public import SixReplay.C0011232310_3021
public import SixReplay.C0010230321_3102
public import SixReplay.C0012032301_3120
public import SixReplay.C0011231320_3012
public import SixReplay.C0011021203_2310
public import SixReplay.C0010120213_2301
public import SixReplay.C0011021302_3210
public import SixReplay.C0011022310_3021
public import SixReplay.C0011222130_1023
public import SixReplay.C0011022301_3120
public import SixReplay.C0011011203_2310
public import SixReplay.C0011122013_0321
public import SixReplay.C0011122310_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket64 : List Nat := [467109,467365,467551,467701,467866,467871,467877,467887,467898,468911,469493,469509,469855,469935,470000,470005]
theorem sound64 (n : Nat) (h : n ∈ bucket64) : Excluded n := by
  simp only [bucket64,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221230_2013
  · exact excluded_0011021230_2013
  · exact excluded_0011232301_3120
  · exact excluded_0011232310_3021
  · exact excluded_0010230321_3102
  · exact excluded_0012032301_3120
  · exact excluded_0011231320_3012
  · exact excluded_0011021203_2310
  · exact excluded_0010120213_2301
  · exact excluded_0011021302_3210
  · exact excluded_0011022310_3021
  · exact excluded_0011222130_1023
  · exact excluded_0011022301_3120
  · exact excluded_0011011203_2310
  · exact excluded_0011122013_0321
  · exact excluded_0011122310_3021
end Erdos831.RankedPlane.Replay
