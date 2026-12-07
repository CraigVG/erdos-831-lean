module

public import SixReplay.C0012032301_3021
public import SixReplay.C0010230321_3201
public import SixReplay.C0011232310_3120
public import SixReplay.C0011232301_3021
public import SixReplay.C0011021230_2310
public import SixReplay.C0011232130_1320
public import SixReplay.C0011021320_3210
public import SixReplay.C0011122013_0123
public import SixReplay.C0011122310_3120
public import SixReplay.C0011011203_2013
public import SixReplay.C0011022301_3021
public import SixReplay.C0011222130_1320
public import SixReplay.C0011022310_3120
public import SixReplay.C0011021302_3012
public import SixReplay.C0011223023_0213
public import SixReplay.C0011123023_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket121 : List Nat := [860597,860602,860767,860917,861103,861711,862127,862544,862559,862629,862709,862735,863071,863653,865696,865952]
theorem sound121 (n : Nat) (h : n ∈ bucket121) : Excluded n := by
  simp only [bucket121,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032301_3021
  · exact excluded_0010230321_3201
  · exact excluded_0011232310_3120
  · exact excluded_0011232301_3021
  · exact excluded_0011021230_2310
  · exact excluded_0011232130_1320
  · exact excluded_0011021320_3210
  · exact excluded_0011122013_0123
  · exact excluded_0011122310_3120
  · exact excluded_0011011203_2013
  · exact excluded_0011022301_3021
  · exact excluded_0011222130_1320
  · exact excluded_0011022310_3120
  · exact excluded_0011021302_3012
  · exact excluded_0011223023_0213
  · exact excluded_0011123023_0213
end Erdos831.RankedPlane.Replay
