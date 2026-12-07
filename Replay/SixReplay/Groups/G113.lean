module

public import SixReplay.C0011231320_2310
public import SixReplay.C0012032301_0321
public import SixReplay.C0010230321_2301
public import SixReplay.C0011221230_3210
public import SixReplay.C0011232310_1320
public import SixReplay.C0011232301_0321
public import SixReplay.C0011021230_3210
public import SixReplay.C0011122013_1023
public import SixReplay.C0011122310_1320
public import SixReplay.C0011011203_0213
public import SixReplay.C0011022301_0321
public import SixReplay.C0011222130_3120
public import SixReplay.C0011022310_1320
public import SixReplay.C0011021302_0312
public import SixReplay.C0011223023_2013
public import SixReplay.C0011123023_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket113 : List Nat := [812207,812208,812218,812463,812559,812784,812975,813061,813071,813216,813296,813663,813839,814240,815269,815781]
theorem sound113 (n : Nat) (h : n ∈ bucket113) : Excluded n := by
  simp only [bucket113,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011231320_2310
  · exact excluded_0012032301_0321
  · exact excluded_0010230321_2301
  · exact excluded_0011221230_3210
  · exact excluded_0011232310_1320
  · exact excluded_0011232301_0321
  · exact excluded_0011021230_3210
  · exact excluded_0011122013_1023
  · exact excluded_0011122310_1320
  · exact excluded_0011011203_0213
  · exact excluded_0011022301_0321
  · exact excluded_0011222130_3120
  · exact excluded_0011022310_1320
  · exact excluded_0011021302_0312
  · exact excluded_0011223023_2013
  · exact excluded_0011123023_2013
end Erdos831.RankedPlane.Replay
