module

public import SixReplay.C0011012323_1302
public import SixReplay.C0012032121_3102
public import SixReplay.C0011021313_2301
public import SixReplay.C0011012323_0312
public import SixReplay.C0012032121_0132
public import SixReplay.C0011021313_0321
public import SixReplay.C0011122323_1302
public import SixReplay.C0011022323_0312
public import SixReplay.C0011022323_1302
public import SixReplay.C0011122323_0312
public import SixReplay.C0011222130_2013
public import SixReplay.C0011022310_2031
public import SixReplay.C0011011203_1320
public import SixReplay.C0011022301_2130
public import SixReplay.C0011122310_2031
public import SixReplay.C0011122013_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket67 : List Nat := [487946,488154,488186,489632,489680,489712,490506,490656,491018,491168,491685,492021,492303,492383,492533,492538]
theorem sound67 (n : Nat) (h : n ∈ bucket67) : Excluded n := by
  simp only [bucket67,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011012323_1302
  · exact excluded_0012032121_3102
  · exact excluded_0011021313_2301
  · exact excluded_0011012323_0312
  · exact excluded_0012032121_0132
  · exact excluded_0011021313_0321
  · exact excluded_0011122323_1302
  · exact excluded_0011022323_0312
  · exact excluded_0011022323_1302
  · exact excluded_0011122323_0312
  · exact excluded_0011222130_2013
  · exact excluded_0011022310_2031
  · exact excluded_0011011203_1320
  · exact excluded_0011022301_2130
  · exact excluded_0011122310_2031
  · exact excluded_0011122013_2301
end Erdos831.RankedPlane.Replay
