module

public import SixReplay.C0011222130_0123
public import SixReplay.C0011022301_1320
public import SixReplay.C0011011203_3210
public import SixReplay.C0011122310_0321
public import SixReplay.C0011122013_3021
public import SixReplay.C0011021320_0312
public import SixReplay.C0011232130_0123
public import SixReplay.C0011123032_2013
public import SixReplay.C0011021312_2301
public import SixReplay.C0011123230_0213
public import SixReplay.C0012032321_1302
public import SixReplay.C0011021213_3201
public import SixReplay.C0011021310_0321
public import SixReplay.C0011232120_0132
public import SixReplay.C0011022321_1302
public import SixReplay.C0011122023_3012

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket30 : List Nat := [223824,224015,224175,224240,224245,224416,224848,225957,226042,226976,227018,227066,227568,228176,228874,229029]
theorem sound30 (n : Nat) (h : n ∈ bucket30) : Excluded n := by
  simp only [bucket30,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011222130_0123
  · exact excluded_0011022301_1320
  · exact excluded_0011011203_3210
  · exact excluded_0011122310_0321
  · exact excluded_0011122013_3021
  · exact excluded_0011021320_0312
  · exact excluded_0011232130_0123
  · exact excluded_0011123032_2013
  · exact excluded_0011021312_2301
  · exact excluded_0011123230_0213
  · exact excluded_0012032321_1302
  · exact excluded_0011021213_3201
  · exact excluded_0011021310_0321
  · exact excluded_0011232120_0132
  · exact excluded_0011022321_1302
  · exact excluded_0011122023_3012
end Erdos831.RankedPlane.Replay
