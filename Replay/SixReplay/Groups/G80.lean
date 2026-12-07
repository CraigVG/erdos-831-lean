module

public import SixReplay.C0011022313_1032
public import SixReplay.C0011122303_0132
public import SixReplay.C0011011232_3021
public import SixReplay.C0011122023_2130
public import SixReplay.C0011022321_2013
public import SixReplay.C0011232120_2301
public import SixReplay.C0011021310_1203
public import SixReplay.C0011021312_1023
public import SixReplay.C0011123032_3120
public import SixReplay.C0011021213_1032
public import SixReplay.C0012032321_2013
public import SixReplay.C0011123230_3102
public import SixReplay.C0011232130_3201
public import SixReplay.C0011021320_2103
public import SixReplay.C0011122310_1203
public import SixReplay.C0011122013_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket80 : List Nat := [572677,572752,572917,573791,573861,574714,574986,575749,575839,576773,576805,576858,578042,578138,578570,578575]
theorem sound80 (n : Nat) (h : n ∈ bucket80) : Excluded n := by
  simp only [bucket80,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022313_1032
  · exact excluded_0011122303_0132
  · exact excluded_0011011232_3021
  · exact excluded_0011122023_2130
  · exact excluded_0011022321_2013
  · exact excluded_0011232120_2301
  · exact excluded_0011021310_1203
  · exact excluded_0011021312_1023
  · exact excluded_0011123032_3120
  · exact excluded_0011021213_1032
  · exact excluded_0012032321_2013
  · exact excluded_0011123230_3102
  · exact excluded_0011232130_3201
  · exact excluded_0011021320_2103
  · exact excluded_0011122310_1203
  · exact excluded_0011122013_1230
end Erdos831.RankedPlane.Replay
