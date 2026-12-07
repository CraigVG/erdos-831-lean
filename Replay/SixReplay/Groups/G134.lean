module

public import SixReplay.C0011022203_1203
public import SixReplay.C0011123320_1320
public import SixReplay.C0011021123_0123
public import SixReplay.C0011023312_0312
public import SixReplay.C0011232213_0213
public import SixReplay.C0011023302_1302
public import SixReplay.C0011232120_3120
public import SixReplay.C0011021310_2310
public import SixReplay.C0011123230_1230
public import SixReplay.C0011021213_0213
public import SixReplay.C0012032321_0321
public import SixReplay.C0011122023_1023
public import SixReplay.C0011022321_0321
public import SixReplay.C0011123032_1032
public import SixReplay.C0011021312_0312
public import SixReplay.C0011123013_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket134 : List Nat := [939530,940047,940112,941216,941472,941578,942687,943023,943119,943264,943280,944133,944368,945157,945312,946853]
theorem sound134 (n : Nat) (h : n ∈ bucket134) : Excluded n := by
  simp only [bucket134,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022203_1203
  · exact excluded_0011123320_1320
  · exact excluded_0011021123_0123
  · exact excluded_0011023312_0312
  · exact excluded_0011232213_0213
  · exact excluded_0011023302_1302
  · exact excluded_0011232120_3120
  · exact excluded_0011021310_2310
  · exact excluded_0011123230_1230
  · exact excluded_0011021213_0213
  · exact excluded_0012032321_0321
  · exact excluded_0011122023_1023
  · exact excluded_0011022321_0321
  · exact excluded_0011123032_1032
  · exact excluded_0011021312_0312
  · exact excluded_0011123013_2013
end Erdos831.RankedPlane.Replay
