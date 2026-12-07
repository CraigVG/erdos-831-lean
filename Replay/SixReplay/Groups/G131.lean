module

public import SixReplay.C0011011203_2103
public import SixReplay.C0011122013_0213
public import SixReplay.C0011122310_3210
public import SixReplay.C0011022301_3201
public import SixReplay.C0011022310_3210
public import SixReplay.C0011232130_1230
public import SixReplay.C0011021320_3120
public import SixReplay.C0011021302_3102
public import SixReplay.C0011123230_2130
public import SixReplay.C0012032321_3021
public import SixReplay.C0011232120_1320
public import SixReplay.C0011021310_3210
public import SixReplay.C0011122023_0123
public import SixReplay.C0011022321_3021
public import SixReplay.C0011123032_0132
public import SixReplay.C0011021312_3012

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket131 : List Nat := [923226,923296,923311,923386,923567,923919,924511,925274,926047,926133,927247,927663,928080,928245,929104,929189]
theorem sound131 (n : Nat) (h : n ∈ bucket131) : Excluded n := by
  simp only [bucket131,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011203_2103
  · exact excluded_0011122013_0213
  · exact excluded_0011122310_3210
  · exact excluded_0011022301_3201
  · exact excluded_0011022310_3210
  · exact excluded_0011232130_1230
  · exact excluded_0011021320_3120
  · exact excluded_0011021302_3102
  · exact excluded_0011123230_2130
  · exact excluded_0012032321_3021
  · exact excluded_0011232120_1320
  · exact excluded_0011021310_3210
  · exact excluded_0011122023_0123
  · exact excluded_0011022321_3021
  · exact excluded_0011123032_0132
  · exact excluded_0011021312_3012
end Erdos831.RankedPlane.Replay
