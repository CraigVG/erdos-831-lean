module

public import SixReplay.C0011122032_1230
public import SixReplay.C0011022312_0213
public import SixReplay.C0011022302_1203
public import SixReplay.C0011123023_1320
public import SixReplay.C0011223023_1320
public import SixReplay.C0011123203_1302
public import SixReplay.C0011232302_1203
public import SixReplay.C0011021310_2013
public import SixReplay.C0011232120_3021
public import SixReplay.C0011123032_1230
public import SixReplay.C0011021312_0213
public import SixReplay.C0011022321_0123
public import SixReplay.C0011123230_1032
public import SixReplay.C0012032321_0123
public import SixReplay.C0011021213_0312
public import SixReplay.C0011023301_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket61 : List Nat := [447503,447648,448010,448527,449039,449546,449802,450981,451317,451599,451744,452688,453637,453776,453792,455258]
theorem sound61 (n : Nat) (h : n ∈ bucket61) : Excluded n := by
  simp only [bucket61,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122032_1230
  · exact excluded_0011022312_0213
  · exact excluded_0011022302_1203
  · exact excluded_0011123023_1320
  · exact excluded_0011223023_1320
  · exact excluded_0011123203_1302
  · exact excluded_0011232302_1203
  · exact excluded_0011021310_2013
  · exact excluded_0011232120_3021
  · exact excluded_0011123032_1230
  · exact excluded_0011021312_0213
  · exact excluded_0011022321_0123
  · exact excluded_0011123230_1032
  · exact excluded_0012032321_0123
  · exact excluded_0011021213_0312
  · exact excluded_0011023301_2103
end Erdos831.RankedPlane.Replay
