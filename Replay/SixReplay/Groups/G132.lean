module

public import SixReplay.C0011123203_2103
public import SixReplay.C0011232302_3102
public import SixReplay.C0011123013_0213
public import SixReplay.C0011123023_0123
public import SixReplay.C0011223023_0123
public import SixReplay.C0011122032_0132
public import SixReplay.C0011022312_3012
public import SixReplay.C0011022302_3102
public import SixReplay.C0011222130_2130
public import SixReplay.C0011011203_1203
public import SixReplay.C0011122013_2013
public import SixReplay.C0011122310_2310
public import SixReplay.C0011022301_2301
public import SixReplay.C0011022310_2310
public import SixReplay.C0011232310_2310
public import SixReplay.C0011232301_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket132 : List Nat := [930138,930650,931488,932176,932432,933200,933285,933466,933983,934410,934565,934575,934650,934831,935087,935162]
theorem sound132 (n : Nat) (h : n ∈ bucket132) : Excluded n := by
  simp only [bucket132,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123203_2103
  · exact excluded_0011232302_3102
  · exact excluded_0011123013_0213
  · exact excluded_0011123023_0123
  · exact excluded_0011223023_0123
  · exact excluded_0011122032_0132
  · exact excluded_0011022312_3012
  · exact excluded_0011022302_3102
  · exact excluded_0011222130_2130
  · exact excluded_0011011203_1203
  · exact excluded_0011122013_2013
  · exact excluded_0011122310_2310
  · exact excluded_0011022301_2301
  · exact excluded_0011022310_2310
  · exact excluded_0011232310_2310
  · exact excluded_0011232301_2301
end Erdos831.RankedPlane.Replay
