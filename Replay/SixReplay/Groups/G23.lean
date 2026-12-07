module

public import SixReplay.C0011122330_0132
public import SixReplay.C0012133220_0123
public import SixReplay.C0011011223_3021
public import SixReplay.C0011222330_0132
public import SixReplay.C0012333220_0123
public import SixReplay.C0011122302_2103
public import SixReplay.C0011122032_2130
public import SixReplay.C0011022312_2013
public import SixReplay.C0011022302_2103
public import SixReplay.C0011123013_3210
public import SixReplay.C0011123023_3120
public import SixReplay.C0011223023_3120
public import SixReplay.C0011232302_2103
public import SixReplay.C0011123203_3102
public import SixReplay.C0011021302_2103
public import SixReplay.C0011022310_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket23 : List Nat := [179536,179600,179701,180048,180112,180570,180575,180645,180826,181935,182623,182879,183386,183642,184922,185504]
theorem sound23 (n : Nat) (h : n ∈ bucket23) : Excluded n := by
  simp only [bucket23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122330_0132
  · exact excluded_0012133220_0123
  · exact excluded_0011011223_3021
  · exact excluded_0011222330_0132
  · exact excluded_0012333220_0123
  · exact excluded_0011122302_2103
  · exact excluded_0011122032_2130
  · exact excluded_0011022312_2013
  · exact excluded_0011022302_2103
  · exact excluded_0011123013_3210
  · exact excluded_0011123023_3120
  · exact excluded_0011223023_3120
  · exact excluded_0011232302_2103
  · exact excluded_0011123203_3102
  · exact excluded_0011021302_2103
  · exact excluded_0011022310_0213
end Erdos831.RankedPlane.Replay
