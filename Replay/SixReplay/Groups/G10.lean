module

public import SixReplay.C0011011223_3201
public import SixReplay.C0012333220_0213
public import SixReplay.C0011222330_0312
public import SixReplay.C0011022302_2031
public import SixReplay.C0011022312_2130
public import SixReplay.C0011122302_2031
public import SixReplay.C0011122032_2301
public import SixReplay.C0011223023_3201
public import SixReplay.C0011123023_3201
public import SixReplay.C0011232302_2031
public import SixReplay.C0011123203_3021
public import SixReplay.C0011123013_3102
public import SixReplay.C0011021312_2130
public import SixReplay.C0011123032_2301
public import SixReplay.C0011022321_1230
public import SixReplay.C0011122023_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket10 : List Nat := [98042,98144,98208,98805,99167,99317,99322,99834,100346,100597,101365,101722,103263,103418,104207,104442]
theorem sound10 (n : Nat) (h : n ∈ bucket10) : Excluded n := by
  simp only [bucket10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011223_3201
  · exact excluded_0012333220_0213
  · exact excluded_0011222330_0312
  · exact excluded_0011022302_2031
  · exact excluded_0011022312_2130
  · exact excluded_0011122302_2031
  · exact excluded_0011122032_2301
  · exact excluded_0011223023_3201
  · exact excluded_0011123023_3201
  · exact excluded_0011232302_2031
  · exact excluded_0011123203_3021
  · exact excluded_0011123013_3102
  · exact excluded_0011021312_2130
  · exact excluded_0011123032_2301
  · exact excluded_0011022321_1230
  · exact excluded_0011122023_3201
end Erdos831.RankedPlane.Replay
