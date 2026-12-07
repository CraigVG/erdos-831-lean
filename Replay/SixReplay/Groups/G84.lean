module

public import SixReplay.C0011123230_2301
public import SixReplay.C0011022321_3210
public import SixReplay.C0011122023_0231
public import SixReplay.C0011021312_3120
public import SixReplay.C0011123032_0321
public import SixReplay.C0011232120_1203
public import SixReplay.C0011021310_3102
public import SixReplay.C0011232302_3021
public import SixReplay.C0011123203_2031
public import SixReplay.C0011223023_0231
public import SixReplay.C0011123023_0231
public import SixReplay.C0011022302_3021
public import SixReplay.C0011022312_3120
public import SixReplay.C0011122032_0321
public import SixReplay.C0011122302_3021
public import SixReplay.C0011123013_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket84 : List Nat := [594938,595887,595952,596831,596976,597258,597594,598773,599029,599536,600048,600565,600927,601072,601077,601424]
theorem sound84 (n : Nat) (h : n ∈ bucket84) : Excluded n := by
  simp only [bucket84,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123230_2301
  · exact excluded_0011022321_3210
  · exact excluded_0011122023_0231
  · exact excluded_0011021312_3120
  · exact excluded_0011123032_0321
  · exact excluded_0011232120_1203
  · exact excluded_0011021310_3102
  · exact excluded_0011232302_3021
  · exact excluded_0011123203_2031
  · exact excluded_0011223023_0231
  · exact excluded_0011123023_0231
  · exact excluded_0011022302_3021
  · exact excluded_0011022312_3120
  · exact excluded_0011122032_0321
  · exact excluded_0011122302_3021
  · exact excluded_0011123013_0132
end Erdos831.RankedPlane.Replay
