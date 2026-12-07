module

public import SixReplay.C0011123013_2031
public import SixReplay.C0011123203_1230
public import SixReplay.C0011232302_1320
public import SixReplay.C0011122032_1023
public import SixReplay.C0011122302_1320
public import SixReplay.C0011022312_0321
public import SixReplay.C0011022302_1320
public import SixReplay.C0011123023_1032
public import SixReplay.C0011223023_1032
public import SixReplay.C0011021310_2301
public import SixReplay.C0011232120_3102
public import SixReplay.C0011123230_1203
public import SixReplay.C0012032321_0312
public import SixReplay.C0011021213_0231
public import SixReplay.C0011123032_1023
public import SixReplay.C0011021312_0321

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket104 : List Nat := [746485,746511,747023,747525,747535,747760,748303,748549,749317,750330,750426,750602,750816,750832,751621,751856]
theorem sound104 (n : Nat) (h : n ∈ bucket104) : Excluded n := by
  simp only [bucket104,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123013_2031
  · exact excluded_0011123203_1230
  · exact excluded_0011232302_1320
  · exact excluded_0011122032_1023
  · exact excluded_0011122302_1320
  · exact excluded_0011022312_0321
  · exact excluded_0011022302_1320
  · exact excluded_0011123023_1032
  · exact excluded_0011223023_1032
  · exact excluded_0011021310_2301
  · exact excluded_0011232120_3102
  · exact excluded_0011123230_1203
  · exact excluded_0012032321_0312
  · exact excluded_0011021213_0231
  · exact excluded_0011123032_1023
  · exact excluded_0011021312_0321
end Erdos831.RankedPlane.Replay
