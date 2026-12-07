module

public import SixReplay.C0011123203_0213
public import SixReplay.C0011232302_0312
public import SixReplay.C0011123013_1023
public import SixReplay.C0011022302_0312
public import SixReplay.C0011022312_1302
public import SixReplay.C0011122302_0312
public import SixReplay.C0011122032_3012
public import SixReplay.C0011122023_2103
public import SixReplay.C0011022321_2031
public import SixReplay.C0011232120_2310
public import SixReplay.C0011021310_1230
public import SixReplay.C0011021213_1023
public import SixReplay.C0012032321_2031
public import SixReplay.C0011123230_3120
public import SixReplay.C0011021312_1032
public import SixReplay.C0011123032_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket114 : List Nat := [816800,817056,817157,818336,818698,818848,818853,819546,819701,820399,821007,821509,821557,821599,822533,822618]
theorem sound114 (n : Nat) (h : n ∈ bucket114) : Excluded n := by
  simp only [bucket114,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123203_0213
  · exact excluded_0011232302_0312
  · exact excluded_0011123013_1023
  · exact excluded_0011022302_0312
  · exact excluded_0011022312_1302
  · exact excluded_0011122302_0312
  · exact excluded_0011122032_3012
  · exact excluded_0011122023_2103
  · exact excluded_0011022321_2031
  · exact excluded_0011232120_2310
  · exact excluded_0011021310_1230
  · exact excluded_0011021213_1023
  · exact excluded_0012032321_2031
  · exact excluded_0011123230_3120
  · exact excluded_0011021312_1032
  · exact excluded_0011123032_3102
end Erdos831.RankedPlane.Replay
