module

public import SixReplay.C0011232120_3012
public import SixReplay.C0011123032_1203
public import SixReplay.C0011021312_0231
public import SixReplay.C0011123230_1023
public import SixReplay.C0012032321_0132
public import SixReplay.C0011021213_0321
public import SixReplay.C0011122023_1302
public import SixReplay.C0011022321_0132
public import SixReplay.C0011222330_2013
public import SixReplay.C0012333220_3012
public import SixReplay.C0011022330_2013
public import SixReplay.C0011011223_1302
public import SixReplay.C0011022331_2103
public import SixReplay.C0011122330_2013
public import SixReplay.C0012133220_3012
public import SixReplay.C0011121332_1203

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket70 : List Nat := [504741,504842,505072,505861,506064,506096,506890,506960,508069,508133,508325,508426,508506,508581,508645,508938]
theorem sound70 (n : Nat) (h : n ∈ bucket70) : Excluded n := by
  simp only [bucket70,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232120_3012
  · exact excluded_0011123032_1203
  · exact excluded_0011021312_0231
  · exact excluded_0011123230_1023
  · exact excluded_0012032321_0132
  · exact excluded_0011021213_0321
  · exact excluded_0011122023_1302
  · exact excluded_0011022321_0132
  · exact excluded_0011222330_2013
  · exact excluded_0012333220_3012
  · exact excluded_0011022330_2013
  · exact excluded_0011011223_1302
  · exact excluded_0011022331_2103
  · exact excluded_0011122330_2013
  · exact excluded_0012133220_3012
  · exact excluded_0011121332_1203
end Erdos831.RankedPlane.Replay
