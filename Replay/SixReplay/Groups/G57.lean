module

public import SixReplay.C0011021323_0321
public import SixReplay.C0011121323_0321
public import SixReplay.C0011122303_1302
public import SixReplay.C0011022313_0312
public import SixReplay.C0011011232_0231
public import SixReplay.C0011022303_1302
public import SixReplay.C0011122313_0312
public import SixReplay.C0012333220_3021
public import SixReplay.C0011222330_2031
public import SixReplay.C0011022330_2031
public import SixReplay.C0011011223_1320
public import SixReplay.C0011022331_2130
public import SixReplay.C0012133220_3021
public import SixReplay.C0011122330_2031
public import SixReplay.C0011121332_1230
public import SixReplay.C0011021332_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket57 : List Nat := [424176,424944,424970,425120,425200,425482,425632,426165,426229,426485,426767,426847,426933,426997,427023,427791]
theorem sound57 (n : Nat) (h : n ∈ bucket57) : Excluded n := by
  simp only [bucket57,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021323_0321
  · exact excluded_0011121323_0321
  · exact excluded_0011122303_1302
  · exact excluded_0011022313_0312
  · exact excluded_0011011232_0231
  · exact excluded_0011022303_1302
  · exact excluded_0011122313_0312
  · exact excluded_0012333220_3021
  · exact excluded_0011222330_2031
  · exact excluded_0011022330_2031
  · exact excluded_0011011223_1320
  · exact excluded_0011022331_2130
  · exact excluded_0012133220_3021
  · exact excluded_0011122330_2031
  · exact excluded_0011121332_1230
  · exact excluded_0011021332_1230
end Erdos831.RankedPlane.Replay
