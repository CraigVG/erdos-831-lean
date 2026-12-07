module

public import SixReplay.C0011022323_3021
public import SixReplay.C0011022323_3120
public import SixReplay.C0011122323_3021
public import SixReplay.C0012032121_1023
public import SixReplay.C0011021313_3012
public import SixReplay.C0011012323_3021
public import SixReplay.C0011021232_2031
public import SixReplay.C0011121232_2031
public import SixReplay.C0011123010_0213
public import SixReplay.C0010120323_3120
public import SixReplay.C0011021323_3021
public import SixReplay.C0011121323_3021
public import SixReplay.C0011122303_3102
public import SixReplay.C0011022313_3012
public import SixReplay.C0011011232_2031
public import SixReplay.C0011022303_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket17 : List Nat := [141813,142175,142325,142725,142757,142837,143861,144373,145056,145887,145909,146421,146778,146853,146933,147034]
theorem sound17 (n : Nat) (h : n ∈ bucket17) : Excluded n := by
  simp only [bucket17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022323_3021
  · exact excluded_0011022323_3120
  · exact excluded_0011122323_3021
  · exact excluded_0012032121_1023
  · exact excluded_0011021313_3012
  · exact excluded_0011012323_3021
  · exact excluded_0011021232_2031
  · exact excluded_0011121232_2031
  · exact excluded_0011123010_0213
  · exact excluded_0010120323_3120
  · exact excluded_0011021323_3021
  · exact excluded_0011121323_3021
  · exact excluded_0011122303_3102
  · exact excluded_0011022313_3012
  · exact excluded_0011011232_2031
  · exact excluded_0011022303_3102
end Erdos831.RankedPlane.Replay
