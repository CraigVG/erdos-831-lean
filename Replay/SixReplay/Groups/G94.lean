module

public import SixReplay.C0011121233_2130
public import SixReplay.C0011232300_3201
public import SixReplay.C0011021233_2130
public import SixReplay.C0010120233_2031
public import SixReplay.C0011123200_2301
public import SixReplay.C0011222133_1230
public import SixReplay.C0011222033_0231
public import SixReplay.C0011011233_2130
public import SixReplay.C0011022311_3210
public import SixReplay.C0011122033_0231
public import SixReplay.C0010120311_3012
public import SixReplay.C0011123200_2103
public import SixReplay.C0010120233_2130
public import SixReplay.C0011021233_2031
public import SixReplay.C0011232300_3102
public import SixReplay.C0011121233_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket94 : List Nat := [659807,659962,660319,660341,660474,660751,660976,661343,661423,661488,663141,667994,668127,668149,668506,668661]
theorem sound94 (n : Nat) (h : n ∈ bucket94) : Excluded n := by
  simp only [bucket94,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121233_2130
  · exact excluded_0011232300_3201
  · exact excluded_0011021233_2130
  · exact excluded_0010120233_2031
  · exact excluded_0011123200_2301
  · exact excluded_0011222133_1230
  · exact excluded_0011222033_0231
  · exact excluded_0011011233_2130
  · exact excluded_0011022311_3210
  · exact excluded_0011122033_0231
  · exact excluded_0010120311_3012
  · exact excluded_0011123200_2103
  · exact excluded_0010120233_2130
  · exact excluded_0011021233_2031
  · exact excluded_0011232300_3102
  · exact excluded_0011121233_2031
end Erdos831.RankedPlane.Replay
