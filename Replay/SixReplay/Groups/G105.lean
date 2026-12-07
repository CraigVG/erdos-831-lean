module

public import SixReplay.C0011122023_1032
public import SixReplay.C0011011232_1023
public import SixReplay.C0011122303_2130
public import SixReplay.C0011022303_2130
public import SixReplay.C0011122313_2031
public import SixReplay.C0011123010_3201
public import SixReplay.C0011121232_1023
public import SixReplay.C0011021232_1023
public import SixReplay.C0011121323_1032
public import SixReplay.C0011021323_1032
public import SixReplay.C0010120323_0132
public import SixReplay.C0011123010_2301
public import SixReplay.C0011122303_1230
public import SixReplay.C0011011232_0123
public import SixReplay.C0011022313_0231
public import SixReplay.C0011022303_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket105 : List Nat := [752645,753925,754015,754527,754677,755706,755717,755973,756741,756997,757008,758778,758799,758864,759024,759567]
theorem sound105 (n : Nat) (h : n ∈ bucket105) : Excluded n := by
  simp only [bucket105,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122023_1032
  · exact excluded_0011011232_1023
  · exact excluded_0011122303_2130
  · exact excluded_0011022303_2130
  · exact excluded_0011122313_2031
  · exact excluded_0011123010_3201
  · exact excluded_0011121232_1023
  · exact excluded_0011021232_1023
  · exact excluded_0011121323_1032
  · exact excluded_0011021323_1032
  · exact excluded_0010120323_0132
  · exact excluded_0011123010_2301
  · exact excluded_0011122303_1230
  · exact excluded_0011011232_0123
  · exact excluded_0011022313_0231
  · exact excluded_0011022303_1230
end Erdos831.RankedPlane.Replay
