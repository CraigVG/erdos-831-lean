module

public import SixReplay.C0010120323_2310
public import SixReplay.C0011021323_2301
public import SixReplay.C0011121323_2301
public import SixReplay.C0011021232_3201
public import SixReplay.C0011121232_3201
public import SixReplay.C0011123010_1023
public import SixReplay.C0011122313_1302
public import SixReplay.C0011022303_0312
public import SixReplay.C0011022313_1302
public import SixReplay.C0011122303_0312
public import SixReplay.C0011011232_3201
public import SixReplay.C0011022321_2130
public import SixReplay.C0011122023_2301
public import SixReplay.C0011021312_1230
public import SixReplay.C0011123032_3201
public import SixReplay.C0011021213_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket40 : List Nat := [291567,291578,291834,292602,292858,292869,293898,294048,294410,294560,294650,295775,295930,296719,296954,297743]
theorem sound40 (n : Nat) (h : n ∈ bucket40) : Excluded n := by
  simp only [bucket40,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120323_2310
  · exact excluded_0011021323_2301
  · exact excluded_0011121323_2301
  · exact excluded_0011021232_3201
  · exact excluded_0011121232_3201
  · exact excluded_0011123010_1023
  · exact excluded_0011122313_1302
  · exact excluded_0011022303_0312
  · exact excluded_0011022313_1302
  · exact excluded_0011122303_0312
  · exact excluded_0011011232_3201
  · exact excluded_0011022321_2130
  · exact excluded_0011122023_2301
  · exact excluded_0011021312_1230
  · exact excluded_0011123032_3201
  · exact excluded_0011021213_1320
end Erdos831.RankedPlane.Replay
