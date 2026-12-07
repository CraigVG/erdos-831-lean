module

public import SixReplay.C0011011232_2310
public import SixReplay.C0011122303_3021
public import SixReplay.C0011123010_0132
public import SixReplay.C0011021232_2301
public import SixReplay.C0011121232_2301
public import SixReplay.C0010120323_3210
public import SixReplay.C0011021323_3201
public import SixReplay.C0011121323_3201
public import SixReplay.C0011123010_0123
public import SixReplay.C0011122313_3102
public import SixReplay.C0011022303_3012
public import SixReplay.C0011022313_3102
public import SixReplay.C0011122303_3012
public import SixReplay.C0011011232_2301
public import SixReplay.C0011122332_2310
public import SixReplay.C0011022332_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket7 : List Nat := [76719,76789,77136,78586,78842,79599,79610,79866,80208,81242,81317,81498,81573,81658,82607,82682]
theorem sound7 (n : Nat) (h : n ∈ bucket7) : Excluded n := by
  simp only [bucket7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011232_2310
  · exact excluded_0011122303_3021
  · exact excluded_0011123010_0132
  · exact excluded_0011021232_2301
  · exact excluded_0011121232_2301
  · exact excluded_0010120323_3210
  · exact excluded_0011021323_3201
  · exact excluded_0011121323_3201
  · exact excluded_0011123010_0123
  · exact excluded_0011122313_3102
  · exact excluded_0011022303_3012
  · exact excluded_0011022313_3102
  · exact excluded_0011122303_3012
  · exact excluded_0011011232_2301
  · exact excluded_0011122332_2310
  · exact excluded_0011022332_2301
end Erdos831.RankedPlane.Replay
