module

public import SixReplay.C0011122313_1230
public import SixReplay.C0011022303_0231
public import SixReplay.C0011022313_1230
public import SixReplay.C0011011232_3120
public import SixReplay.C0011122303_0231
public import SixReplay.C0011121232_3120
public import SixReplay.C0011021232_3120
public import SixReplay.C0011123010_1302
public import SixReplay.C0010120323_2130
public import SixReplay.C0011021323_2031
public import SixReplay.C0011121323_2031
public import SixReplay.C0011123010_1203
public import SixReplay.C0011021232_3021
public import SixReplay.C0011121232_3021
public import SixReplay.C0011122313_1032
public import SixReplay.C0011022303_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket79 : List Nat := [562191,562416,562959,563039,563184,563551,564063,564234,569823,569845,570357,570378,571893,572405,572421,572496]
theorem sound79 (n : Nat) (h : n ∈ bucket79) : Excluded n := by
  simp only [bucket79,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122313_1230
  · exact excluded_0011022303_0231
  · exact excluded_0011022313_1230
  · exact excluded_0011011232_3120
  · exact excluded_0011122303_0231
  · exact excluded_0011121232_3120
  · exact excluded_0011021232_3120
  · exact excluded_0011123010_1302
  · exact excluded_0010120323_2130
  · exact excluded_0011021323_2031
  · exact excluded_0011121323_2031
  · exact excluded_0011123010_1203
  · exact excluded_0011021232_3021
  · exact excluded_0011121232_3021
  · exact excluded_0011122313_1032
  · exact excluded_0011022303_0132
end Erdos831.RankedPlane.Replay
