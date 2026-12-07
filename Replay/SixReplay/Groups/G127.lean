module

public import SixReplay.C0011232213_0123
public import SixReplay.C0011123013_2103
public import SixReplay.C0011123023_1203
public import SixReplay.C0011223023_1203
public import SixReplay.C0011123203_1023
public import SixReplay.C0011232302_1032
public import SixReplay.C0011122302_1032
public import SixReplay.C0011122032_1302
public import SixReplay.C0011022312_0132
public import SixReplay.C0011022302_1032
public import SixReplay.C0011122313_2103
public import SixReplay.C0011022303_2013
public import SixReplay.C0011011232_1302
public import SixReplay.C0011022313_2103
public import SixReplay.C0011122303_2013
public import SixReplay.C0011121323_1203

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket127 : List Nat := [896592,897370,898058,898314,899077,899845,900101,900106,900176,900357,901466,901541,901642,901722,901797,902154]
theorem sound127 (n : Nat) (h : n ∈ bucket127) : Excluded n := by
  simp only [bucket127,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232213_0123
  · exact excluded_0011123013_2103
  · exact excluded_0011123023_1203
  · exact excluded_0011223023_1203
  · exact excluded_0011123203_1023
  · exact excluded_0011232302_1032
  · exact excluded_0011122302_1032
  · exact excluded_0011122032_1302
  · exact excluded_0011022312_0132
  · exact excluded_0011022302_1032
  · exact excluded_0011122313_2103
  · exact excluded_0011022303_2013
  · exact excluded_0011011232_1302
  · exact excluded_0011022313_2103
  · exact excluded_0011122303_2013
  · exact excluded_0011121323_1203
end Erdos831.RankedPlane.Replay
