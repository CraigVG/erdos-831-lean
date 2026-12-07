module

public import SixReplay.C0011123013_1203
public import SixReplay.C0011123203_0123
public import SixReplay.C0011232302_0132
public import SixReplay.C0011022302_0132
public import SixReplay.C0011022312_1032
public import SixReplay.C0011122302_0132
public import SixReplay.C0011122032_3102
public import SixReplay.C0011122323_2103
public import SixReplay.C0011022323_2013
public import SixReplay.C0011022323_2103
public import SixReplay.C0011122323_2013
public import SixReplay.C0011021313_1203
public import SixReplay.C0012032121_2301
public import SixReplay.C0011012323_2103
public import SixReplay.C0011021313_1023
public import SixReplay.C0012032121_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket117 : List Nat := [832522,833872,834384,834640,834821,834896,834906,835930,836005,836186,836261,837130,837178,837210,837893,837941]
theorem sound117 (n : Nat) (h : n ∈ bucket117) : Excluded n := by
  simp only [bucket117,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123013_1203
  · exact excluded_0011123203_0123
  · exact excluded_0011232302_0132
  · exact excluded_0011022302_0132
  · exact excluded_0011022312_1032
  · exact excluded_0011122302_0132
  · exact excluded_0011122032_3102
  · exact excluded_0011122323_2103
  · exact excluded_0011022323_2013
  · exact excluded_0011022323_2103
  · exact excluded_0011122323_2013
  · exact excluded_0011021313_1203
  · exact excluded_0012032121_2301
  · exact excluded_0011012323_2103
  · exact excluded_0011021313_1023
  · exact excluded_0012032121_2031
end Erdos831.RankedPlane.Replay
