module

public import SixReplay.C0011022303_2103
public import SixReplay.C0011122313_2013
public import SixReplay.C0011123010_3210
public import SixReplay.C0011121323_1023
public import SixReplay.C0011021323_1023
public import SixReplay.C0010120323_0123
public import SixReplay.C0011121232_1032
public import SixReplay.C0011021232_1032
public import SixReplay.C0011123010_2310
public import SixReplay.C0011122303_1203
public import SixReplay.C0011011232_0132
public import SixReplay.C0011022313_0213
public import SixReplay.C0011022303_1203
public import SixReplay.C0011122313_0213
public import SixReplay.C0010120323_1023
public import SixReplay.C0011021323_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket138 : List Nat := [967258,967333,968367,968709,968965,968976,969733,969989,971439,971786,971856,971936,972298,972448,972869,972880]
theorem sound138 (n : Nat) (h : n ∈ bucket138) : Excluded n := by
  simp only [bucket138,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022303_2103
  · exact excluded_0011122313_2013
  · exact excluded_0011123010_3210
  · exact excluded_0011121323_1023
  · exact excluded_0011021323_1023
  · exact excluded_0010120323_0123
  · exact excluded_0011121232_1032
  · exact excluded_0011021232_1032
  · exact excluded_0011123010_2310
  · exact excluded_0011122303_1203
  · exact excluded_0011011232_0132
  · exact excluded_0011022313_0213
  · exact excluded_0011022303_1203
  · exact excluded_0011122313_0213
  · exact excluded_0010120323_1023
  · exact excluded_0011021323_0123
end Erdos831.RankedPlane.Replay
