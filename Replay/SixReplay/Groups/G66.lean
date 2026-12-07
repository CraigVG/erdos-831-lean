module

public import SixReplay.C0011121232_1203
public import SixReplay.C0011021232_1203
public import SixReplay.C0011123010_3021
public import SixReplay.C0011121323_1302
public import SixReplay.C0011021323_1302
public import SixReplay.C0010120323_0312
public import SixReplay.C0011123010_2031
public import SixReplay.C0011021232_0213
public import SixReplay.C0011121232_0213
public import SixReplay.C0011122303_1320
public import SixReplay.C0011011232_0213
public import SixReplay.C0011022313_0321
public import SixReplay.C0011122313_0321
public import SixReplay.C0010120323_1302
public import SixReplay.C0011021323_0312
public import SixReplay.C0011121323_0312

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket66 : List Nat := [476170,476682,478197,478218,478730,478752,484341,484512,485024,485391,485536,485616,486384,486538,486560,487072]
theorem sound66 (n : Nat) (h : n ∈ bucket66) : Excluded n := by
  simp only [bucket66,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121232_1203
  · exact excluded_0011021232_1203
  · exact excluded_0011123010_3021
  · exact excluded_0011121323_1302
  · exact excluded_0011021323_1302
  · exact excluded_0010120323_0312
  · exact excluded_0011123010_2031
  · exact excluded_0011021232_0213
  · exact excluded_0011121232_0213
  · exact excluded_0011122303_1320
  · exact excluded_0011011232_0213
  · exact excluded_0011022313_0321
  · exact excluded_0011122313_0321
  · exact excluded_0010120323_1302
  · exact excluded_0011021323_0312
  · exact excluded_0011121323_0312
end Erdos831.RankedPlane.Replay
