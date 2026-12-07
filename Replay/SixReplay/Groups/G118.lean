module

public import SixReplay.C0011012323_2013
public import SixReplay.C0011121323_2103
public import SixReplay.C0011021323_2103
public import SixReplay.C0010120323_2013
public import SixReplay.C0011122313_1203
public import SixReplay.C0011022303_0213
public import SixReplay.C0011022313_1203
public import SixReplay.C0011011232_3102
public import SixReplay.C0011122303_0213
public import SixReplay.C0011123010_1320
public import SixReplay.C0011121232_3102
public import SixReplay.C0011021232_3102
public import SixReplay.C0010120323_2103
public import SixReplay.C0011021323_2013
public import SixReplay.C0011121323_2013
public import SixReplay.C0011123010_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket118 : List Nat := [838053,840026,840282,840293,840714,840864,841226,841306,841376,841743,843098,843354,844186,844197,844453,844815]
theorem sound118 (n : Nat) (h : n ∈ bucket118) : Excluded n := by
  simp only [bucket118,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011012323_2013
  · exact excluded_0011121323_2103
  · exact excluded_0011021323_2103
  · exact excluded_0010120323_2013
  · exact excluded_0011122313_1203
  · exact excluded_0011022303_0213
  · exact excluded_0011022313_1203
  · exact excluded_0011011232_3102
  · exact excluded_0011122303_0213
  · exact excluded_0011123010_1320
  · exact excluded_0011121232_3102
  · exact excluded_0011021232_3102
  · exact excluded_0010120323_2103
  · exact excluded_0011021323_2013
  · exact excluded_0011121323_2013
  · exact excluded_0011123010_1230
end Erdos831.RankedPlane.Replay
