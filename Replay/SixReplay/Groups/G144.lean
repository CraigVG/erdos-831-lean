module

public import SixReplay.C0010120311_0231
public import SixReplay.C0011121233_1023
public import SixReplay.C0011232300_2130
public import SixReplay.C0011021233_1023
public import SixReplay.C0011123200_3120
public import SixReplay.C0010120311_2031
public import SixReplay.C0011122033_1203
public import SixReplay.C0011011233_0123
public import SixReplay.C0011022311_0231
public import SixReplay.C0011222033_1203
public import SixReplay.C0011222133_0213
public import SixReplay.C0011123200_1320
public import SixReplay.C0010120233_1023
public import SixReplay.C0011021233_0123
public import SixReplay.C0011232300_1230
public import SixReplay.C0011121233_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket144 : List Nat := [1017648,1017861,1017951,1018117,1018207,1020789,1020938,1021008,1021168,1021194,1021344,1021967,1022021,1022032,1022223,1022288]
theorem sound144 (n : Nat) (h : n ∈ bucket144) : Excluded n := by
  simp only [bucket144,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120311_0231
  · exact excluded_0011121233_1023
  · exact excluded_0011232300_2130
  · exact excluded_0011021233_1023
  · exact excluded_0011123200_3120
  · exact excluded_0010120311_2031
  · exact excluded_0011122033_1203
  · exact excluded_0011011233_0123
  · exact excluded_0011022311_0231
  · exact excluded_0011222033_1203
  · exact excluded_0011222133_0213
  · exact excluded_0011123200_1320
  · exact excluded_0010120233_1023
  · exact excluded_0011021233_0123
  · exact excluded_0011232300_1230
  · exact excluded_0011121233_0123
end Erdos831.RankedPlane.Replay
