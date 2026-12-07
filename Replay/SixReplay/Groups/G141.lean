module

public import SixReplay.C0011022311_3201
public import SixReplay.C0010120311_3021
public import SixReplay.C0011123200_2130
public import SixReplay.C0010120233_2103
public import SixReplay.C0011232300_3120
public import SixReplay.C0011121233_2013
public import SixReplay.C0010120311_3201
public import SixReplay.C0011122033_0123
public import SixReplay.C0011011233_2013
public import SixReplay.C0011022311_3021
public import SixReplay.C0011222133_1023
public import SixReplay.C0011222033_0123
public import SixReplay.C0011222133_2103
public import SixReplay.C0011222033_2013
public import SixReplay.C0011011233_1203
public import SixReplay.C0011122033_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket141 : List Nat := [988922,990069,991583,991642,991839,991909,993210,993616,993701,993781,993797,993872,999514,999589,999946,1000101]
theorem sound141 (n : Nat) (h : n ∈ bucket141) : Excluded n := by
  simp only [bucket141,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022311_3201
  · exact excluded_0010120311_3021
  · exact excluded_0011123200_2130
  · exact excluded_0010120233_2103
  · exact excluded_0011232300_3120
  · exact excluded_0011121233_2013
  · exact excluded_0010120311_3201
  · exact excluded_0011122033_0123
  · exact excluded_0011011233_2013
  · exact excluded_0011022311_3021
  · exact excluded_0011222133_1023
  · exact excluded_0011222033_0123
  · exact excluded_0011222133_2103
  · exact excluded_0011222033_2013
  · exact excluded_0011011233_1203
  · exact excluded_0011122033_2013
end Erdos831.RankedPlane.Replay
