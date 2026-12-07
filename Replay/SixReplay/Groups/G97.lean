module

public import SixReplay.C0011121233_0231
public import SixReplay.C0011122033_1032
public import SixReplay.C0011022311_0312
public import SixReplay.C0011222033_1032
public import SixReplay.C0011222133_0132
public import SixReplay.C0011222033_2130
public import SixReplay.C0011222133_2031
public import SixReplay.C0011011233_1032
public import SixReplay.C0011122033_2130
public import SixReplay.C0011022311_2013
public import SixReplay.C0010120311_0213
public import SixReplay.C0011121233_1032
public import SixReplay.C0011232300_2103
public import SixReplay.C0011021233_1032
public import SixReplay.C0010120233_0132
public import SixReplay.C0011123200_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket97 : List Nat := [686064,687109,687264,687877,687952,704607,704757,704773,704863,704933,706080,707589,707674,707845,707856,707930]
theorem sound97 (n : Nat) (h : n ∈ bucket97) : Excluded n := by
  simp only [bucket97,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121233_0231
  · exact excluded_0011122033_1032
  · exact excluded_0011022311_0312
  · exact excluded_0011222033_1032
  · exact excluded_0011222133_0132
  · exact excluded_0011222033_2130
  · exact excluded_0011222133_2031
  · exact excluded_0011011233_1032
  · exact excluded_0011122033_2130
  · exact excluded_0011022311_2013
  · exact excluded_0010120311_0213
  · exact excluded_0011121233_1032
  · exact excluded_0011232300_2103
  · exact excluded_0011021233_1032
  · exact excluded_0010120233_0132
  · exact excluded_0011123200_3102
end Erdos831.RankedPlane.Replay
