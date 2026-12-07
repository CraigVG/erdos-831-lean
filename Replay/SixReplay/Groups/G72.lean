module

public import SixReplay.C0011021330_2013
public import SixReplay.C0011021332_0213
public import SixReplay.C0011121332_0213
public import SixReplay.C0011122330_1023
public import SixReplay.C0011022331_0123
public import SixReplay.C0011011223_0312
public import SixReplay.C0012133220_1032
public import SixReplay.C0011022330_1023
public import SixReplay.C0011222330_1023
public import SixReplay.C0012333220_1032
public import SixReplay.C0010120223_1302
public import SixReplay.C0011021223_0312
public import SixReplay.C0011121223_0312
public import SixReplay.C0011221223_0312
public import SixReplay.C0011221223_2130
public import SixReplay.C0011121223_2130

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket72 : List Nat := [516517,517280,517792,518149,518224,518304,518341,518405,518661,518853,519306,519328,519840,520096,528479,528735]
theorem sound72 (n : Nat) (h : n ∈ bucket72) : Excluded n := by
  simp only [bucket72,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021330_2013
  · exact excluded_0011021332_0213
  · exact excluded_0011121332_0213
  · exact excluded_0011122330_1023
  · exact excluded_0011022331_0123
  · exact excluded_0011011223_0312
  · exact excluded_0012133220_1032
  · exact excluded_0011022330_1023
  · exact excluded_0011222330_1023
  · exact excluded_0012333220_1032
  · exact excluded_0010120223_1302
  · exact excluded_0011021223_0312
  · exact excluded_0011121223_0312
  · exact excluded_0011221223_0312
  · exact excluded_0011221223_2130
  · exact excluded_0011121223_2130
end Erdos831.RankedPlane.Replay
