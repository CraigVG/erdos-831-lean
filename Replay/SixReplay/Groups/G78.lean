module

public import SixReplay.C0011011203_0231
public import SixReplay.C0011022310_1302
public import SixReplay.C0011222130_3102
public import SixReplay.C0011122323_2130
public import SixReplay.C0011022323_2031
public import SixReplay.C0011022323_2130
public import SixReplay.C0011122323_2031
public import SixReplay.C0011021313_1230
public import SixReplay.C0012032121_2310
public import SixReplay.C0011012323_2130
public import SixReplay.C0011021313_1032
public import SixReplay.C0012032121_2013
public import SixReplay.C0011012323_2031
public import SixReplay.C0011121323_2130
public import SixReplay.C0011021323_2130
public import SixReplay.C0010120323_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket78 : List Nat := [556272,556554,556890,557407,557557,557919,558069,558863,558895,558943,560389,560421,560629,561503,562015,562037]
theorem sound78 (n : Nat) (h : n ∈ bucket78) : Excluded n := by
  simp only [bucket78,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011203_0231
  · exact excluded_0011022310_1302
  · exact excluded_0011222130_3102
  · exact excluded_0011122323_2130
  · exact excluded_0011022323_2031
  · exact excluded_0011022323_2130
  · exact excluded_0011122323_2031
  · exact excluded_0011021313_1230
  · exact excluded_0012032121_2310
  · exact excluded_0011012323_2130
  · exact excluded_0011021313_1032
  · exact excluded_0012032121_2013
  · exact excluded_0011012323_2031
  · exact excluded_0011121323_2130
  · exact excluded_0011021323_2130
  · exact excluded_0010120323_2031
end Erdos831.RankedPlane.Replay
