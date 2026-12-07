module

public import SixReplay.C0011221330_3120
public import SixReplay.C0011021330_3120
public import SixReplay.C0011121332_3102
public import SixReplay.C0011021332_3102
public import SixReplay.C0010120223_2103
public import SixReplay.C0011021223_2013
public import SixReplay.C0011121223_2013
public import SixReplay.C0011221330_3210
public import SixReplay.C0011021330_3210
public import SixReplay.C0012133220_2130
public import SixReplay.C0011122330_3120
public import SixReplay.C0011011223_2013
public import SixReplay.C0011022331_3021
public import SixReplay.C0012333220_2130
public import SixReplay.C0011222330_3120
public import SixReplay.C0011022330_3120

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket110 : List Nat := [793183,793439,793946,794202,795034,795045,795301,796079,796591,796959,797023,797093,797173,797215,797279,797535]
theorem sound110 (n : Nat) (h : n ∈ bucket110) : Excluded n := by
  simp only [bucket110,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221330_3120
  · exact excluded_0011021330_3120
  · exact excluded_0011121332_3102
  · exact excluded_0011021332_3102
  · exact excluded_0010120223_2103
  · exact excluded_0011021223_2013
  · exact excluded_0011121223_2013
  · exact excluded_0011221330_3210
  · exact excluded_0011021330_3210
  · exact excluded_0012133220_2130
  · exact excluded_0011122330_3120
  · exact excluded_0011011223_2013
  · exact excluded_0011022331_3021
  · exact excluded_0012333220_2130
  · exact excluded_0011222330_3120
  · exact excluded_0011022330_3120
end Erdos831.RankedPlane.Replay
