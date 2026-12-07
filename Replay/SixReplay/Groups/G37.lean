module

public import SixReplay.C0010120223_2301
public import SixReplay.C0011121332_3210
public import SixReplay.C0011021332_3210
public import SixReplay.C0011022330_3021
public import SixReplay.C0012333220_2031
public import SixReplay.C0011222330_3021
public import SixReplay.C0012133220_2031
public import SixReplay.C0011022331_3120
public import SixReplay.C0011011223_2310
public import SixReplay.C0011122330_3021
public import SixReplay.C0011021330_3012
public import SixReplay.C0011221330_3012
public import SixReplay.C0011221223_2301
public import SixReplay.C0010120223_2310
public import SixReplay.C0011021223_2301
public import SixReplay.C0011121223_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket37 : List Nat := [271290,272047,272303,272885,272949,273141,273205,273247,273327,273397,273829,274341,274682,275183,275194,275450]
theorem sound37 (n : Nat) (h : n ∈ bucket37) : Excluded n := by
  simp only [bucket37,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120223_2301
  · exact excluded_0011121332_3210
  · exact excluded_0011021332_3210
  · exact excluded_0011022330_3021
  · exact excluded_0012333220_2031
  · exact excluded_0011222330_3021
  · exact excluded_0012133220_2031
  · exact excluded_0011022331_3120
  · exact excluded_0011011223_2310
  · exact excluded_0011122330_3021
  · exact excluded_0011021330_3012
  · exact excluded_0011221330_3012
  · exact excluded_0011221223_2301
  · exact excluded_0010120223_2310
  · exact excluded_0011021223_2301
  · exact excluded_0011121223_2301
end Erdos831.RankedPlane.Replay
