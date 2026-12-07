module

public import SixReplay.C0011021332_3201
public import SixReplay.C0011121332_3201
public import SixReplay.C0011021330_3021
public import SixReplay.C0011221330_3021
public import SixReplay.C0011022330_3012
public import SixReplay.C0012133220_2013
public import SixReplay.C0011022331_3102
public import SixReplay.C0011122330_3012
public import SixReplay.C0011011223_2301
public import SixReplay.C0012333220_2013
public import SixReplay.C0011222330_3012
public import SixReplay.C0011122323_2310
public import SixReplay.C0011022323_2301
public import SixReplay.C0011022323_2310
public import SixReplay.C0011122323_2301
public import SixReplay.C0011021313_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket38 : List Nat := [276218,276474,276981,277237,277925,278053,278106,278181,278266,278309,278437,279215,279290,279471,279546,281359]
theorem sound38 (n : Nat) (h : n ∈ bucket38) : Excluded n := by
  simp only [bucket38,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021332_3201
  · exact excluded_0011121332_3201
  · exact excluded_0011021330_3021
  · exact excluded_0011221330_3021
  · exact excluded_0011022330_3012
  · exact excluded_0012133220_2013
  · exact excluded_0011022331_3102
  · exact excluded_0011122330_3012
  · exact excluded_0011011223_2301
  · exact excluded_0012333220_2013
  · exact excluded_0011222330_3012
  · exact excluded_0011122323_2310
  · exact excluded_0011022323_2301
  · exact excluded_0011022323_2310
  · exact excluded_0011122323_2301
  · exact excluded_0011021313_1320
end Erdos831.RankedPlane.Replay
