module

public import SixReplay.C0011021330_0123
public import SixReplay.C0011221330_0123
public import SixReplay.C0011121223_3102
public import SixReplay.C0011021223_3102
public import SixReplay.C0010120223_3012
public import SixReplay.C0011221223_3102
public import SixReplay.C0011021332_2013
public import SixReplay.C0011121332_2013
public import SixReplay.C0011021330_0213
public import SixReplay.C0011221330_0213
public import SixReplay.C0011022330_0123
public import SixReplay.C0011022331_1023
public import SixReplay.C0011122330_0123
public import SixReplay.C0011011223_3012
public import SixReplay.C0012133220_0132
public import SixReplay.C0011222330_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket35 : List Nat := [251984,252496,253274,253530,253541,253786,254373,254629,255136,255392,256080,256261,256336,256421,256464,256592]
theorem sound35 (n : Nat) (h : n ∈ bucket35) : Excluded n := by
  simp only [bucket35,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021330_0123
  · exact excluded_0011221330_0123
  · exact excluded_0011121223_3102
  · exact excluded_0011021223_3102
  · exact excluded_0010120223_3012
  · exact excluded_0011221223_3102
  · exact excluded_0011021332_2013
  · exact excluded_0011121332_2013
  · exact excluded_0011021330_0213
  · exact excluded_0011221330_0213
  · exact excluded_0011022330_0123
  · exact excluded_0011022331_1023
  · exact excluded_0011122330_0123
  · exact excluded_0011011223_3012
  · exact excluded_0012133220_0132
  · exact excluded_0011222330_0123
end Erdos831.RankedPlane.Replay
