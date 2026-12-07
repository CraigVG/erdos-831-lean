module

public import SixReplay.C0011021330_1230
public import SixReplay.C0011121223_1023
public import SixReplay.C0011021223_1023
public import SixReplay.C0010120223_0123
public import SixReplay.C0011221223_1023
public import SixReplay.C0011121332_1032
public import SixReplay.C0011021332_1032
public import SixReplay.C0011221330_2130
public import SixReplay.C0011021330_2130
public import SixReplay.C0011122330_1230
public import SixReplay.C0011011223_0123
public import SixReplay.C0012133220_1320
public import SixReplay.C0011022331_0231
public import SixReplay.C0011222330_1230
public import SixReplay.C0012333220_1320
public import SixReplay.C0011022330_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket136 : List Nat := [952079,952325,952581,952592,952837,953349,953605,954463,955231,955407,955472,955535,955632,955663,955791,956175]
theorem sound136 (n : Nat) (h : n ∈ bucket136) : Excluded n := by
  simp only [bucket136,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021330_1230
  · exact excluded_0011121223_1023
  · exact excluded_0011021223_1023
  · exact excluded_0010120223_0123
  · exact excluded_0011221223_1023
  · exact excluded_0011121332_1032
  · exact excluded_0011021332_1032
  · exact excluded_0011221330_2130
  · exact excluded_0011021330_2130
  · exact excluded_0011122330_1230
  · exact excluded_0011011223_0123
  · exact excluded_0012133220_1320
  · exact excluded_0011022331_0231
  · exact excluded_0011222330_1230
  · exact excluded_0012333220_1320
  · exact excluded_0011022330_1230
end Erdos831.RankedPlane.Replay
