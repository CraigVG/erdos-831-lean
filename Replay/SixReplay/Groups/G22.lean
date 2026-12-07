module

public import SixReplay.C0011121223_3120
public import SixReplay.C0011221223_3120
public import SixReplay.C0011021223_3120
public import SixReplay.C0010120223_3021
public import SixReplay.C0011021330_0132
public import SixReplay.C0011221330_0132
public import SixReplay.C0011021332_2031
public import SixReplay.C0011121332_2031
public import SixReplay.C0011021330_0231
public import SixReplay.C0011221330_0231
public import SixReplay.C0010120223_3120
public import SixReplay.C0011021223_3021
public import SixReplay.C0011221223_3021
public import SixReplay.C0011121223_3021
public import SixReplay.C0011022330_0132
public import SixReplay.C0011022331_1032

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket22 : List Nat := [170335,170591,170847,170869,171088,171856,176629,177141,177392,177648,178655,178677,178933,179189,179280,179461]
theorem sound22 (n : Nat) (h : n ∈ bucket22) : Excluded n := by
  simp only [bucket22,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121223_3120
  · exact excluded_0011221223_3120
  · exact excluded_0011021223_3120
  · exact excluded_0010120223_3021
  · exact excluded_0011021330_0132
  · exact excluded_0011221330_0132
  · exact excluded_0011021332_2031
  · exact excluded_0011121332_2031
  · exact excluded_0011021330_0231
  · exact excluded_0011221330_0231
  · exact excluded_0010120223_3120
  · exact excluded_0011021223_3021
  · exact excluded_0011221223_3021
  · exact excluded_0011121223_3021
  · exact excluded_0011022330_0132
  · exact excluded_0011022331_1032
end Erdos831.RankedPlane.Replay
