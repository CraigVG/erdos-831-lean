module

public import SixReplay.C0011122332_3120
public import SixReplay.C0011022332_3021
public import SixReplay.C0011022332_3120
public import SixReplay.C0011122332_3021
public import SixReplay.C0011002332_3120
public import SixReplay.C0011221223_2031
public import SixReplay.C0010120223_2130
public import SixReplay.C0011021223_2031
public import SixReplay.C0011121223_2031
public import SixReplay.C0011221330_3201
public import SixReplay.C0011021330_3201
public import SixReplay.C0011021332_3021
public import SixReplay.C0011121332_3021
public import SixReplay.C0012133220_2103
public import SixReplay.C0011122330_3102
public import SixReplay.C0011022331_3012

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket74 : List Nat := [534879,535029,535391,535541,536415,536821,537055,537077,537589,538106,538362,539125,539637,539930,539994,540069]
theorem sound74 (n : Nat) (h : n ∈ bucket74) : Excluded n := by
  simp only [bucket74,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122332_3120
  · exact excluded_0011022332_3021
  · exact excluded_0011022332_3120
  · exact excluded_0011122332_3021
  · exact excluded_0011002332_3120
  · exact excluded_0011221223_2031
  · exact excluded_0010120223_2130
  · exact excluded_0011021223_2031
  · exact excluded_0011121223_2031
  · exact excluded_0011221330_3201
  · exact excluded_0011021330_3201
  · exact excluded_0011021332_3021
  · exact excluded_0011121332_3021
  · exact excluded_0012133220_2103
  · exact excluded_0011122330_3102
  · exact excluded_0011022331_3012
end Erdos831.RankedPlane.Replay
