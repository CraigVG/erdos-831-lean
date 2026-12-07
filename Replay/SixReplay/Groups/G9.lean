module

public import SixReplay.C0011011223_3210
public import SixReplay.C0011122330_0321
public import SixReplay.C0011021330_0312
public import SixReplay.C0011221330_0312
public import SixReplay.C0011021332_2301
public import SixReplay.C0011121332_2301
public import SixReplay.C0011221223_3201
public import SixReplay.C0010120223_3210
public import SixReplay.C0011021223_3201
public import SixReplay.C0011121223_3201
public import SixReplay.C0011021330_0321
public import SixReplay.C0011221330_0321
public import SixReplay.C0011022330_0312
public import SixReplay.C0011022331_1302
public import SixReplay.C0012133220_0213
public import SixReplay.C0011122330_0312

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket9 : List Nat := [93103,93168,93344,94112,94970,95226,95738,95983,95994,96250,96496,97008,97440,97802,97888,97952]
theorem sound9 (n : Nat) (h : n ∈ bucket9) : Excluded n := by
  simp only [bucket9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011223_3210
  · exact excluded_0011122330_0321
  · exact excluded_0011021330_0312
  · exact excluded_0011221330_0312
  · exact excluded_0011021332_2301
  · exact excluded_0011121332_2301
  · exact excluded_0011221223_3201
  · exact excluded_0010120223_3210
  · exact excluded_0011021223_3201
  · exact excluded_0011121223_3201
  · exact excluded_0011021330_0321
  · exact excluded_0011221330_0321
  · exact excluded_0011022330_0312
  · exact excluded_0011022331_1302
  · exact excluded_0012133220_0213
  · exact excluded_0011122330_0312
end Erdos831.RankedPlane.Replay
