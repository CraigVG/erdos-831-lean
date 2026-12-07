module

public import SixReplay.C0011122332_2103
public import SixReplay.C0011022332_2013
public import SixReplay.C0011022332_2103
public import SixReplay.C0011122332_2013
public import SixReplay.C0011002332_2103
public import SixReplay.C0011123223_3102
public import SixReplay.C0011123223_3012
public import SixReplay.C0011121332_2103
public import SixReplay.C0011021332_2103
public import SixReplay.C0011022330_0213
public import SixReplay.C0011222330_0213
public import SixReplay.C0012333220_0312
public import SixReplay.C0011022331_1203
public import SixReplay.C0011011223_3102
public import SixReplay.C0011122330_0213
public import SixReplay.C0012133220_0312

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket34 : List Nat := [246106,246181,246362,246437,248410,249178,249509,250202,250458,251040,251296,251360,251402,251482,251552,251616]
theorem sound34 (n : Nat) (h : n ∈ bucket34) : Excluded n := by
  simp only [bucket34,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122332_2103
  · exact excluded_0011022332_2013
  · exact excluded_0011022332_2103
  · exact excluded_0011122332_2013
  · exact excluded_0011002332_2103
  · exact excluded_0011123223_3102
  · exact excluded_0011123223_3012
  · exact excluded_0011121332_2103
  · exact excluded_0011021332_2103
  · exact excluded_0011022330_0213
  · exact excluded_0011222330_0213
  · exact excluded_0012333220_0312
  · exact excluded_0011022331_1203
  · exact excluded_0011011223_3102
  · exact excluded_0011122330_0213
  · exact excluded_0012133220_0312
end Erdos831.RankedPlane.Replay
