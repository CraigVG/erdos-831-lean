module

public import SixReplay.C0011021332_1203
public import SixReplay.C0011021330_1023
public import SixReplay.C0011221330_1023
public import SixReplay.C0011121223_1302
public import SixReplay.C0011021223_1302
public import SixReplay.C0010120223_0312
public import SixReplay.C0011221223_1302
public import SixReplay.C0011002332_0213
public import SixReplay.C0011122332_1203
public import SixReplay.C0011022332_0213
public import SixReplay.C0011022332_1203
public import SixReplay.C0011122332_0213
public import SixReplay.C0011002332_1203
public import SixReplay.C0011123223_1302
public import SixReplay.C0011123223_0312
public import SixReplay.C0011221330_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket71 : List Nat := [509450,510213,510469,510986,511498,511520,511754,512160,513034,513184,513546,513696,514570,515082,515744,516261]
theorem sound71 (n : Nat) (h : n ∈ bucket71) : Excluded n := by
  simp only [bucket71,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021332_1203
  · exact excluded_0011021330_1023
  · exact excluded_0011221330_1023
  · exact excluded_0011121223_1302
  · exact excluded_0011021223_1302
  · exact excluded_0010120223_0312
  · exact excluded_0011221223_1302
  · exact excluded_0011002332_0213
  · exact excluded_0011122332_1203
  · exact excluded_0011022332_0213
  · exact excluded_0011022332_1203
  · exact excluded_0011122332_0213
  · exact excluded_0011002332_1203
  · exact excluded_0011123223_1302
  · exact excluded_0011123223_0312
  · exact excluded_0011221330_2013
end Erdos831.RankedPlane.Replay
