module

public import SixReplay.C0011122330_1203
public import SixReplay.C0011011223_0132
public import SixReplay.C0011022331_0213
public import SixReplay.C0012133220_1302
public import SixReplay.C0011222330_1203
public import SixReplay.C0012333220_1302
public import SixReplay.C0011022330_1203
public import SixReplay.C0011021332_0123
public import SixReplay.C0011121332_0123
public import SixReplay.C0010120223_1032
public import SixReplay.C0011021223_0132
public import SixReplay.C0011121223_0132
public import SixReplay.C0011221223_0132
public import SixReplay.C0011002332_0123
public import SixReplay.C0011002332_1023
public import SixReplay.C0011122332_1023

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket108 : List Nat := [775178,775248,775328,775370,775434,775626,775690,776272,776528,777285,777296,777552,778064,778320,779525,780293]
theorem sound108 (n : Nat) (h : n ∈ bucket108) : Excluded n := by
  simp only [bucket108,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122330_1203
  · exact excluded_0011011223_0132
  · exact excluded_0011022331_0213
  · exact excluded_0012133220_1302
  · exact excluded_0011222330_1203
  · exact excluded_0012333220_1302
  · exact excluded_0011022330_1203
  · exact excluded_0011021332_0123
  · exact excluded_0011121332_0123
  · exact excluded_0010120223_1032
  · exact excluded_0011021223_0132
  · exact excluded_0011121223_0132
  · exact excluded_0011221223_0132
  · exact excluded_0011002332_0123
  · exact excluded_0011002332_1023
  · exact excluded_0011122332_1023
end Erdos831.RankedPlane.Replay
