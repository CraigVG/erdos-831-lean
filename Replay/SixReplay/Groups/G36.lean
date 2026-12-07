module

public import SixReplay.C0012333220_0132
public import SixReplay.C0010120223_3102
public import SixReplay.C0011021223_3012
public import SixReplay.C0011121223_3012
public import SixReplay.C0011221223_3012
public import SixReplay.C0011123223_2310
public import SixReplay.C0011123223_2301
public import SixReplay.C0011122332_3210
public import SixReplay.C0011022332_3201
public import SixReplay.C0011022332_3210
public import SixReplay.C0011122332_3201
public import SixReplay.C0011002332_3201
public import SixReplay.C0011002332_3210
public import SixReplay.C0011221223_2310
public import SixReplay.C0011121223_2310
public import SixReplay.C0011021223_2310

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket36 : List Nat := [256720,257434,257445,257701,257957,266927,267258,267951,268026,268207,268282,269050,270255,270511,271023,271279]
theorem sound36 (n : Nat) (h : n ∈ bucket36) : Excluded n := by
  simp only [bucket36,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012333220_0132
  · exact excluded_0010120223_3102
  · exact excluded_0011021223_3012
  · exact excluded_0011121223_3012
  · exact excluded_0011221223_3012
  · exact excluded_0011123223_2310
  · exact excluded_0011123223_2301
  · exact excluded_0011122332_3210
  · exact excluded_0011022332_3201
  · exact excluded_0011022332_3210
  · exact excluded_0011122332_3201
  · exact excluded_0011002332_3201
  · exact excluded_0011002332_3210
  · exact excluded_0011221223_2310
  · exact excluded_0011121223_2310
  · exact excluded_0011021223_2310
end Erdos831.RankedPlane.Replay
