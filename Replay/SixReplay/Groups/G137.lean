module

public import SixReplay.C0010120223_1023
public import SixReplay.C0011021223_0123
public import SixReplay.C0011121223_0123
public import SixReplay.C0011021332_0132
public import SixReplay.C0011121332_0132
public import SixReplay.C0011002332_0132
public import SixReplay.C0011002332_1032
public import SixReplay.C0011123223_1023
public import SixReplay.C0011123223_0123
public import SixReplay.C0011122332_1032
public import SixReplay.C0011022332_0132
public import SixReplay.C0011022332_1032
public import SixReplay.C0011122332_0132
public import SixReplay.C0011011232_1032
public import SixReplay.C0011122303_2103
public import SixReplay.C0011022313_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket137 : List Nat := [956485,956496,956752,957520,957776,962640,963845,964613,964944,965637,965712,965893,965968,966917,967002,967077]
theorem sound137 (n : Nat) (h : n ∈ bucket137) : Excluded n := by
  simp only [bucket137,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120223_1023
  · exact excluded_0011021223_0123
  · exact excluded_0011121223_0123
  · exact excluded_0011021332_0132
  · exact excluded_0011121332_0132
  · exact excluded_0011002332_0132
  · exact excluded_0011002332_1032
  · exact excluded_0011123223_1023
  · exact excluded_0011123223_0123
  · exact excluded_0011122332_1032
  · exact excluded_0011022332_0132
  · exact excluded_0011022332_1032
  · exact excluded_0011122332_0132
  · exact excluded_0011011232_1032
  · exact excluded_0011122303_2103
  · exact excluded_0011022313_2013
end Erdos831.RankedPlane.Replay
