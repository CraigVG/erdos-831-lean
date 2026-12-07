module

public import SixReplay.C0011121323_0123
public import SixReplay.C0011021232_0132
public import SixReplay.C0011121232_0132
public import SixReplay.C0011012323_1023
public import SixReplay.C0011021313_2013
public import SixReplay.C0012032121_3021
public import SixReplay.C0011012323_0123
public import SixReplay.C0011021313_0213
public import SixReplay.C0012032121_0321
public import SixReplay.C0011122323_1023
public import SixReplay.C0011022323_0123
public import SixReplay.C0011022323_1023
public import SixReplay.C0011122323_0123
public import SixReplay.C0011122233_2103
public import SixReplay.C0011022233_2013
public import SixReplay.C0011022233_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket139 : List Nat := [973136,973904,974160,975109,975269,975285,975952,976032,976048,976901,976976,977157,977232,983386,983461,983642]
theorem sound139 (n : Nat) (h : n ∈ bucket139) : Excluded n := by
  simp only [bucket139,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121323_0123
  · exact excluded_0011021232_0132
  · exact excluded_0011121232_0132
  · exact excluded_0011012323_1023
  · exact excluded_0011021313_2013
  · exact excluded_0012032121_3021
  · exact excluded_0011012323_0123
  · exact excluded_0011021313_0213
  · exact excluded_0012032121_0321
  · exact excluded_0011122323_1023
  · exact excluded_0011022323_0123
  · exact excluded_0011022323_1023
  · exact excluded_0011122323_0123
  · exact excluded_0011122233_2103
  · exact excluded_0011022233_2013
  · exact excluded_0011022233_2103
end Erdos831.RankedPlane.Replay
