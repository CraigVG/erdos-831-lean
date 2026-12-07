module

public import SixReplay.C0011021232_0123
public import SixReplay.C0011121232_0123
public import SixReplay.C0010120323_1032
public import SixReplay.C0011021323_0132
public import SixReplay.C0011121323_0132
public import SixReplay.C0011012323_1032
public import SixReplay.C0012032121_3012
public import SixReplay.C0011021313_2031
public import SixReplay.C0011012323_0132
public import SixReplay.C0012032121_0312
public import SixReplay.C0011021313_0231
public import SixReplay.C0011122323_1032
public import SixReplay.C0011022323_0132
public import SixReplay.C0011022323_1032
public import SixReplay.C0011122323_0132
public import SixReplay.C0011222330_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket106 : List Nat := [759888,760144,760901,760912,761168,766213,766437,766453,767056,767200,767216,769029,769104,769285,769360,770138]
theorem sound106 (n : Nat) (h : n ∈ bucket106) : Excluded n := by
  simp only [bucket106,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021232_0123
  · exact excluded_0011121232_0123
  · exact excluded_0010120323_1032
  · exact excluded_0011021323_0132
  · exact excluded_0011121323_0132
  · exact excluded_0011012323_1032
  · exact excluded_0012032121_3012
  · exact excluded_0011021313_2031
  · exact excluded_0011012323_0132
  · exact excluded_0012032121_0312
  · exact excluded_0011021313_0231
  · exact excluded_0011122323_1032
  · exact excluded_0011022323_0132
  · exact excluded_0011022323_1032
  · exact excluded_0011122323_0132
  · exact excluded_0011222330_2103
end Erdos831.RankedPlane.Replay
