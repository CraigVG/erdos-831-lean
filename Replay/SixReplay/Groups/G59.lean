module

public import SixReplay.C0011121332_0231
public import SixReplay.C0010120223_1320
public import SixReplay.C0011021223_0321
public import SixReplay.C0011221223_0321
public import SixReplay.C0011121223_0321
public import SixReplay.C0011122330_1032
public import SixReplay.C0011022331_0132
public import SixReplay.C0012133220_1023
public import SixReplay.C0011011223_0321
public import SixReplay.C0011022330_1032
public import SixReplay.C0011222330_1032
public import SixReplay.C0012333220_1023
public import SixReplay.C0011222130_2031
public import SixReplay.C0011022310_2013
public import SixReplay.C0011011203_1302
public import SixReplay.C0011022301_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket59 : List Nat := [440304,440527,440560,441072,441328,441349,441424,441477,441584,441605,442117,442245,442613,442789,442890,442970]
theorem sound59 (n : Nat) (h : n ∈ bucket59) : Excluded n := by
  simp only [bucket59,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121332_0231
  · exact excluded_0010120223_1320
  · exact excluded_0011021223_0321
  · exact excluded_0011221223_0321
  · exact excluded_0011121223_0321
  · exact excluded_0011122330_1032
  · exact excluded_0011022331_0132
  · exact excluded_0012133220_1023
  · exact excluded_0011011223_0321
  · exact excluded_0011022330_1032
  · exact excluded_0011222330_1032
  · exact excluded_0012333220_1023
  · exact excluded_0011222130_2031
  · exact excluded_0011022310_2013
  · exact excluded_0011011203_1302
  · exact excluded_0011022301_2103
end Erdos831.RankedPlane.Replay
