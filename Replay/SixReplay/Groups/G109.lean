module

public import SixReplay.C0011022332_0123
public import SixReplay.C0011022332_1023
public import SixReplay.C0011122332_0123
public import SixReplay.C0011123223_1032
public import SixReplay.C0011123223_0132
public import SixReplay.C0011221223_2103
public import SixReplay.C0011121223_2103
public import SixReplay.C0011021223_2103
public import SixReplay.C0010120223_2013
public import SixReplay.C0012333220_2310
public import SixReplay.C0011222330_3210
public import SixReplay.C0012133220_2310
public import SixReplay.C0011011223_2103
public import SixReplay.C0011122330_3210
public import SixReplay.C0011022331_3201
public import SixReplay.C0011022330_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket109 : List Nat := [780368,780549,780624,781317,781648,790618,790874,791130,791141,791855,791983,792111,792154,792239,792314,792495]
theorem sound109 (n : Nat) (h : n ∈ bucket109) : Excluded n := by
  simp only [bucket109,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022332_0123
  · exact excluded_0011022332_1023
  · exact excluded_0011122332_0123
  · exact excluded_0011123223_1032
  · exact excluded_0011123223_0132
  · exact excluded_0011221223_2103
  · exact excluded_0011121223_2103
  · exact excluded_0011021223_2103
  · exact excluded_0010120223_2013
  · exact excluded_0012333220_2310
  · exact excluded_0011222330_3210
  · exact excluded_0012133220_2310
  · exact excluded_0011011223_2103
  · exact excluded_0011122330_3210
  · exact excluded_0011022331_3201
  · exact excluded_0011022330_3210
end Erdos831.RankedPlane.Replay
