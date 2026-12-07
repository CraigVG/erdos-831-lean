module

public import SixReplay.C0011123010_3102
public import SixReplay.C0011012323_1230
public import SixReplay.C0011021313_2130
public import SixReplay.C0012032121_3210
public import SixReplay.C0011122323_1230
public import SixReplay.C0011022323_0231
public import SixReplay.C0011022323_1230
public import SixReplay.C0011122323_0231
public import SixReplay.C0011021313_0132
public import SixReplay.C0012032121_0213
public import SixReplay.C0011012323_0231
public import SixReplay.C0011123010_2103
public import SixReplay.C0010120323_1230
public import SixReplay.C0011021323_0231
public import SixReplay.C0011121323_0231
public import SixReplay.C0011021232_0321

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket89 : List Nat := [626010,627471,627551,627567,627727,627952,628495,628720,629840,629856,630000,635226,636111,636144,636912,637168]
theorem sound89 (n : Nat) (h : n ∈ bucket89) : Excluded n := by
  simp only [bucket89,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123010_3102
  · exact excluded_0011012323_1230
  · exact excluded_0011021313_2130
  · exact excluded_0012032121_3210
  · exact excluded_0011122323_1230
  · exact excluded_0011022323_0231
  · exact excluded_0011022323_1230
  · exact excluded_0011122323_0231
  · exact excluded_0011021313_0132
  · exact excluded_0012032121_0213
  · exact excluded_0011012323_0231
  · exact excluded_0011123010_2103
  · exact excluded_0010120323_1230
  · exact excluded_0011021323_0231
  · exact excluded_0011121323_0231
  · exact excluded_0011021232_0321
end Erdos831.RankedPlane.Replay
