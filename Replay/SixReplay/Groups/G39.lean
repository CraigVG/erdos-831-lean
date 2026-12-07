module

public import SixReplay.C0012032121_2130
public import SixReplay.C0011012323_2310
public import SixReplay.C0011021313_1302
public import SixReplay.C0012032121_2103
public import SixReplay.C0011012323_2301
public import SixReplay.C0011121323_2310
public import SixReplay.C0011021323_2310
public import SixReplay.C0010120323_2301
public import SixReplay.C0011121232_3210
public import SixReplay.C0011021232_3210
public import SixReplay.C0011122313_1320
public import SixReplay.C0011022303_0321
public import SixReplay.C0011022313_1320
public import SixReplay.C0011011232_3210
public import SixReplay.C0011122303_0321
public import SixReplay.C0011123010_1032

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket39 : List Nat := [281375,281519,282122,282138,282362,287407,287663,287674,288431,288687,288783,289008,289551,289711,289776,289797]
theorem sound39 (n : Nat) (h : n ∈ bucket39) : Excluded n := by
  simp only [bucket39,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032121_2130
  · exact excluded_0011012323_2310
  · exact excluded_0011021313_1302
  · exact excluded_0012032121_2103
  · exact excluded_0011012323_2301
  · exact excluded_0011121323_2310
  · exact excluded_0011021323_2310
  · exact excluded_0010120323_2301
  · exact excluded_0011121232_3210
  · exact excluded_0011021232_3210
  · exact excluded_0011122313_1320
  · exact excluded_0011022303_0321
  · exact excluded_0011022313_1320
  · exact excluded_0011011232_3210
  · exact excluded_0011122303_0321
  · exact excluded_0011123010_1032
end Erdos831.RankedPlane.Replay
