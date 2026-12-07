module

public import SixReplay.C0011022323_3210
public import SixReplay.C0011122323_3201
public import SixReplay.C0012032121_1230
public import SixReplay.C0011021313_3120
public import SixReplay.C0011012323_3210
public import SixReplay.C0012032121_1203
public import SixReplay.C0011021313_3102
public import SixReplay.C0011012323_3201
public import SixReplay.C0011121232_2310
public import SixReplay.C0011021232_2310
public import SixReplay.C0011121323_3210
public import SixReplay.C0011021323_3210
public import SixReplay.C0010120323_3201
public import SixReplay.C0011122313_3120
public import SixReplay.C0011022303_3021
public import SixReplay.C0011022313_3120

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket6 : List Nat := [71599,71674,72527,72543,72623,73290,73306,73466,74415,74671,75439,75695,75706,76127,76277,76639]
theorem sound6 (n : Nat) (h : n ∈ bucket6) : Excluded n := by
  simp only [bucket6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022323_3210
  · exact excluded_0011122323_3201
  · exact excluded_0012032121_1230
  · exact excluded_0011021313_3120
  · exact excluded_0011012323_3210
  · exact excluded_0012032121_1203
  · exact excluded_0011021313_3102
  · exact excluded_0011012323_3201
  · exact excluded_0011121232_2310
  · exact excluded_0011021232_2310
  · exact excluded_0011121323_3210
  · exact excluded_0011021323_3210
  · exact excluded_0010120323_3201
  · exact excluded_0011122313_3120
  · exact excluded_0011022303_3021
  · exact excluded_0011022313_3120
end Erdos831.RankedPlane.Replay
