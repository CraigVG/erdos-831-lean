module

public import SixReplay.C0011232130_1032
public import SixReplay.C0011022310_3012
public import SixReplay.C0011022301_3102
public import SixReplay.C0011122013_0312
public import SixReplay.C0011122310_3012
public import SixReplay.C0011011203_2301
public import SixReplay.C0011222130_1032
public import SixReplay.C0011122313_2310
public import SixReplay.C0011022303_2301
public import SixReplay.C0011011232_1230
public import SixReplay.C0011022313_2310
public import SixReplay.C0011122303_2301
public import SixReplay.C0011121232_1230
public import SixReplay.C0011021232_1230
public import SixReplay.C0011121323_1320
public import SixReplay.C0011021323_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket55 : List Nat := [408325,408997,409178,409248,409253,409338,409349,410287,410362,410383,410543,410618,410639,411407,411663,412431]
theorem sound55 (n : Nat) (h : n ∈ bucket55) : Excluded n := by
  simp only [bucket55,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232130_1032
  · exact excluded_0011022310_3012
  · exact excluded_0011022301_3102
  · exact excluded_0011122013_0312
  · exact excluded_0011122310_3012
  · exact excluded_0011011203_2301
  · exact excluded_0011222130_1032
  · exact excluded_0011122313_2310
  · exact excluded_0011022303_2301
  · exact excluded_0011011232_1230
  · exact excluded_0011022313_2310
  · exact excluded_0011122303_2301
  · exact excluded_0011121232_1230
  · exact excluded_0011021232_1230
  · exact excluded_0011121323_1320
  · exact excluded_0011021323_1320
end Erdos831.RankedPlane.Replay
