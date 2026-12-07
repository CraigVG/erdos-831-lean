module

public import SixReplay.C0011021123_3120
public import SixReplay.C0011123320_0321
public import SixReplay.C0011023301_1302
public import SixReplay.C0011123310_0312
public import SixReplay.C0011021312_2310
public import SixReplay.C0011123032_2031
public import SixReplay.C0012032321_1320
public import SixReplay.C0011021213_3210
public import SixReplay.C0011123230_0231
public import SixReplay.C0011022321_1320
public import SixReplay.C0011122023_3021
public import SixReplay.C0011021310_0312
public import SixReplay.C0011232120_0123
public import SixReplay.C0011021302_2301
public import SixReplay.C0011021230_0231
public import SixReplay.C0011221230_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket19 : List Nat := [154463,154608,155146,155296,156591,156661,157583,157615,157680,158479,158709,158880,159312,160506,161008,161264]
theorem sound19 (n : Nat) (h : n ∈ bucket19) : Excluded n := by
  simp only [bucket19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021123_3120
  · exact excluded_0011123320_0321
  · exact excluded_0011023301_1302
  · exact excluded_0011123310_0312
  · exact excluded_0011021312_2310
  · exact excluded_0011123032_2031
  · exact excluded_0012032321_1320
  · exact excluded_0011021213_3210
  · exact excluded_0011123230_0231
  · exact excluded_0011022321_1320
  · exact excluded_0011122023_3021
  · exact excluded_0011021310_0312
  · exact excluded_0011232120_0123
  · exact excluded_0011021302_2301
  · exact excluded_0011021230_0231
  · exact excluded_0011221230_0231
end Erdos831.RankedPlane.Replay
