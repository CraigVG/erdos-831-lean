module

public import SixReplay.C0011123032_0231
public import SixReplay.C0011022321_3120
public import SixReplay.C0011122023_0321
public import SixReplay.C0011021310_3012
public import SixReplay.C0011232120_1023
public import SixReplay.C0011221230_2031
public import SixReplay.C0011021230_2031
public import SixReplay.C0012032301_3102
public import SixReplay.C0010230321_3120
public import SixReplay.C0010120213_2310
public import SixReplay.C0011231320_3021
public import SixReplay.C0011021203_2301
public import SixReplay.C0011232301_3102
public import SixReplay.C0011232310_3012
public import SixReplay.C0011021302_3201
public import SixReplay.C0011021320_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket54 : List Nat := [403440,404319,404464,404901,404997,405749,406005,406234,406239,406255,406261,406266,406362,406437,407290,408053]
theorem sound54 (n : Nat) (h : n ∈ bucket54) : Excluded n := by
  simp only [bucket54,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123032_0231
  · exact excluded_0011022321_3120
  · exact excluded_0011122023_0321
  · exact excluded_0011021310_3012
  · exact excluded_0011232120_1023
  · exact excluded_0011221230_2031
  · exact excluded_0011021230_2031
  · exact excluded_0012032301_3102
  · exact excluded_0010230321_3120
  · exact excluded_0010120213_2310
  · exact excluded_0011231320_3021
  · exact excluded_0011021203_2301
  · exact excluded_0011232301_3102
  · exact excluded_0011232310_3012
  · exact excluded_0011021302_3201
  · exact excluded_0011021320_3021
end Erdos831.RankedPlane.Replay
