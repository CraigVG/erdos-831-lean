module

public import SixReplay.C0011231320_2031
public import SixReplay.C0011021230_3021
public import SixReplay.C0011221230_3021
public import SixReplay.C0011232310_1032
public import SixReplay.C0011232301_0132
public import SixReplay.C0011122310_1032
public import SixReplay.C0011122013_1302
public import SixReplay.C0011022301_0132
public import SixReplay.C0011011203_0321
public import SixReplay.C0011022310_1032
public import SixReplay.C0011222130_3012
public import SixReplay.C0011022321_2103
public import SixReplay.C0011122023_2310
public import SixReplay.C0011021312_1203
public import SixReplay.C0011123032_3210
public import SixReplay.C0011232120_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket43 : List Nat := [309493,309749,310005,310021,310096,310277,310282,310352,310512,310533,311205,311898,311983,312842,313007,313589]
theorem sound43 (n : Nat) (h : n ∈ bucket43) : Excluded n := by
  simp only [bucket43,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011231320_2031
  · exact excluded_0011021230_3021
  · exact excluded_0011221230_3021
  · exact excluded_0011232310_1032
  · exact excluded_0011232301_0132
  · exact excluded_0011122310_1032
  · exact excluded_0011122013_1302
  · exact excluded_0011022301_0132
  · exact excluded_0011011203_0321
  · exact excluded_0011022310_1032
  · exact excluded_0011222130_3012
  · exact excluded_0011022321_2103
  · exact excluded_0011122023_2310
  · exact excluded_0011021312_1203
  · exact excluded_0011123032_3210
  · exact excluded_0011232120_2031
end Erdos831.RankedPlane.Replay
