module

public import SixReplay.C0011122310_1023
public import SixReplay.C0011122013_1320
public import SixReplay.C0011022301_0123
public import SixReplay.C0011011203_0312
public import SixReplay.C0011022310_1023
public import SixReplay.C0011222130_3021
public import SixReplay.C0010120213_1302
public import SixReplay.C0012032301_0123
public import SixReplay.C0010230321_2103
public import SixReplay.C0011021203_0312
public import SixReplay.C0011231320_2013
public import SixReplay.C0011021230_3012
public import SixReplay.C0011232310_1023
public import SixReplay.C0011232301_0123
public import SixReplay.C0011221230_3012
public import SixReplay.C0011123320_2013

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket45 : List Nat := [321541,321551,321616,321696,321797,322293,322698,322704,322714,322720,322725,322981,323077,323152,323493,324261]
theorem sound45 (n : Nat) (h : n ∈ bucket45) : Excluded n := by
  simp only [bucket45,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122310_1023
  · exact excluded_0011122013_1320
  · exact excluded_0011022301_0123
  · exact excluded_0011011203_0312
  · exact excluded_0011022310_1023
  · exact excluded_0011222130_3021
  · exact excluded_0010120213_1302
  · exact excluded_0012032301_0123
  · exact excluded_0010230321_2103
  · exact excluded_0011021203_0312
  · exact excluded_0011231320_2013
  · exact excluded_0011021230_3012
  · exact excluded_0011232310_1023
  · exact excluded_0011232301_0123
  · exact excluded_0011221230_3012
  · exact excluded_0011123320_2013
end Erdos831.RankedPlane.Replay
