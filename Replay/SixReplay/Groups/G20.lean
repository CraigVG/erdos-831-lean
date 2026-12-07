module

public import SixReplay.C0012032301_1302
public import SixReplay.C0010230321_1320
public import SixReplay.C0010120213_3210
public import SixReplay.C0011231320_0321
public import SixReplay.C0011021203_3201
public import SixReplay.C0011232301_1302
public import SixReplay.C0011232310_0312
public import SixReplay.C0011021320_0321
public import SixReplay.C0011232130_0132
public import SixReplay.C0011022310_0312
public import SixReplay.C0011022301_1302
public import SixReplay.C0011122310_0312
public import SixReplay.C0011122013_3012
public import SixReplay.C0011011203_3201
public import SixReplay.C0011222130_0132
public import SixReplay.C0011122332_2130

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket20 : List Nat := [161482,161487,161519,161520,161530,161546,161696,162032,162640,162976,163338,163488,163493,163578,163664,164191]
theorem sound20 (n : Nat) (h : n ∈ bucket20) : Excluded n := by
  simp only [bucket20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032301_1302
  · exact excluded_0010230321_1320
  · exact excluded_0010120213_3210
  · exact excluded_0011231320_0321
  · exact excluded_0011021203_3201
  · exact excluded_0011232301_1302
  · exact excluded_0011232310_0312
  · exact excluded_0011021320_0321
  · exact excluded_0011232130_0132
  · exact excluded_0011022310_0312
  · exact excluded_0011022301_1302
  · exact excluded_0011122310_0312
  · exact excluded_0011122013_3012
  · exact excluded_0011011203_3201
  · exact excluded_0011222130_0132
  · exact excluded_0011122332_2130
end Erdos831.RankedPlane.Replay
