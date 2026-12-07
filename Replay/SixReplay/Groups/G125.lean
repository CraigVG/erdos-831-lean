module

public import SixReplay.C0011022310_2130
public import SixReplay.C0011021320_1230
public import SixReplay.C0011232310_2130
public import SixReplay.C0011232301_2031
public import SixReplay.C0011021203_1023
public import SixReplay.C0011231320_1230
public import SixReplay.C0010120213_0123
public import SixReplay.C0010230321_0231
public import SixReplay.C0012032301_2031
public import SixReplay.C0011221230_1320
public import SixReplay.C0011021230_1320
public import SixReplay.C0011021302_1032
public import SixReplay.C0011232120_3210
public import SixReplay.C0011021310_2130
public import SixReplay.C0011122023_1203
public import SixReplay.C0011022321_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket125 : List Nat := [885599,886543,886879,887029,887045,887055,887056,887088,887093,887311,887567,888069,889263,889695,889866,890096]
theorem sound125 (n : Nat) (h : n ∈ bucket125) : Excluded n := by
  simp only [bucket125,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022310_2130
  · exact excluded_0011021320_1230
  · exact excluded_0011232310_2130
  · exact excluded_0011232301_2031
  · exact excluded_0011021203_1023
  · exact excluded_0011231320_1230
  · exact excluded_0010120213_0123
  · exact excluded_0010230321_0231
  · exact excluded_0012032301_2031
  · exact excluded_0011221230_1320
  · exact excluded_0011021230_1320
  · exact excluded_0011021302_1032
  · exact excluded_0011232120_3210
  · exact excluded_0011021310_2130
  · exact excluded_0011122023_1203
  · exact excluded_0011022321_0231
end Erdos831.RankedPlane.Replay
