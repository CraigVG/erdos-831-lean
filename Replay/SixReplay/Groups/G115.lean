module

public import SixReplay.C0011232130_3210
public import SixReplay.C0011021320_2130
public import SixReplay.C0011122013_1203
public import SixReplay.C0011122310_1230
public import SixReplay.C0011011203_0123
public import SixReplay.C0011022301_0231
public import SixReplay.C0011222130_3210
public import SixReplay.C0011022310_1230
public import SixReplay.C0010120213_1023
public import SixReplay.C0011021203_0123
public import SixReplay.C0011231320_2130
public import SixReplay.C0012032301_0231
public import SixReplay.C0010230321_2031
public import SixReplay.C0011232310_1230
public import SixReplay.C0011232301_0231
public import SixReplay.C0011221230_3120

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket115 : List Nat := [823727,824159,824330,824335,824400,824560,824751,825103,825413,825424,825439,825456,825461,825615,825840,825951]
theorem sound115 (n : Nat) (h : n ∈ bucket115) : Excluded n := by
  simp only [bucket115,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232130_3210
  · exact excluded_0011021320_2130
  · exact excluded_0011122013_1203
  · exact excluded_0011122310_1230
  · exact excluded_0011011203_0123
  · exact excluded_0011022301_0231
  · exact excluded_0011222130_3210
  · exact excluded_0011022310_1230
  · exact excluded_0010120213_1023
  · exact excluded_0011021203_0123
  · exact excluded_0011231320_2130
  · exact excluded_0012032301_0231
  · exact excluded_0010230321_2031
  · exact excluded_0011232310_1230
  · exact excluded_0011232301_0231
  · exact excluded_0011221230_3120
end Erdos831.RankedPlane.Replay
