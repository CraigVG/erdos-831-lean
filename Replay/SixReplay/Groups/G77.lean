module

public import SixReplay.C0011123013_1032
public import SixReplay.C0011021320_2301
public import SixReplay.C0011232130_3102
public import SixReplay.C0010120213_1230
public import SixReplay.C0012032301_0312
public import SixReplay.C0010230321_2310
public import SixReplay.C0011021203_0231
public import SixReplay.C0011231320_2301
public import SixReplay.C0011221230_3201
public import SixReplay.C0011021230_3201
public import SixReplay.C0011232310_1302
public import SixReplay.C0011232301_0312
public import SixReplay.C0011021302_0321
public import SixReplay.C0011122013_1032
public import SixReplay.C0011122310_1302
public import SixReplay.C0011022301_0312

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket77 : List Nat := [551941,553722,553818,554191,554208,554223,554224,554234,554490,554746,554762,554912,555248,556037,556042,556192]
theorem sound77 (n : Nat) (h : n ∈ bucket77) : Excluded n := by
  simp only [bucket77,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123013_1032
  · exact excluded_0011021320_2301
  · exact excluded_0011232130_3102
  · exact excluded_0010120213_1230
  · exact excluded_0012032301_0312
  · exact excluded_0010230321_2310
  · exact excluded_0011021203_0231
  · exact excluded_0011231320_2301
  · exact excluded_0011221230_3201
  · exact excluded_0011021230_3201
  · exact excluded_0011232310_1302
  · exact excluded_0011232301_0312
  · exact excluded_0011021302_0321
  · exact excluded_0011122013_1032
  · exact excluded_0011122310_1302
  · exact excluded_0011022301_0312
end Erdos831.RankedPlane.Replay
