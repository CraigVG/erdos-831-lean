module

public import SixReplay.C0011232213_2103
public import SixReplay.C0011023302_3012
public import SixReplay.C0011023312_3102
public import SixReplay.C0011021213_2103
public import SixReplay.C0012032321_3201
public import SixReplay.C0011123230_2310
public import SixReplay.C0011122023_0213
public import SixReplay.C0011022321_3201
public import SixReplay.C0011232120_1230
public import SixReplay.C0011021310_3120
public import SixReplay.C0011021312_3102
public import SixReplay.C0011123032_0312
public import SixReplay.C0011221230_2310
public import SixReplay.C0010120213_2103
public import SixReplay.C0011021203_2013
public import SixReplay.C0011231320_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket120 : List Nat := [855130,855461,855642,856666,856698,856751,857760,857850,858383,858975,859738,859808,860335,860570,860581,860591]
theorem sound120 (n : Nat) (h : n ∈ bucket120) : Excluded n := by
  simp only [bucket120,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232213_2103
  · exact excluded_0011023302_3012
  · exact excluded_0011023312_3102
  · exact excluded_0011021213_2103
  · exact excluded_0012032321_3201
  · exact excluded_0011123230_2310
  · exact excluded_0011122023_0213
  · exact excluded_0011022321_3201
  · exact excluded_0011232120_1230
  · exact excluded_0011021310_3120
  · exact excluded_0011021312_3102
  · exact excluded_0011123032_0312
  · exact excluded_0011221230_2310
  · exact excluded_0010120213_2103
  · exact excluded_0011021203_2013
  · exact excluded_0011231320_3210
end Erdos831.RankedPlane.Replay
