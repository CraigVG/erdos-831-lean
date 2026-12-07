module

public import SixReplay.C0011221230_1230
public import SixReplay.C0011021203_1203
public import SixReplay.C0011231320_1320
public import SixReplay.C0010120213_0213
public import SixReplay.C0010230321_0321
public import SixReplay.C0012032301_2301
public import SixReplay.C0011021230_1230
public import SixReplay.C0011232130_2130
public import SixReplay.C0011021320_1320
public import SixReplay.C0011021302_1302
public import SixReplay.C0011123310_2310
public import SixReplay.C0011023301_2301
public import SixReplay.C0011122203_1203
public import SixReplay.C0011122230_1230
public import SixReplay.C0011022213_0213
public import SixReplay.C0012033321_0321

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket133 : List Nat := [935183,935434,935439,935456,935472,935482,935695,936031,936719,937482,938671,938746,939018,939023,939168,939184]
theorem sound133 (n : Nat) (h : n ∈ bucket133) : Excluded n := by
  simp only [bucket133,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011221230_1230
  · exact excluded_0011021203_1203
  · exact excluded_0011231320_1320
  · exact excluded_0010120213_0213
  · exact excluded_0010230321_0321
  · exact excluded_0012032301_2301
  · exact excluded_0011021230_1230
  · exact excluded_0011232130_2130
  · exact excluded_0011021320_1320
  · exact excluded_0011021302_1302
  · exact excluded_0011123310_2310
  · exact excluded_0011023301_2301
  · exact excluded_0011122203_1203
  · exact excluded_0011122230_1230
  · exact excluded_0011022213_0213
  · exact excluded_0012033321_0321
end Erdos831.RankedPlane.Replay
