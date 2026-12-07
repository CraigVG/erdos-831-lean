module

public import SixReplay.C0011123310_2013
public import SixReplay.C0011023312_0213
public import SixReplay.C0011023302_1203
public import SixReplay.C0011232213_0312
public import SixReplay.C0011123320_1023
public import SixReplay.C0011021123_0321
public import SixReplay.C0011122230_1032
public import SixReplay.C0011122203_1302
public import SixReplay.C0012033321_0123
public import SixReplay.C0011022213_0312
public import SixReplay.C0011022203_1302
public import SixReplay.C0011122230_2013
public import SixReplay.C0011122203_2310
public import SixReplay.C0012033321_3102
public import SixReplay.C0011022213_2301
public import SixReplay.C0011022203_2310

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket62 : List Nat := [455333,455840,456202,456608,456709,456944,457733,457738,457872,457888,458250,459429,459439,459482,459514,459695]
theorem sound62 (n : Nat) (h : n ∈ bucket62) : Excluded n := by
  simp only [bucket62,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123310_2013
  · exact excluded_0011023312_0213
  · exact excluded_0011023302_1203
  · exact excluded_0011232213_0312
  · exact excluded_0011123320_1023
  · exact excluded_0011021123_0321
  · exact excluded_0011122230_1032
  · exact excluded_0011122203_1302
  · exact excluded_0012033321_0123
  · exact excluded_0011022213_0312
  · exact excluded_0011022203_1302
  · exact excluded_0011122230_2013
  · exact excluded_0011122203_2310
  · exact excluded_0012033321_3102
  · exact excluded_0011022213_2301
  · exact excluded_0011022203_2310
end Erdos831.RankedPlane.Replay
