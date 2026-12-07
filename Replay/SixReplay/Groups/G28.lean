module

public import SixReplay.C0011022323_3012
public import SixReplay.C0011022323_3102
public import SixReplay.C0011122323_3012
public import SixReplay.C0011122032_2013
public import SixReplay.C0011122302_2310
public import SixReplay.C0011022312_2301
public import SixReplay.C0011022302_2310
public import SixReplay.C0011123203_3210
public import SixReplay.C0011123013_3021
public import SixReplay.C0011123023_3012
public import SixReplay.C0011223023_3012
public import SixReplay.C0011232213_3201
public import SixReplay.C0011023302_2310
public import SixReplay.C0011122230_0213
public import SixReplay.C0011122203_3210
public import SixReplay.C0012033321_1302

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket28 : List Nat := [212389,212570,212645,213669,213679,213754,213935,214703,216053,216741,216997,217594,218031,218784,218799,218826]
theorem sound28 (n : Nat) (h : n ∈ bucket28) : Excluded n := by
  simp only [bucket28,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022323_3012
  · exact excluded_0011022323_3102
  · exact excluded_0011122323_3012
  · exact excluded_0011122032_2013
  · exact excluded_0011122302_2310
  · exact excluded_0011022312_2301
  · exact excluded_0011022302_2310
  · exact excluded_0011123203_3210
  · exact excluded_0011123013_3021
  · exact excluded_0011123023_3012
  · exact excluded_0011223023_3012
  · exact excluded_0011232213_3201
  · exact excluded_0011023302_2310
  · exact excluded_0011122230_0213
  · exact excluded_0011122203_3210
  · exact excluded_0012033321_1302
end Erdos831.RankedPlane.Replay
