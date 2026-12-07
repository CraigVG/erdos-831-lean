module

public import SixReplay.C0011122313_3012
public import SixReplay.C0011022302_2301
public import SixReplay.C0011022312_2310
public import SixReplay.C0011122032_2031
public import SixReplay.C0011122302_2301
public import SixReplay.C0011232302_2301
public import SixReplay.C0011123203_3201
public import SixReplay.C0011223023_3021
public import SixReplay.C0011123023_3021
public import SixReplay.C0011123013_3012
public import SixReplay.C0011232213_3210
public import SixReplay.C0011023312_2310
public import SixReplay.C0012033321_1320
public import SixReplay.C0011022213_3210
public import SixReplay.C0011122230_0231
public import SixReplay.C0011122203_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket18 : List Nat := [147109,148218,148399,148469,148474,148730,149498,150261,150517,151205,151983,152495,153487,153519,153584,153594]
theorem sound18 (n : Nat) (h : n ∈ bucket18) : Excluded n := by
  simp only [bucket18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122313_3012
  · exact excluded_0011022302_2301
  · exact excluded_0011022312_2310
  · exact excluded_0011122032_2031
  · exact excluded_0011122302_2301
  · exact excluded_0011232302_2301
  · exact excluded_0011123203_3201
  · exact excluded_0011223023_3021
  · exact excluded_0011123023_3021
  · exact excluded_0011123013_3012
  · exact excluded_0011232213_3210
  · exact excluded_0011023312_2310
  · exact excluded_0012033321_1320
  · exact excluded_0011022213_3210
  · exact excluded_0011122230_0231
  · exact excluded_0011122203_3201
end Erdos831.RankedPlane.Replay
