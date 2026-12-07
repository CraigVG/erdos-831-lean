module

public import SixReplay.C0011232213_2301
public import SixReplay.C0011023312_3201
public import SixReplay.C0011023302_3210
public import SixReplay.C0011023301_3120
public import SixReplay.C0011123310_3021
public import SixReplay.C0011021123_1302
public import SixReplay.C0011123320_3012
public import SixReplay.C0011232302_3210
public import SixReplay.C0011123203_2310
public import SixReplay.C0011122032_0213
public import SixReplay.C0011122302_3210
public import SixReplay.C0011022312_3201
public import SixReplay.C0011022302_3210
public import SixReplay.C0011123013_0321
public import SixReplay.C0011123023_0312
public import SixReplay.C0011223023_0312

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket63 : List Nat := [460026,460538,460719,461663,461813,462346,462501,463279,463535,464544,464559,464634,464815,465904,466592,466848]
theorem sound63 (n : Nat) (h : n ∈ bucket63) : Excluded n := by
  simp only [bucket63,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232213_2301
  · exact excluded_0011023312_3201
  · exact excluded_0011023302_3210
  · exact excluded_0011023301_3120
  · exact excluded_0011123310_3021
  · exact excluded_0011021123_1302
  · exact excluded_0011123320_3012
  · exact excluded_0011232302_3210
  · exact excluded_0011123203_2310
  · exact excluded_0011122032_0213
  · exact excluded_0011122302_3210
  · exact excluded_0011022312_3201
  · exact excluded_0011022302_3210
  · exact excluded_0011123013_0321
  · exact excluded_0011123023_0312
  · exact excluded_0011223023_0312
end Erdos831.RankedPlane.Replay
