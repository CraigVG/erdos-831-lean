module

public import SixReplay.C0012033321_2310
public import SixReplay.C0011122203_0231
public import SixReplay.C0011122230_3201
public import SixReplay.C0011023302_0321
public import SixReplay.C0011232213_1230
public import SixReplay.C0011023312_1320
public import SixReplay.C0011123310_1302
public import SixReplay.C0011023301_0312
public import SixReplay.C0011223023_2031
public import SixReplay.C0011123023_2031
public import SixReplay.C0011232302_0321
public import SixReplay.C0011123203_0231
public import SixReplay.C0011022302_0321
public import SixReplay.C0011022312_1320
public import SixReplay.C0011122302_0321
public import SixReplay.C0011122032_3021

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket76 : List Nat := [546607,546800,546810,547056,547087,547599,547850,548000,549109,549877,550640,550896,551152,551695,551920,551925]
theorem sound76 (n : Nat) (h : n ∈ bucket76) : Excluded n := by
  simp only [bucket76,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012033321_2310
  · exact excluded_0011122203_0231
  · exact excluded_0011122230_3201
  · exact excluded_0011023302_0321
  · exact excluded_0011232213_1230
  · exact excluded_0011023312_1320
  · exact excluded_0011123310_1302
  · exact excluded_0011023301_0312
  · exact excluded_0011223023_2031
  · exact excluded_0011123023_2031
  · exact excluded_0011232302_0321
  · exact excluded_0011123203_0231
  · exact excluded_0011022302_0321
  · exact excluded_0011022312_1320
  · exact excluded_0011122302_0321
  · exact excluded_0011122032_3021
end Erdos831.RankedPlane.Replay
