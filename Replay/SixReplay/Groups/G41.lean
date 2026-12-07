module

public import SixReplay.C0012032321_2130
public import SixReplay.C0011123230_3021
public import SixReplay.C0011232120_2013
public import SixReplay.C0011021310_1032
public import SixReplay.C0011223023_2301
public import SixReplay.C0011123023_2301
public import SixReplay.C0011022302_0231
public import SixReplay.C0011022312_1230
public import SixReplay.C0011122302_0231
public import SixReplay.C0011122032_3201
public import SixReplay.C0011232302_0231
public import SixReplay.C0011123203_0321
public import SixReplay.C0011123013_1302
public import SixReplay.C0011021123_2310
public import SixReplay.C0011123320_2031
public import SixReplay.C0011023302_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket41 : List Nat := [297759,297973,298149,298245,299258,300026,300272,300815,301040,301050,301552,302064,302090,304047,304117,304368]
theorem sound41 (n : Nat) (h : n ∈ bucket41) : Excluded n := by
  simp only [bucket41,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012032321_2130
  · exact excluded_0011123230_3021
  · exact excluded_0011232120_2013
  · exact excluded_0011021310_1032
  · exact excluded_0011223023_2301
  · exact excluded_0011123023_2301
  · exact excluded_0011022302_0231
  · exact excluded_0011022312_1230
  · exact excluded_0011122302_0231
  · exact excluded_0011122032_3201
  · exact excluded_0011232302_0231
  · exact excluded_0011123203_0321
  · exact excluded_0011123013_1302
  · exact excluded_0011021123_2310
  · exact excluded_0011123320_2031
  · exact excluded_0011023302_0231
end Erdos831.RankedPlane.Replay
