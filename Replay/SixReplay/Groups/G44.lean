module

public import SixReplay.C0011021310_1023
public import SixReplay.C0011021213_1302
public import SixReplay.C0012032321_2103
public import SixReplay.C0011123230_3012
public import SixReplay.C0011223023_2310
public import SixReplay.C0011123023_2310
public import SixReplay.C0011022302_0213
public import SixReplay.C0011022312_1203
public import SixReplay.C0011122302_0213
public import SixReplay.C0011122032_3210
public import SixReplay.C0011123013_1320
public import SixReplay.C0011232302_0213
public import SixReplay.C0011123203_0312
public import SixReplay.C0011021320_2013
public import SixReplay.C0011232130_3021
public import SixReplay.C0011021302_0213

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket44 : List Nat := [313605,314890,314906,315045,315567,316079,316576,316938,317088,317103,317455,318880,319136,319909,320245,320672]
theorem sound44 (n : Nat) (h : n ∈ bucket44) : Excluded n := by
  simp only [bucket44,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021310_1023
  · exact excluded_0011021213_1302
  · exact excluded_0012032321_2103
  · exact excluded_0011123230_3012
  · exact excluded_0011223023_2310
  · exact excluded_0011123023_2310
  · exact excluded_0011022302_0213
  · exact excluded_0011022312_1203
  · exact excluded_0011122302_0213
  · exact excluded_0011122032_3210
  · exact excluded_0011123013_1320
  · exact excluded_0011232302_0213
  · exact excluded_0011123203_0312
  · exact excluded_0011021320_2013
  · exact excluded_0011232130_3021
  · exact excluded_0011021302_0213
end Erdos831.RankedPlane.Replay
