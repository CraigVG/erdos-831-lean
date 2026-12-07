module

public import SixReplay.C0012133220_1203
public import SixReplay.C0011022331_0312
public import SixReplay.C0011011223_0231
public import SixReplay.C0011022330_1302
public import SixReplay.C0011222330_1302
public import SixReplay.C0012333220_1203
public import SixReplay.C0011122313_2130
public import SixReplay.C0011022303_2031
public import SixReplay.C0011011232_1320
public import SixReplay.C0011022313_2130
public import SixReplay.C0011122303_2031
public import SixReplay.C0011121323_1230
public import SixReplay.C0011021323_1230
public import SixReplay.C0010120323_0231
public import SixReplay.C0011121232_1320
public import SixReplay.C0011021232_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket88 : List Nat := [621642,621728,621808,622090,622346,622410,622943,623093,623375,623455,623605,623631,624399,624432,624655,625423]
theorem sound88 (n : Nat) (h : n ∈ bucket88) : Excluded n := by
  simp only [bucket88,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012133220_1203
  · exact excluded_0011022331_0312
  · exact excluded_0011011223_0231
  · exact excluded_0011022330_1302
  · exact excluded_0011222330_1302
  · exact excluded_0012333220_1203
  · exact excluded_0011122313_2130
  · exact excluded_0011022303_2031
  · exact excluded_0011011232_1320
  · exact excluded_0011022313_2130
  · exact excluded_0011122303_2031
  · exact excluded_0011121323_1230
  · exact excluded_0011021323_1230
  · exact excluded_0010120323_0231
  · exact excluded_0011121232_1320
  · exact excluded_0011021232_1320
end Erdos831.RankedPlane.Replay
