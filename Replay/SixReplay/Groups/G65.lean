module

public import SixReplay.C0011021320_3012
public import SixReplay.C0011232130_1023
public import SixReplay.C0011123230_2013
public import SixReplay.C0012032321_3102
public import SixReplay.C0011021213_2301
public import SixReplay.C0011123032_0213
public import SixReplay.C0011021312_3201
public import SixReplay.C0011021310_3021
public import SixReplay.C0011232120_1032
public import SixReplay.C0011022321_3102
public import SixReplay.C0011122023_0312
public import SixReplay.C0011011232_1203
public import SixReplay.C0011122303_2310
public import SixReplay.C0011022313_2301
public import SixReplay.C0011022303_2310
public import SixReplay.C0011122313_2301

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket65 : List Nat := [470437,470533,471717,471770,471802,472736,472826,473589,473861,474714,474784,475658,475823,475898,476079,476154]
theorem sound65 (n : Nat) (h : n ∈ bucket65) : Excluded n := by
  simp only [bucket65,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021320_3012
  · exact excluded_0011232130_1023
  · exact excluded_0011123230_2013
  · exact excluded_0012032321_3102
  · exact excluded_0011021213_2301
  · exact excluded_0011123032_0213
  · exact excluded_0011021312_3201
  · exact excluded_0011021310_3021
  · exact excluded_0011232120_1032
  · exact excluded_0011022321_3102
  · exact excluded_0011122023_0312
  · exact excluded_0011011232_1203
  · exact excluded_0011122303_2310
  · exact excluded_0011022313_2301
  · exact excluded_0011022303_2310
  · exact excluded_0011122313_2301
end Erdos831.RankedPlane.Replay
