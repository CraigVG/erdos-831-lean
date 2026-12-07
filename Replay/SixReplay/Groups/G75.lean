module

public import SixReplay.C0011011223_2031
public import SixReplay.C0011022330_3102
public import SixReplay.C0012333220_2103
public import SixReplay.C0011222330_3102
public import SixReplay.C0011022321_2310
public import SixReplay.C0011122023_2031
public import SixReplay.C0011021213_1230
public import SixReplay.C0012032321_2310
public import SixReplay.C0011021312_1320
public import SixReplay.C0011123032_3021
public import SixReplay.C0011232120_2103
public import SixReplay.C0011021310_1302
public import SixReplay.C0011021123_2130
public import SixReplay.C0011123320_2301
public import SixReplay.C0011022203_0231
public import SixReplay.C0011022213_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket75 : List Nat := [540149,540250,540442,540506,541615,541685,542479,542511,543503,543733,543834,544266,545631,545786,546032,546575]
theorem sound75 (n : Nat) (h : n ∈ bucket75) : Excluded n := by
  simp only [bucket75,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011011223_2031
  · exact excluded_0011022330_3102
  · exact excluded_0012333220_2103
  · exact excluded_0011222330_3102
  · exact excluded_0011022321_2310
  · exact excluded_0011122023_2031
  · exact excluded_0011021213_1230
  · exact excluded_0012032321_2310
  · exact excluded_0011021312_1320
  · exact excluded_0011123032_3021
  · exact excluded_0011232120_2103
  · exact excluded_0011021310_1302
  · exact excluded_0011021123_2130
  · exact excluded_0011123320_2301
  · exact excluded_0011022203_0231
  · exact excluded_0011022213_1230
end Erdos831.RankedPlane.Replay
