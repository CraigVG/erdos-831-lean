module

public import SixReplay.C0012333220_3102
public import SixReplay.C0011011223_1032
public import SixReplay.C0011122330_2103
public import SixReplay.C0011022331_2013
public import SixReplay.C0012133220_3102
public import SixReplay.C0011022330_2103
public import SixReplay.C0011221330_1203
public import SixReplay.C0011021330_1203
public import SixReplay.C0011121332_1023
public import SixReplay.C0011021332_1023
public import SixReplay.C0011121223_1032
public import SixReplay.C0011021223_1032
public import SixReplay.C0010120223_0132
public import SixReplay.C0011221223_1032
public import SixReplay.C0011221330_2103
public import SixReplay.C0011021330_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket107 : List Nat := [770266,770309,770394,770469,770522,770650,771338,771594,772101,772357,773125,773381,773392,773893,774234,774746]
theorem sound107 (n : Nat) (h : n ∈ bucket107) : Excluded n := by
  simp only [bucket107,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0012333220_3102
  · exact excluded_0011011223_1032
  · exact excluded_0011122330_2103
  · exact excluded_0011022331_2013
  · exact excluded_0012133220_3102
  · exact excluded_0011022330_2103
  · exact excluded_0011221330_1203
  · exact excluded_0011021330_1203
  · exact excluded_0011121332_1023
  · exact excluded_0011021332_1023
  · exact excluded_0011121223_1032
  · exact excluded_0011021223_1032
  · exact excluded_0010120223_0132
  · exact excluded_0011221223_1032
  · exact excluded_0011221330_2103
  · exact excluded_0011021330_2103
end Erdos831.RankedPlane.Replay
