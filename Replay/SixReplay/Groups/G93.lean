module

public import SixReplay.C0011232213_0132
public import SixReplay.C0011122203_1032
public import SixReplay.C0011122230_1302
public import SixReplay.C0011022213_0132
public import SixReplay.C0012033321_0213
public import SixReplay.C0011022203_1032
public import SixReplay.C0011122233_2130
public import SixReplay.C0011022233_2031
public import SixReplay.C0011022233_2130
public import SixReplay.C0011122233_2031
public import SixReplay.C0011021133_1230
public import SixReplay.C0011012233_2130
public import SixReplay.C0011023311_3210
public import SixReplay.C0011021133_1032
public import SixReplay.C0011023311_3012
public import SixReplay.C0011012233_2031

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket93 : List Nat := [654160,654341,654346,654416,654432,654597,655711,655861,656223,656373,657167,657247,657327,658693,658853,658933]
theorem sound93 (n : Nat) (h : n ∈ bucket93) : Excluded n := by
  simp only [bucket93,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232213_0132
  · exact excluded_0011122203_1032
  · exact excluded_0011122230_1302
  · exact excluded_0011022213_0132
  · exact excluded_0012033321_0213
  · exact excluded_0011022203_1032
  · exact excluded_0011122233_2130
  · exact excluded_0011022233_2031
  · exact excluded_0011022233_2130
  · exact excluded_0011122233_2031
  · exact excluded_0011021133_1230
  · exact excluded_0011012233_2130
  · exact excluded_0011023311_3210
  · exact excluded_0011021133_1032
  · exact excluded_0011023311_3012
  · exact excluded_0011012233_2031
end Erdos831.RankedPlane.Replay
