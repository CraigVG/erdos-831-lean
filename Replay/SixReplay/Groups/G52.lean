module

public import SixReplay.C0011023311_2103
public import SixReplay.C0011021133_2301
public import SixReplay.C0011023311_0123
public import SixReplay.C0011012233_0312
public import SixReplay.C0011021133_0321
public import SixReplay.C0011122233_1302
public import SixReplay.C0011022233_0312
public import SixReplay.C0011022233_1302
public import SixReplay.C0011122233_0312
public import SixReplay.C0011022203_2301
public import SixReplay.C0012033321_3120
public import SixReplay.C0011022213_2310
public import SixReplay.C0011122230_2031
public import SixReplay.C0011122203_2301
public import SixReplay.C0011232213_2310
public import SixReplay.C0011023302_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket52 : List Nat := [389722,389882,391248,391328,391408,392202,392352,392714,392864,393978,394143,394159,394229,394234,394415,395002]
theorem sound52 (n : Nat) (h : n ∈ bucket52) : Excluded n := by
  simp only [bucket52,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011023311_2103
  · exact excluded_0011021133_2301
  · exact excluded_0011023311_0123
  · exact excluded_0011012233_0312
  · exact excluded_0011021133_0321
  · exact excluded_0011122233_1302
  · exact excluded_0011022233_0312
  · exact excluded_0011022233_1302
  · exact excluded_0011122233_0312
  · exact excluded_0011022203_2301
  · exact excluded_0012033321_3120
  · exact excluded_0011022213_2310
  · exact excluded_0011122230_2031
  · exact excluded_0011122203_2301
  · exact excluded_0011232213_2310
  · exact excluded_0011023302_3201
end Erdos831.RankedPlane.Replay
