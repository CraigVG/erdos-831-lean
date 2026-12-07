module

public import SixReplay.C0010120323_1203
public import SixReplay.C0011021323_0213
public import SixReplay.C0011121323_0213
public import SixReplay.C0011122303_1023
public import SixReplay.C0011022313_0123
public import SixReplay.C0011011232_0312
public import SixReplay.C0011022303_1023
public import SixReplay.C0011122313_0123
public import SixReplay.C0011021232_0312
public import SixReplay.C0011121232_0312
public import SixReplay.C0011122203_2103
public import SixReplay.C0011122230_2130
public import SixReplay.C0011022213_2013
public import SixReplay.C0012033321_3021
public import SixReplay.C0011022203_2103
public import SixReplay.C0011123310_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket129 : List Nat := [910474,910496,911008,911365,911440,911520,911621,911696,912544,913056,917850,917855,917925,917941,918106,919215]
theorem sound129 (n : Nat) (h : n ∈ bucket129) : Excluded n := by
  simp only [bucket129,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120323_1203
  · exact excluded_0011021323_0213
  · exact excluded_0011121323_0213
  · exact excluded_0011122303_1023
  · exact excluded_0011022313_0123
  · exact excluded_0011011232_0312
  · exact excluded_0011022303_1023
  · exact excluded_0011122313_0123
  · exact excluded_0011021232_0312
  · exact excluded_0011121232_0312
  · exact excluded_0011122203_2103
  · exact excluded_0011122230_2130
  · exact excluded_0011022213_2013
  · exact excluded_0012033321_3021
  · exact excluded_0011022203_2103
  · exact excluded_0011123310_3210
end Erdos831.RankedPlane.Replay
