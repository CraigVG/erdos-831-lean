module

public import SixReplay.C0011232301_2013
public import SixReplay.C0011021203_1032
public import SixReplay.C0011231320_1203
public import SixReplay.C0010120213_0132
public import SixReplay.C0010230321_0213
public import SixReplay.C0012032301_2013
public import SixReplay.C0011021230_1302
public import SixReplay.C0011221230_1302
public import SixReplay.C0011232120_3201
public import SixReplay.C0011021310_2103
public import SixReplay.C0011122023_1230
public import SixReplay.C0011022321_0213
public import SixReplay.C0011123032_1320
public import SixReplay.C0011021312_0123
public import SixReplay.C0011123230_1302
public import SixReplay.C0011021213_0132

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket91 : List Nat := [642213,642309,642314,642320,642336,642341,642570,642826,643578,643674,644111,644256,645135,645200,646154,646224]
theorem sound91 (n : Nat) (h : n ∈ bucket91) : Excluded n := by
  simp only [bucket91,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011232301_2013
  · exact excluded_0011021203_1032
  · exact excluded_0011231320_1203
  · exact excluded_0010120213_0132
  · exact excluded_0010230321_0213
  · exact excluded_0012032301_2013
  · exact excluded_0011021230_1302
  · exact excluded_0011221230_1302
  · exact excluded_0011232120_3201
  · exact excluded_0011021310_2103
  · exact excluded_0011122023_1230
  · exact excluded_0011022321_0213
  · exact excluded_0011123032_1320
  · exact excluded_0011021312_0123
  · exact excluded_0011123230_1302
  · exact excluded_0011021213_0132
end Erdos831.RankedPlane.Replay
