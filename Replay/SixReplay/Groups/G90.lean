module

public import SixReplay.C0011121232_0321
public import SixReplay.C0011122303_1032
public import SixReplay.C0011022313_0132
public import SixReplay.C0011011232_0321
public import SixReplay.C0011022303_1032
public import SixReplay.C0011122313_0132
public import SixReplay.C0011222130_2301
public import SixReplay.C0011011203_1032
public import SixReplay.C0011122310_2103
public import SixReplay.C0011122013_2130
public import SixReplay.C0011022301_2013
public import SixReplay.C0011022310_2103
public import SixReplay.C0011232130_2301
public import SixReplay.C0011021320_1203
public import SixReplay.C0011021302_1023
public import SixReplay.C0011232310_2103

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket90 : List Nat := [637936,637957,638032,638192,638213,638288,639226,639237,639322,639327,639397,639578,640250,640522,641285,642138]
theorem sound90 (n : Nat) (h : n ∈ bucket90) : Excluded n := by
  simp only [bucket90,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011121232_0321
  · exact excluded_0011122303_1032
  · exact excluded_0011022313_0132
  · exact excluded_0011011232_0321
  · exact excluded_0011022303_1032
  · exact excluded_0011122313_0132
  · exact excluded_0011222130_2301
  · exact excluded_0011011203_1032
  · exact excluded_0011122310_2103
  · exact excluded_0011122013_2130
  · exact excluded_0011022301_2013
  · exact excluded_0011022310_2103
  · exact excluded_0011232130_2301
  · exact excluded_0011021320_1203
  · exact excluded_0011021302_1023
  · exact excluded_0011232310_2103
end Erdos831.RankedPlane.Replay
