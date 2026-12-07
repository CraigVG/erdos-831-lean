module

public import SixReplay.C0011021230_0123
public import SixReplay.C0011232301_1230
public import SixReplay.C0011232310_0231
public import SixReplay.C0011221230_0123
public import SixReplay.C0010230321_1032
public import SixReplay.C0012032301_1230
public import SixReplay.C0011231320_0132
public import SixReplay.C0011021203_3120
public import SixReplay.C0010120213_3021
public import SixReplay.C0011021320_0132
public import SixReplay.C0011232130_0213
public import SixReplay.C0011023312_2031
public import SixReplay.C0011232213_3021
public import SixReplay.C0011023302_2130
public import SixReplay.C0011023301_1230
public import SixReplay.C0011123310_0231

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket32 : List Nat := [235600,235791,236016,236112,236357,236367,236368,236383,236405,236624,236960,238069,238325,238431,239375,239600]
theorem sound32 (n : Nat) (h : n ∈ bucket32) : Excluded n := by
  simp only [bucket32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021230_0123
  · exact excluded_0011232301_1230
  · exact excluded_0011232310_0231
  · exact excluded_0011221230_0123
  · exact excluded_0010230321_1032
  · exact excluded_0012032301_1230
  · exact excluded_0011231320_0132
  · exact excluded_0011021203_3120
  · exact excluded_0010120213_3021
  · exact excluded_0011021320_0132
  · exact excluded_0011232130_0213
  · exact excluded_0011023312_2031
  · exact excluded_0011232213_3021
  · exact excluded_0011023302_2130
  · exact excluded_0011023301_1230
  · exact excluded_0011123310_0231
end Erdos831.RankedPlane.Replay
