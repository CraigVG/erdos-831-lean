module

public import SixReplay.C0011023312_3210
public import SixReplay.C0011021123_1320
public import SixReplay.C0011123320_3021
public import SixReplay.C0011023301_3102
public import SixReplay.C0011123310_3012
public import SixReplay.C0011232302_3201
public import SixReplay.C0011022302_3201
public import SixReplay.C0011022312_3210
public import SixReplay.C0011122032_0231
public import SixReplay.C0011223023_0321
public import SixReplay.C0011123023_0321
public import SixReplay.C0011123013_0312
public import SixReplay.C0012032321_3120
public import SixReplay.C0011021213_2310
public import SixReplay.C0011123230_2031
public import SixReplay.C0011021312_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket53 : List Nat := [395183,396047,396277,396890,396965,397818,399098,399279,399344,400112,400368,401056,402335,402351,402421,403375]
theorem sound53 (n : Nat) (h : n ∈ bucket53) : Excluded n := by
  simp only [bucket53,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011023312_3210
  · exact excluded_0011021123_1320
  · exact excluded_0011123320_3021
  · exact excluded_0011023301_3102
  · exact excluded_0011123310_3012
  · exact excluded_0011232302_3201
  · exact excluded_0011022302_3201
  · exact excluded_0011022312_3210
  · exact excluded_0011122032_0231
  · exact excluded_0011223023_0321
  · exact excluded_0011123023_0321
  · exact excluded_0011123013_0312
  · exact excluded_0012032321_3120
  · exact excluded_0011021213_2310
  · exact excluded_0011123230_2031
  · exact excluded_0011021312_3210
end Erdos831.RankedPlane.Replay
