module

public import SixReplay.C0011021320_3102
public import SixReplay.C0011123203_2130
public import SixReplay.C0011232302_3120
public import SixReplay.C0011123013_0231
public import SixReplay.C0011122032_0123
public import SixReplay.C0011122302_3120
public import SixReplay.C0011022312_3021
public import SixReplay.C0011022302_3120
public import SixReplay.C0011123023_0132
public import SixReplay.C0011223023_0132
public import SixReplay.C0011123230_2103
public import SixReplay.C0012032321_3012
public import SixReplay.C0011021213_2031
public import SixReplay.C0011021310_3201
public import SixReplay.C0011232120_1302
public import SixReplay.C0011123032_0123

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket101 : List Nat := [728666,729439,729695,731120,731472,731487,731637,731999,732496,733008,733530,733669,733685,734970,734986,735568]
theorem sound101 (n : Nat) (h : n ∈ bucket101) : Excluded n := by
  simp only [bucket101,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021320_3102
  · exact excluded_0011123203_2130
  · exact excluded_0011232302_3120
  · exact excluded_0011123013_0231
  · exact excluded_0011122032_0123
  · exact excluded_0011122302_3120
  · exact excluded_0011022312_3021
  · exact excluded_0011022302_3120
  · exact excluded_0011123023_0132
  · exact excluded_0011223023_0132
  · exact excluded_0011123230_2103
  · exact excluded_0012032321_3012
  · exact excluded_0011021213_2031
  · exact excluded_0011021310_3201
  · exact excluded_0011232120_1302
  · exact excluded_0011123032_0123
end Erdos831.RankedPlane.Replay
