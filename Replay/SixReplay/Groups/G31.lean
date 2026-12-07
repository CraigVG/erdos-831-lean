module

public import SixReplay.C0011122032_2103
public import SixReplay.C0011122302_2130
public import SixReplay.C0011022312_2031
public import SixReplay.C0011022302_2130
public import SixReplay.C0011123013_3201
public import SixReplay.C0011232302_2130
public import SixReplay.C0011123203_3120
public import SixReplay.C0011123023_3102
public import SixReplay.C0011223023_3102
public import SixReplay.C0011021302_2130
public import SixReplay.C0011022310_0231
public import SixReplay.C0011222130_0213
public import SixReplay.C0011022301_1230
public import SixReplay.C0011011203_3120
public import SixReplay.C0011122310_0231
public import SixReplay.C0011122013_3201

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket31 : List Nat := [229722,229727,229877,230239,231418,231519,231775,232794,233306,234335,234736,234912,235279,235359,235504,235514]
theorem sound31 (n : Nat) (h : n ∈ bucket31) : Excluded n := by
  simp only [bucket31,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122032_2103
  · exact excluded_0011122302_2130
  · exact excluded_0011022312_2031
  · exact excluded_0011022302_2130
  · exact excluded_0011123013_3201
  · exact excluded_0011232302_2130
  · exact excluded_0011123203_3120
  · exact excluded_0011123023_3102
  · exact excluded_0011223023_3102
  · exact excluded_0011021302_2130
  · exact excluded_0011022310_0231
  · exact excluded_0011222130_0213
  · exact excluded_0011022301_1230
  · exact excluded_0011011203_3120
  · exact excluded_0011122310_0231
  · exact excluded_0011122013_3201
end Erdos831.RankedPlane.Replay
