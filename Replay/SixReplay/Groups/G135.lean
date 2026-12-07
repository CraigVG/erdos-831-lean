module

public import SixReplay.C0011123203_1203
public import SixReplay.C0011232302_1302
public import SixReplay.C0011123023_1023
public import SixReplay.C0011223023_1023
public import SixReplay.C0011122032_1032
public import SixReplay.C0011122302_1302
public import SixReplay.C0011022312_0312
public import SixReplay.C0011022302_1302
public import SixReplay.C0011222330_2130
public import SixReplay.C0012333220_3120
public import SixReplay.C0011011223_1023
public import SixReplay.C0011122330_2130
public import SixReplay.C0012133220_3120
public import SixReplay.C0011022331_2031
public import SixReplay.C0011022330_2130
public import SixReplay.C0011221330_1230

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket135 : List Nat := [947210,947978,948229,948741,949253,949258,949408,949770,950367,950431,950533,950623,950687,950773,951135,951567]
theorem sound135 (n : Nat) (h : n ∈ bucket135) : Excluded n := by
  simp only [bucket135,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123203_1203
  · exact excluded_0011232302_1302
  · exact excluded_0011123023_1023
  · exact excluded_0011223023_1023
  · exact excluded_0011122032_1032
  · exact excluded_0011122302_1302
  · exact excluded_0011022312_0312
  · exact excluded_0011022302_1302
  · exact excluded_0011222330_2130
  · exact excluded_0012333220_3120
  · exact excluded_0011011223_1023
  · exact excluded_0011122330_2130
  · exact excluded_0012133220_3120
  · exact excluded_0011022331_2031
  · exact excluded_0011022330_2130
  · exact excluded_0011221330_1230
end Erdos831.RankedPlane.Replay
