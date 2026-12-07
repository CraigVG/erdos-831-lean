module

public import SixReplay.C0011122013_3102
public import SixReplay.C0011011203_3021
public import SixReplay.C0011222130_0312
public import SixReplay.C0011022302_2013
public import SixReplay.C0011022312_2103
public import SixReplay.C0011122302_2013
public import SixReplay.C0011122032_2310
public import SixReplay.C0011223023_3210
public import SixReplay.C0011123023_3210
public import SixReplay.C0011123013_3120
public import SixReplay.C0011232302_2013
public import SixReplay.C0011123203_3012
public import SixReplay.C0011021312_2103
public import SixReplay.C0011123032_2310
public import SixReplay.C0011022321_1203
public import SixReplay.C0011122023_3210

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket13 : List Nat := [114010,114165,114592,115109,115290,115365,115375,116143,116399,117087,117925,118437,119386,119471,120330,120495]
theorem sound13 (n : Nat) (h : n ∈ bucket13) : Excluded n := by
  simp only [bucket13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011122013_3102
  · exact excluded_0011011203_3021
  · exact excluded_0011222130_0312
  · exact excluded_0011022302_2013
  · exact excluded_0011022312_2103
  · exact excluded_0011122302_2013
  · exact excluded_0011122032_2310
  · exact excluded_0011223023_3210
  · exact excluded_0011123023_3210
  · exact excluded_0011123013_3120
  · exact excluded_0011232302_2013
  · exact excluded_0011123203_3012
  · exact excluded_0011021312_2103
  · exact excluded_0011123032_2310
  · exact excluded_0011022321_1203
  · exact excluded_0011122023_3210
end Erdos831.RankedPlane.Replay
