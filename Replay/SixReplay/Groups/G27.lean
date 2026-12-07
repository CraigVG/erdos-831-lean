module

public import SixReplay.C0011123010_0231
public import SixReplay.C0011122303_3120
public import SixReplay.C0011011232_2013
public import SixReplay.C0011022313_3021
public import SixReplay.C0011022303_3120
public import SixReplay.C0011122313_3021
public import SixReplay.C0010120323_3102
public import SixReplay.C0011021323_3012
public import SixReplay.C0011121323_3012
public import SixReplay.C0011012323_3102
public import SixReplay.C0012032121_1302
public import SixReplay.C0011021313_3201
public import SixReplay.C0011012323_3012
public import SixReplay.C0012032121_1032
public import SixReplay.C0011021313_3021
public import SixReplay.C0011122323_3102

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket27 : List Nat := [206832,207199,207269,207349,207711,207861,208282,208293,208549,210522,210634,210682,211365,211397,211445,212314]
theorem sound27 (n : Nat) (h : n ∈ bucket27) : Excluded n := by
  simp only [bucket27,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011123010_0231
  · exact excluded_0011122303_3120
  · exact excluded_0011011232_2013
  · exact excluded_0011022313_3021
  · exact excluded_0011022303_3120
  · exact excluded_0011122313_3021
  · exact excluded_0010120323_3102
  · exact excluded_0011021323_3012
  · exact excluded_0011121323_3012
  · exact excluded_0011012323_3102
  · exact excluded_0012032121_1302
  · exact excluded_0011021313_3201
  · exact excluded_0011012323_3012
  · exact excluded_0012032121_1032
  · exact excluded_0011021313_3021
  · exact excluded_0011122323_3102
end Erdos831.RankedPlane.Replay
