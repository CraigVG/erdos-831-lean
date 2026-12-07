module

public import SixReplay.C0011022213_3102
public import SixReplay.C0011122230_0312
public import SixReplay.C0011122203_3012
public import SixReplay.C0011121232_2130
public import SixReplay.C0011021232_2130
public import SixReplay.C0011122313_3210
public import SixReplay.C0011011232_2130
public import SixReplay.C0011022313_3210
public import SixReplay.C0011121323_3120
public import SixReplay.C0011021323_3120
public import SixReplay.C0010120323_3021
public import SixReplay.C0011123010_0312
public import SixReplay.C0011012323_3120
public import SixReplay.C0012032121_1320
public import SixReplay.C0011021313_3210
public import SixReplay.C0011122323_3120

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket16 : List Nat := [130650,130720,130725,135519,136031,136879,137055,137135,137567,138079,138101,138912,141151,141199,141231,141663]
theorem sound16 (n : Nat) (h : n ∈ bucket16) : Excluded n := by
  simp only [bucket16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022213_3102
  · exact excluded_0011122230_0312
  · exact excluded_0011122203_3012
  · exact excluded_0011121232_2130
  · exact excluded_0011021232_2130
  · exact excluded_0011122313_3210
  · exact excluded_0011011232_2130
  · exact excluded_0011022313_3210
  · exact excluded_0011121323_3120
  · exact excluded_0011021323_3120
  · exact excluded_0010120323_3021
  · exact excluded_0011123010_0312
  · exact excluded_0011012323_3120
  · exact excluded_0012032121_1320
  · exact excluded_0011021313_3210
  · exact excluded_0011122323_3120
end Erdos831.RankedPlane.Replay
