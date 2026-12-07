module

public import SixReplay.C0010120323_0321
public import SixReplay.C0011123010_3012
public import SixReplay.C0011012323_1320
public import SixReplay.C0012032121_3120
public import SixReplay.C0011021313_2310
public import SixReplay.C0011122323_1320
public import SixReplay.C0011022323_0321
public import SixReplay.C0011022323_1320
public import SixReplay.C0011122323_0321
public import SixReplay.C0012032121_0123
public import SixReplay.C0011021313_0312
public import SixReplay.C0011012323_0321
public import SixReplay.C0011123010_2013
public import SixReplay.C0011021232_0231
public import SixReplay.C0011121232_0231
public import SixReplay.C0010120323_1320

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket56 : List Nat := [412464,413349,418575,418719,418735,419855,420080,420623,420848,421008,421024,421104,422565,423152,423920,424143]
theorem sound56 (n : Nat) (h : n ∈ bucket56) : Excluded n := by
  simp only [bucket56,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0010120323_0321
  · exact excluded_0011123010_3012
  · exact excluded_0011012323_1320
  · exact excluded_0012032121_3120
  · exact excluded_0011021313_2310
  · exact excluded_0011122323_1320
  · exact excluded_0011022323_0321
  · exact excluded_0011022323_1320
  · exact excluded_0011122323_0321
  · exact excluded_0012032121_0123
  · exact excluded_0011021313_0312
  · exact excluded_0011012323_0321
  · exact excluded_0011123010_2013
  · exact excluded_0011021232_0231
  · exact excluded_0011121232_0231
  · exact excluded_0010120323_1320
end Erdos831.RankedPlane.Replay
