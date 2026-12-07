module

public import SixReplay.C0011021323_1203
public import SixReplay.C0010120323_0213
public import SixReplay.C0011123010_3120
public import SixReplay.C0011121232_1302
public import SixReplay.C0011021232_1302
public import SixReplay.C0011012323_1203
public import SixReplay.C0011021313_2103
public import SixReplay.C0012032121_3201
public import SixReplay.C0011122323_1203
public import SixReplay.C0011022323_0213
public import SixReplay.C0011022323_1203
public import SixReplay.C0011122323_0213
public import SixReplay.C0011021313_0123
public import SixReplay.C0012032121_0231
public import SixReplay.C0011012323_0213
public import SixReplay.C0011123010_2130

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket128 : List Nat := [902666,902688,903519,904202,904714,905738,905818,905850,906250,906400,906762,906912,907344,907376,907424,909663]
theorem sound128 (n : Nat) (h : n ∈ bucket128) : Excluded n := by
  simp only [bucket128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011021323_1203
  · exact excluded_0010120323_0213
  · exact excluded_0011123010_3120
  · exact excluded_0011121232_1302
  · exact excluded_0011021232_1302
  · exact excluded_0011012323_1203
  · exact excluded_0011021313_2103
  · exact excluded_0012032121_3201
  · exact excluded_0011122323_1203
  · exact excluded_0011022323_0213
  · exact excluded_0011022323_1203
  · exact excluded_0011122323_0213
  · exact excluded_0011021313_0123
  · exact excluded_0012032121_0231
  · exact excluded_0011012323_0213
  · exact excluded_0011123010_2130
end Erdos831.RankedPlane.Replay
