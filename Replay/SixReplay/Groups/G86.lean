module

public import SixReplay.C0011022310_3102
public import SixReplay.C0011222130_1302
public import SixReplay.C0012333220_3201
public import SixReplay.C0011222330_2301
public import SixReplay.C0011022330_2301
public import SixReplay.C0011011223_1230
public import SixReplay.C0012133220_3201
public import SixReplay.C0011022331_2310
public import SixReplay.C0011122330_2301
public import SixReplay.C0011121223_1230
public import SixReplay.C0011221223_1230
public import SixReplay.C0011021223_1230
public import SixReplay.C0010120223_0231
public import SixReplay.C0011121332_1320
public import SixReplay.C0011021332_1320
public import SixReplay.C0011021330_1302

@[expose] public section
namespace Erdos831.RankedPlane.Replay
def bucket86 : List Nat := [605786,605962,606330,606458,606970,606991,607098,607151,607226,607247,607503,608015,608048,608271,609039,609802]
theorem sound86 (n : Nat) (h : n ∈ bucket86) : Excluded n := by
  simp only [bucket86,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_0011022310_3102
  · exact excluded_0011222130_1302
  · exact excluded_0012333220_3201
  · exact excluded_0011222330_2301
  · exact excluded_0011022330_2301
  · exact excluded_0011011223_1230
  · exact excluded_0012133220_3201
  · exact excluded_0011022331_2310
  · exact excluded_0011122330_2301
  · exact excluded_0011121223_1230
  · exact excluded_0011221223_1230
  · exact excluded_0011021223_1230
  · exact excluded_0010120223_0231
  · exact excluded_0011121332_1320
  · exact excluded_0011021332_1320
  · exact excluded_0011021330_1302
end Erdos831.RankedPlane.Replay
