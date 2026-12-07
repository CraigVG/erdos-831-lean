module

public import Erdos831.SixJoin.Part0
public import Erdos831.SixJoin.Part1
public import Erdos831.SixJoin.Part2
public import Erdos831.SixJoin.Part3
public import Erdos831.SixJoin.Part4
public import Erdos831.SixJoin.Part5

@[expose] public section
namespace Erdos831.Join
theorem six_join {a : List Nat} (ha : a ∈ inputs) {lo hi : Nat} (hl : lo<4096) (hh : hi<256)
    (dels : ∀ d : Fin 5, ((quadKeys a)[d.val]!,extension lo hi d.val) ∈ projections inputs) : False := by
  have H : rowCheck mask a = true := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
    · exact checked12
    · exact checked13
    · exact checked14
    · exact checked15
    · exact checked16
    · exact checked17
    · exact checked18
    · exact checked19
    · exact checked20
    · exact checked21
    · exact checked22
    · exact checked23
    · exact checked24
    · exact checked25
    · exact checked26
    · exact checked27
    · exact checked28
    · exact checked29
    · exact checked30
    · exact checked31
    · exact checked32
    · exact checked33
    · exact checked34
    · exact checked35
    · exact checked36
    · exact checked37
    · exact checked38
    · exact checked39
    · exact checked40
    · exact checked41
    · exact checked42
    · exact checked43
    · exact checked44
    · exact checked45
  have keep (d : Fin 5) := List.all_eq_true.mp mask_cover _ (dels d)
  exact noExtension_sound H hl hh (keep 0) (keep 1) (keep 2) (keep 3) (keep 4)
#print axioms six_join
end Erdos831.Join
