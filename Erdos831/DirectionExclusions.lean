module

public import Erdos831.DirectionCases

@[expose] public section

namespace Erdos831.Laurent

theorem toric_exclusion {w : List Nat} (hw : w ∈ toricCases.map Prod.fst) {m : V → ℂ}
    (eval : Evaluation m) (guards : ∀ v ∈ guardRows, m v ≠ 1)
    (relations : ∀ r ∈ wordRows w, Holds m r) : False := by
  obtain ⟨⟨w',c⟩,hc,rfl⟩ := List.mem_map.mp hw
  exact check_sound eval guardRows guards _ c ((List.all_eq_true.mp toric_checked) _ hc) relations

#print axioms toric_exclusion
end Erdos831.Laurent
