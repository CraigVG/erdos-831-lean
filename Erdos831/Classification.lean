module

public import Erdos831.Filters.Result
public import Erdos831.SixReduction

public section
namespace Erdos831.RankedPlane

/-- The sole remaining inputs here are the checked ordered exclusions. -/
theorem lower_six_of_exclusions (checked : ∀ n ∈ Filters.rejected, Excluded n) :
    5 ≤ Erdos831.h 6 := by
  apply six_of_local
  exact local_of_catalog (catalog_cover Coverage.shards Coverage.correct Coverage.full)
    Filters.classify checked

#print axioms lower_six_of_exclusions
end Erdos831.RankedPlane
