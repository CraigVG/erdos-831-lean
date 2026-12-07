module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part128

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch16 : List Nat := [value128]
theorem block16 : groupBits (batch16 ++ [bound17]) = bound16 := by decide +kernel
theorem prefix16 {ys : List Nat} (h : groupBits ys = bound17) :
    groupBits (batch16 ++ ys) = bound16 := (append_tail _ _ h).trans block16
end Erdos831.RankedPlane.Coverage
