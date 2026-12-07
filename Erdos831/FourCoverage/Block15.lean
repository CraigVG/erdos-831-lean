module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part120
public import Erdos831.FourCoverage.Part121
public import Erdos831.FourCoverage.Part122
public import Erdos831.FourCoverage.Part123
public import Erdos831.FourCoverage.Part124
public import Erdos831.FourCoverage.Part125
public import Erdos831.FourCoverage.Part126
public import Erdos831.FourCoverage.Part127

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch15 : List Nat := [value120,value121,value122,value123,value124,value125,value126,value127]
theorem block15 : groupBits (batch15 ++ [bound16]) = bound15 := by decide +kernel
theorem prefix15 {ys : List Nat} (h : groupBits ys = bound16) :
    groupBits (batch15 ++ ys) = bound15 := (append_tail _ _ h).trans block15
end Erdos831.RankedPlane.Coverage
