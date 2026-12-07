module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part40
public import Erdos831.FourCoverage.Part41
public import Erdos831.FourCoverage.Part42
public import Erdos831.FourCoverage.Part43
public import Erdos831.FourCoverage.Part44
public import Erdos831.FourCoverage.Part45
public import Erdos831.FourCoverage.Part46
public import Erdos831.FourCoverage.Part47

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch5 : List Nat := [value40,value41,value42,value43,value44,value45,value46,value47]
theorem block5 : groupBits (batch5 ++ [bound6]) = bound5 := by decide +kernel
theorem prefix5 {ys : List Nat} (h : groupBits ys = bound6) :
    groupBits (batch5 ++ ys) = bound5 := (append_tail _ _ h).trans block5
end Erdos831.RankedPlane.Coverage
