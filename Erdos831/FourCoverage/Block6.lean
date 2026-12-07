module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part48
public import Erdos831.FourCoverage.Part49
public import Erdos831.FourCoverage.Part50
public import Erdos831.FourCoverage.Part51
public import Erdos831.FourCoverage.Part52
public import Erdos831.FourCoverage.Part53
public import Erdos831.FourCoverage.Part54
public import Erdos831.FourCoverage.Part55

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch6 : List Nat := [value48,value49,value50,value51,value52,value53,value54,value55]
theorem block6 : groupBits (batch6 ++ [bound7]) = bound6 := by decide +kernel
theorem prefix6 {ys : List Nat} (h : groupBits ys = bound7) :
    groupBits (batch6 ++ ys) = bound6 := (append_tail _ _ h).trans block6
end Erdos831.RankedPlane.Coverage
