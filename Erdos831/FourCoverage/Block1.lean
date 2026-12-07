module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part8
public import Erdos831.FourCoverage.Part9
public import Erdos831.FourCoverage.Part10
public import Erdos831.FourCoverage.Part11
public import Erdos831.FourCoverage.Part12
public import Erdos831.FourCoverage.Part13
public import Erdos831.FourCoverage.Part14
public import Erdos831.FourCoverage.Part15

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch1 : List Nat := [value8,value9,value10,value11,value12,value13,value14,value15]
theorem block1 : groupBits (batch1 ++ [bound2]) = bound1 := by decide +kernel
theorem prefix1 {ys : List Nat} (h : groupBits ys = bound2) :
    groupBits (batch1 ++ ys) = bound1 := (append_tail _ _ h).trans block1
end Erdos831.RankedPlane.Coverage
