module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part32
public import Erdos831.FourCoverage.Part33
public import Erdos831.FourCoverage.Part34
public import Erdos831.FourCoverage.Part35
public import Erdos831.FourCoverage.Part36
public import Erdos831.FourCoverage.Part37
public import Erdos831.FourCoverage.Part38
public import Erdos831.FourCoverage.Part39

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch4 : List Nat := [value32,value33,value34,value35,value36,value37,value38,value39]
theorem block4 : groupBits (batch4 ++ [bound5]) = bound4 := by decide +kernel
theorem prefix4 {ys : List Nat} (h : groupBits ys = bound5) :
    groupBits (batch4 ++ ys) = bound4 := (append_tail _ _ h).trans block4
end Erdos831.RankedPlane.Coverage
