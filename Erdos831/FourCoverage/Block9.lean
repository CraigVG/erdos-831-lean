module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part72
public import Erdos831.FourCoverage.Part73
public import Erdos831.FourCoverage.Part74
public import Erdos831.FourCoverage.Part75
public import Erdos831.FourCoverage.Part76
public import Erdos831.FourCoverage.Part77
public import Erdos831.FourCoverage.Part78
public import Erdos831.FourCoverage.Part79

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch9 : List Nat := [value72,value73,value74,value75,value76,value77,value78,value79]
theorem block9 : groupBits (batch9 ++ [bound10]) = bound9 := by decide +kernel
theorem prefix9 {ys : List Nat} (h : groupBits ys = bound10) :
    groupBits (batch9 ++ ys) = bound9 := (append_tail _ _ h).trans block9
end Erdos831.RankedPlane.Coverage
