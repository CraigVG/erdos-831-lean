module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part88
public import Erdos831.FourCoverage.Part89
public import Erdos831.FourCoverage.Part90
public import Erdos831.FourCoverage.Part91
public import Erdos831.FourCoverage.Part92
public import Erdos831.FourCoverage.Part93
public import Erdos831.FourCoverage.Part94
public import Erdos831.FourCoverage.Part95

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch11 : List Nat := [value88,value89,value90,value91,value92,value93,value94,value95]
theorem block11 : groupBits (batch11 ++ [bound12]) = bound11 := by decide +kernel
theorem prefix11 {ys : List Nat} (h : groupBits ys = bound12) :
    groupBits (batch11 ++ ys) = bound11 := (append_tail _ _ h).trans block11
end Erdos831.RankedPlane.Coverage
