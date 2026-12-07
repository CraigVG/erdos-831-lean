module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part56
public import Erdos831.FourCoverage.Part57
public import Erdos831.FourCoverage.Part58
public import Erdos831.FourCoverage.Part59
public import Erdos831.FourCoverage.Part60
public import Erdos831.FourCoverage.Part61
public import Erdos831.FourCoverage.Part62
public import Erdos831.FourCoverage.Part63

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch7 : List Nat := [value56,value57,value58,value59,value60,value61,value62,value63]
theorem block7 : groupBits (batch7 ++ [bound8]) = bound7 := by decide +kernel
theorem prefix7 {ys : List Nat} (h : groupBits ys = bound8) :
    groupBits (batch7 ++ ys) = bound7 := (append_tail _ _ h).trans block7
end Erdos831.RankedPlane.Coverage
