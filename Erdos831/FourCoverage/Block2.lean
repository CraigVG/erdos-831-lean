module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part16
public import Erdos831.FourCoverage.Part17
public import Erdos831.FourCoverage.Part18
public import Erdos831.FourCoverage.Part19
public import Erdos831.FourCoverage.Part20
public import Erdos831.FourCoverage.Part21
public import Erdos831.FourCoverage.Part22
public import Erdos831.FourCoverage.Part23

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch2 : List Nat := [value16,value17,value18,value19,value20,value21,value22,value23]
theorem block2 : groupBits (batch2 ++ [bound3]) = bound2 := by decide +kernel
theorem prefix2 {ys : List Nat} (h : groupBits ys = bound3) :
    groupBits (batch2 ++ ys) = bound2 := (append_tail _ _ h).trans block2
end Erdos831.RankedPlane.Coverage
