module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part112
public import Erdos831.FourCoverage.Part113
public import Erdos831.FourCoverage.Part114
public import Erdos831.FourCoverage.Part115
public import Erdos831.FourCoverage.Part116
public import Erdos831.FourCoverage.Part117
public import Erdos831.FourCoverage.Part118
public import Erdos831.FourCoverage.Part119

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch14 : List Nat := [value112,value113,value114,value115,value116,value117,value118,value119]
theorem block14 : groupBits (batch14 ++ [bound15]) = bound14 := by decide +kernel
theorem prefix14 {ys : List Nat} (h : groupBits ys = bound15) :
    groupBits (batch14 ++ ys) = bound14 := (append_tail _ _ h).trans block14
end Erdos831.RankedPlane.Coverage
