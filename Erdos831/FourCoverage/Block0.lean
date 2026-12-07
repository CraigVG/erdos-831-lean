module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part0
public import Erdos831.FourCoverage.Part1
public import Erdos831.FourCoverage.Part2
public import Erdos831.FourCoverage.Part3
public import Erdos831.FourCoverage.Part4
public import Erdos831.FourCoverage.Part5
public import Erdos831.FourCoverage.Part6
public import Erdos831.FourCoverage.Part7

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch0 : List Nat := [value0,value1,value2,value3,value4,value5,value6,value7]
theorem block0 : groupBits (batch0 ++ [bound1]) = bound0 := by decide +kernel
theorem prefix0 {ys : List Nat} (h : groupBits ys = bound1) :
    groupBits (batch0 ++ ys) = bound0 := (append_tail _ _ h).trans block0
end Erdos831.RankedPlane.Coverage
