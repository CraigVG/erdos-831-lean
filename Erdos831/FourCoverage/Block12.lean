module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part96
public import Erdos831.FourCoverage.Part97
public import Erdos831.FourCoverage.Part98
public import Erdos831.FourCoverage.Part99
public import Erdos831.FourCoverage.Part100
public import Erdos831.FourCoverage.Part101
public import Erdos831.FourCoverage.Part102
public import Erdos831.FourCoverage.Part103

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch12 : List Nat := [value96,value97,value98,value99,value100,value101,value102,value103]
theorem block12 : groupBits (batch12 ++ [bound13]) = bound12 := by decide +kernel
theorem prefix12 {ys : List Nat} (h : groupBits ys = bound13) :
    groupBits (batch12 ++ ys) = bound12 := (append_tail _ _ h).trans block12
end Erdos831.RankedPlane.Coverage
