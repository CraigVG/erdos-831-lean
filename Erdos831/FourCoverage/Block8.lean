module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part64
public import Erdos831.FourCoverage.Part65
public import Erdos831.FourCoverage.Part66
public import Erdos831.FourCoverage.Part67
public import Erdos831.FourCoverage.Part68
public import Erdos831.FourCoverage.Part69
public import Erdos831.FourCoverage.Part70
public import Erdos831.FourCoverage.Part71

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch8 : List Nat := [value64,value65,value66,value67,value68,value69,value70,value71]
theorem block8 : groupBits (batch8 ++ [bound9]) = bound8 := by decide +kernel
theorem prefix8 {ys : List Nat} (h : groupBits ys = bound9) :
    groupBits (batch8 ++ ys) = bound8 := (append_tail _ _ h).trans block8
end Erdos831.RankedPlane.Coverage
