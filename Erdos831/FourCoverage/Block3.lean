module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part24
public import Erdos831.FourCoverage.Part25
public import Erdos831.FourCoverage.Part26
public import Erdos831.FourCoverage.Part27
public import Erdos831.FourCoverage.Part28
public import Erdos831.FourCoverage.Part29
public import Erdos831.FourCoverage.Part30
public import Erdos831.FourCoverage.Part31

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch3 : List Nat := [value24,value25,value26,value27,value28,value29,value30,value31]
theorem block3 : groupBits (batch3 ++ [bound4]) = bound3 := by decide +kernel
theorem prefix3 {ys : List Nat} (h : groupBits ys = bound4) :
    groupBits (batch3 ++ ys) = bound3 := (append_tail _ _ h).trans block3
end Erdos831.RankedPlane.Coverage
