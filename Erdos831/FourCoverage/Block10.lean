module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part80
public import Erdos831.FourCoverage.Part81
public import Erdos831.FourCoverage.Part82
public import Erdos831.FourCoverage.Part83
public import Erdos831.FourCoverage.Part84
public import Erdos831.FourCoverage.Part85
public import Erdos831.FourCoverage.Part86
public import Erdos831.FourCoverage.Part87

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch10 : List Nat := [value80,value81,value82,value83,value84,value85,value86,value87]
theorem block10 : groupBits (batch10 ++ [bound11]) = bound10 := by decide +kernel
theorem prefix10 {ys : List Nat} (h : groupBits ys = bound11) :
    groupBits (batch10 ++ ys) = bound10 := (append_tail _ _ h).trans block10
end Erdos831.RankedPlane.Coverage
