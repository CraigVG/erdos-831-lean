module

public import Erdos831.FourCoverage.Boundaries
public import Erdos831.FourCoverage.Part104
public import Erdos831.FourCoverage.Part105
public import Erdos831.FourCoverage.Part106
public import Erdos831.FourCoverage.Part107
public import Erdos831.FourCoverage.Part108
public import Erdos831.FourCoverage.Part109
public import Erdos831.FourCoverage.Part110
public import Erdos831.FourCoverage.Part111

@[expose] public section
namespace Erdos831.RankedPlane.Coverage
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def batch13 : List Nat := [value104,value105,value106,value107,value108,value109,value110,value111]
theorem block13 : groupBits (batch13 ++ [bound14]) = bound13 := by decide +kernel
theorem prefix13 {ys : List Nat} (h : groupBits ys = bound14) :
    groupBits (batch13 ++ ys) = bound13 := (append_tail _ _ h).trans block13
end Erdos831.RankedPlane.Coverage
