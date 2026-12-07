module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked24 : rowCheck mask [2,2,3,3,2,0,0,1,0,3] = true := by decide +kernel
theorem checked25 : rowCheck mask [2,2,3,3,2,0,1,1,2,0] = true := by decide +kernel
theorem checked26 : rowCheck mask [2,2,3,3,2,0,1,1,3,0] = true := by decide +kernel
theorem checked27 : rowCheck mask [2,2,3,3,2,1,1,0,2,0] = true := by decide +kernel
theorem checked28 : rowCheck mask [2,2,3,3,2,1,1,0,3,0] = true := by decide +kernel
theorem checked29 : rowCheck mask [2,2,3,3,2,1,1,1,2,0] = true := by decide +kernel
theorem checked30 : rowCheck mask [2,2,3,3,2,1,1,1,3,0] = true := by decide +kernel
theorem checked31 : rowCheck mask [2,2,3,3,3,0,1,0,2,1] = true := by decide +kernel
end Erdos831.Join
