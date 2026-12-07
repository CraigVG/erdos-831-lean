module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked32 : rowCheck mask [2,2,3,3,3,1,0,1,0,2] = true := by decide +kernel
theorem checked33 : rowCheck mask [2,2,3,3,3,1,1,0,2,0] = true := by decide +kernel
theorem checked34 : rowCheck mask [2,2,3,3,3,1,1,0,2,1] = true := by decide +kernel
theorem checked35 : rowCheck mask [2,2,3,3,3,1,1,0,3,0] = true := by decide +kernel
theorem checked36 : rowCheck mask [2,2,3,3,3,1,1,0,3,2] = true := by decide +kernel
theorem checked37 : rowCheck mask [3,3,0,0,0,2,2,3,2,1] = true := by decide +kernel
theorem checked38 : rowCheck mask [3,3,0,0,3,1,2,2,3,1] = true := by decide +kernel
theorem checked39 : rowCheck mask [3,3,0,0,3,2,2,1,3,1] = true := by decide +kernel
end Erdos831.Join
