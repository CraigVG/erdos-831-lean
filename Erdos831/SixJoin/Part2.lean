module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked16 : rowCheck mask [1,1,2,2,2,0,3,0,1,3] = true := by decide +kernel
theorem checked17 : rowCheck mask [1,1,2,2,3,0,3,0,1,3] = true := by decide +kernel
theorem checked18 : rowCheck mask [1,1,3,3,1,0,0,2,3,2] = true := by decide +kernel
theorem checked19 : rowCheck mask [1,1,3,3,1,0,0,2,3,3] = true := by decide +kernel
theorem checked20 : rowCheck mask [1,1,3,3,1,2,3,0,3,2] = true := by decide +kernel
theorem checked21 : rowCheck mask [2,2,0,2,0,3,2,3,1,1] = true := by decide +kernel
theorem checked22 : rowCheck mask [2,2,1,1,1,3,3,0,2,3] = true := by decide +kernel
theorem checked23 : rowCheck mask [2,2,1,2,1,3,2,3,0,0] = true := by decide +kernel
end Erdos831.Join
