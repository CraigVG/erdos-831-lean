module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked0 : rowCheck mask [0,0,1,0,1,2,0,2,3,3] = true := by decide +kernel
theorem checked1 : rowCheck mask [0,0,1,1,0,3,1,3,2,2] = true := by decide +kernel
theorem checked2 : rowCheck mask [0,0,1,1,2,2,1,2,2,3] = true := by decide +kernel
theorem checked3 : rowCheck mask [0,0,1,1,2,3,2,3,0,2] = true := by decide +kernel
theorem checked4 : rowCheck mask [0,0,2,2,0,3,3,1,3,2] = true := by decide +kernel
theorem checked5 : rowCheck mask [0,0,3,0,3,2,0,2,1,1] = true := by decide +kernel
theorem checked6 : rowCheck mask [0,0,3,3,0,0,1,2,2,1] = true := by decide +kernel
theorem checked7 : rowCheck mask [0,0,3,3,0,0,2,1,1,2] = true := by decide +kernel
end Erdos831.Join
