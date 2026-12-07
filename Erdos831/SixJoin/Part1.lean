module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked8 : rowCheck mask [0,0,3,3,0,3,3,1,2,2] = true := by decide +kernel
theorem checked9 : rowCheck mask [0,0,3,3,1,1,3,1,1,2] = true := by decide +kernel
theorem checked10 : rowCheck mask [0,0,3,3,3,1,1,2,3,2] = true := by decide +kernel
theorem checked11 : rowCheck mask [1,1,2,2,0,0,2,0,0,3] = true := by decide +kernel
theorem checked12 : rowCheck mask [1,1,2,2,1,0,2,0,2,3] = true := by decide +kernel
theorem checked13 : rowCheck mask [1,1,2,2,1,0,2,0,3,3] = true := by decide +kernel
theorem checked14 : rowCheck mask [1,1,2,2,1,1,0,3,3,0] = true := by decide +kernel
theorem checked15 : rowCheck mask [1,1,2,2,1,1,3,0,0,3] = true := by decide +kernel
end Erdos831.Join
