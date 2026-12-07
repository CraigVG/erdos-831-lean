module

public import Erdos831.SixJoin.Data

@[expose] public section
namespace Erdos831.Join
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem checked40 : rowCheck mask [3,3,0,0,3,2,2,2,3,1] = true := by decide +kernel
theorem checked41 : rowCheck mask [3,3,2,2,0,1,0,1,3,0] = true := by decide +kernel
theorem checked42 : rowCheck mask [3,3,2,2,0,1,0,2,1,3] = true := by decide +kernel
theorem checked43 : rowCheck mask [3,3,2,2,1,1,2,1,1,0] = true := by decide +kernel
theorem checked44 : rowCheck mask [3,3,2,2,2,1,0,1,0,3] = true := by decide +kernel
theorem checked45 : rowCheck mask [3,3,2,2,3,1,2,1,0,0] = true := by decide +kernel
end Erdos831.Join
