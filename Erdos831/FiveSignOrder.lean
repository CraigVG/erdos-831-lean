module

public import Erdos831.BracketConstraints

public section
open scoped Classical
namespace Erdos831.RankedPlane.Frame
variable (F : Frame)

theorem ord0132 : F.o (some 0) (some 1) (some 3) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_last (some 0) (some 1) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0142 : F.o (some 0) (some 1) (some 4) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_last (some 0) (some 1) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0143 : F.o (some 0) (some 1) (some 4) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_last (some 0) (some 1) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0152 : F.o (some 0) (some 1) none (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_last (some 0) (some 1) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0153 : F.o (some 0) (some 1) none (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_last (some 0) (some 1) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0154 : F.o (some 0) (some 1) none (some 4) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0213 : F.o (some 0) (some 2) (some 1) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0214 : F.o (some 0) (some 2) (some 1) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0215 : F.o (some 0) (some 2) (some 1) none ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 0) (some 1) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0243 : F.o (some 0) (some 2) (some 4) (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 0) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0253 : F.o (some 0) (some 2) none (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 0) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0254 : F.o (some 0) (some 2) none (some 4) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0314 : F.o (some 0) (some 3) (some 1) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0315 : F.o (some 0) (some 3) (some 1) none ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 1) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0324 : F.o (some 0) (some 3) (some 2) (some 4) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0325 : F.o (some 0) (some 3) (some 2) none ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0354 : F.o (some 0) (some 3) none (some 4) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0415 : F.o (some 0) (some 4) (some 1) none ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0425 : F.o (some 0) (some 4) (some 2) none ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0435 : F.o (some 0) (some 4) (some 3) none ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1023 : F.o (some 1) (some 0) (some 2) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 1) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1024 : F.o (some 1) (some 0) (some 2) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 1) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1025 : F.o (some 1) (some 0) (some 2) none ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) (some 1) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1034 : F.o (some 1) (some 0) (some 3) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 1) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1035 : F.o (some 1) (some 0) (some 3) none ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 1) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1045 : F.o (some 1) (some 0) (some 4) none ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1243 : F.o (some 1) (some 2) (some 4) (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 1) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1253 : F.o (some 1) (some 2) none (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 1) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1254 : F.o (some 1) (some 2) none (some 4) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 1) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1324 : F.o (some 1) (some 3) (some 2) (some 4) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1325 : F.o (some 1) (some 3) (some 2) none ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1354 : F.o (some 1) (some 3) none (some 4) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 1) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1425 : F.o (some 1) (some 4) (some 2) none ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord1435 : F.o (some 1) (some 4) (some 3) none ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2034 : F.o (some 2) (some 0) (some 3) (some 4) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2035 : F.o (some 2) (some 0) (some 3) none ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2045 : F.o (some 2) (some 0) (some 4) none ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2134 : F.o (some 2) (some 1) (some 3) (some 4) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2135 : F.o (some 2) (some 1) (some 3) none ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2145 : F.o (some 2) (some 1) (some 4) none ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2354 : F.o (some 2) (some 3) none (some 4) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 2) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord2435 : F.o (some 2) (some 4) (some 3) none ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord3045 : F.o (some 3) (some 0) (some 4) none ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord3145 : F.o (some 3) (some 1) (some 4) none ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord3245 : F.o (some 3) (some 2) (some 4) none ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  exact step
theorem ord0231 : F.o (some 0) (some 2) (some 3) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_last (some 0) (some 2) (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0213
  tauto
theorem ord0241 : F.o (some 0) (some 2) (some 4) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_last (some 0) (some 2) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0214
  tauto
theorem ord0251 : F.o (some 0) (some 2) none (some 1) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_last (some 0) (some 2) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0215
  tauto
theorem ord0312 : F.o (some 0) (some 3) (some 1) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0132
  tauto
theorem ord0341 : F.o (some 0) (some 3) (some 4) (some 1) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_last (some 0) (some 3) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0314
  tauto
theorem ord0342 : F.o (some 0) (some 3) (some 4) (some 2) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 0) (some 3) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0324
  tauto
theorem ord0351 : F.o (some 0) (some 3) none (some 1) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_last (some 0) (some 3) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0315
  tauto
theorem ord0352 : F.o (some 0) (some 3) none (some 2) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 0) (some 3) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0325
  tauto
theorem ord0412 : F.o (some 0) (some 4) (some 1) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0142
  tauto
theorem ord0413 : F.o (some 0) (some 4) (some 1) (some 3) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 1) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0143
  tauto
theorem ord0423 : F.o (some 0) (some 4) (some 2) (some 3) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 2) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0243
  tauto
theorem ord0451 : F.o (some 0) (some 4) none (some 1) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0415
  tauto
theorem ord0452 : F.o (some 0) (some 4) none (some 2) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0425
  tauto
theorem ord0453 : F.o (some 0) (some 4) none (some 3) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 0) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0435
  tauto
theorem ord0512 : F.o (some 0) none (some 1) (some 2) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 0) (some 1) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0152
  tauto
theorem ord0513 : F.o (some 0) none (some 1) (some 3) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 1) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0153
  tauto
theorem ord0514 : F.o (some 0) none (some 1) (some 4) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 1) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0154
  tauto
theorem ord0523 : F.o (some 0) none (some 2) (some 3) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 2) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0253
  tauto
theorem ord0524 : F.o (some 0) none (some 2) (some 4) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 2) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0254
  tauto
theorem ord0534 : F.o (some 0) none (some 3) (some 4) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0354
  tauto
theorem ord1032 : F.o (some 1) (some 0) (some 3) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 1) (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0132
  tauto
theorem ord1042 : F.o (some 1) (some 0) (some 4) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 1) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0142
  tauto
theorem ord1043 : F.o (some 1) (some 0) (some 4) (some 3) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 1) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0143
  tauto
theorem ord1052 : F.o (some 1) (some 0) none (some 2) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) (some 1) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0152
  tauto
theorem ord1053 : F.o (some 1) (some 0) none (some 3) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 1) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0153
  tauto
theorem ord1054 : F.o (some 1) (some 0) none (some 4) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 1) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0154
  tauto
theorem ord1203 : F.o (some 1) (some 2) (some 0) (some 3) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1023
  tauto
theorem ord1204 : F.o (some 1) (some 2) (some 0) (some 4) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1024
  tauto
theorem ord1205 : F.o (some 1) (some 2) (some 0) none ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 1) (some 0) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1025
  tauto
theorem ord1304 : F.o (some 1) (some 3) (some 0) (some 4) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1034
  tauto
theorem ord1305 : F.o (some 1) (some 3) (some 0) none ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 0) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1035
  tauto
theorem ord1342 : F.o (some 1) (some 3) (some 4) (some 2) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 1) (some 3) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1324
  tauto
theorem ord1352 : F.o (some 1) (some 3) none (some 2) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 1) (some 3) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1325
  tauto
theorem ord1405 : F.o (some 1) (some 4) (some 0) none ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 0) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1045
  tauto
theorem ord1423 : F.o (some 1) (some 4) (some 2) (some 3) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 2) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1243
  tauto
theorem ord1452 : F.o (some 1) (some 4) none (some 2) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 1) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1425
  tauto
theorem ord1453 : F.o (some 1) (some 4) none (some 3) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 1) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1435
  tauto
theorem ord1523 : F.o (some 1) none (some 2) (some 3) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 2) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1253
  tauto
theorem ord1524 : F.o (some 1) none (some 2) (some 4) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 2) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1254
  tauto
theorem ord1534 : F.o (some 1) none (some 3) (some 4) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1354
  tauto
theorem ord2013 : F.o (some 2) (some 0) (some 1) (some 3) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 2) (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0213
  tauto
theorem ord2014 : F.o (some 2) (some 0) (some 1) (some 4) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 2) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0214
  tauto
theorem ord2015 : F.o (some 2) (some 0) (some 1) none ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) (some 2) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0215
  tauto
theorem ord2043 : F.o (some 2) (some 0) (some 4) (some 3) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 2) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0243
  tauto
theorem ord2053 : F.o (some 2) (some 0) none (some 3) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 2) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0253
  tauto
theorem ord2054 : F.o (some 2) (some 0) none (some 4) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 2) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0254
  tauto
theorem ord2143 : F.o (some 2) (some 1) (some 4) (some 3) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 2) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1243
  tauto
theorem ord2153 : F.o (some 2) (some 1) none (some 3) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 2) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1253
  tauto
theorem ord2154 : F.o (some 2) (some 1) none (some 4) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 2) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1254
  tauto
theorem ord2304 : F.o (some 2) (some 3) (some 0) (some 4) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 0) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2034
  tauto
theorem ord2305 : F.o (some 2) (some 3) (some 0) none ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 0) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2035
  tauto
theorem ord2314 : F.o (some 2) (some 3) (some 1) (some 4) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 1) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2134
  tauto
theorem ord2315 : F.o (some 2) (some 3) (some 1) none ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 1) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2135
  tauto
theorem ord2405 : F.o (some 2) (some 4) (some 0) none ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 0) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2045
  tauto
theorem ord2415 : F.o (some 2) (some 4) (some 1) none ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2145
  tauto
theorem ord2453 : F.o (some 2) (some 4) none (some 3) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 2) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2435
  tauto
theorem ord2534 : F.o (some 2) none (some 3) (some 4) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2354
  tauto
theorem ord3014 : F.o (some 3) (some 0) (some 1) (some 4) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 3) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0314
  tauto
theorem ord3015 : F.o (some 3) (some 0) (some 1) none ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 3) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0315
  tauto
theorem ord3024 : F.o (some 3) (some 0) (some 2) (some 4) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 3) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0324
  tauto
theorem ord3025 : F.o (some 3) (some 0) (some 2) none ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 3) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0325
  tauto
theorem ord3054 : F.o (some 3) (some 0) none (some 4) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0354
  tauto
theorem ord3124 : F.o (some 3) (some 1) (some 2) (some 4) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 3) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1324
  tauto
theorem ord3125 : F.o (some 3) (some 1) (some 2) none ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 3) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1325
  tauto
theorem ord3154 : F.o (some 3) (some 1) none (some 4) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1354
  tauto
theorem ord3254 : F.o (some 3) (some 2) none (some 4) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 3) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2354
  tauto
theorem ord3405 : F.o (some 3) (some 4) (some 0) none ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 0) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3045
  tauto
theorem ord3415 : F.o (some 3) (some 4) (some 1) none ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3145
  tauto
theorem ord3425 : F.o (some 3) (some 4) (some 2) none ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3245
  tauto
theorem ord4015 : F.o (some 4) (some 0) (some 1) none ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0415
  tauto
theorem ord4025 : F.o (some 4) (some 0) (some 2) none ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0425
  tauto
theorem ord4035 : F.o (some 4) (some 0) (some 3) none ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0435
  tauto
theorem ord4125 : F.o (some 4) (some 1) (some 2) none ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1425
  tauto
theorem ord4135 : F.o (some 4) (some 1) (some 3) none ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1435
  tauto
theorem ord4235 : F.o (some 4) (some 2) (some 3) none ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2435
  tauto
theorem ord0321 : F.o (some 0) (some 3) (some 2) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 0) (some 2) (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0231
  tauto
theorem ord0421 : F.o (some 0) (some 4) (some 2) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 2) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0241
  tauto
theorem ord0431 : F.o (some 0) (some 4) (some 3) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 3) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0341
  tauto
theorem ord0432 : F.o (some 0) (some 4) (some 3) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 0) (some 3) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0342
  tauto
theorem ord0521 : F.o (some 0) none (some 2) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 0) (some 2) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0251
  tauto
theorem ord0531 : F.o (some 0) none (some 3) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 3) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0351
  tauto
theorem ord0532 : F.o (some 0) none (some 3) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 0) (some 3) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0352
  tauto
theorem ord0541 : F.o (some 0) none (some 4) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0451
  tauto
theorem ord0542 : F.o (some 0) none (some 4) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0452
  tauto
theorem ord0543 : F.o (some 0) none (some 4) (some 3) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 0) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0453
  tauto
theorem ord1230 : F.o (some 1) (some 2) (some 3) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_last (some 1) (some 2) (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1203
  tauto
theorem ord1240 : F.o (some 1) (some 2) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_last (some 1) (some 2) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1204
  tauto
theorem ord1250 : F.o (some 1) (some 2) none (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_last (some 1) (some 2) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1205
  tauto
theorem ord1302 : F.o (some 1) (some 3) (some 0) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1032
  tauto
theorem ord1340 : F.o (some 1) (some 3) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_last (some 1) (some 3) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1304
  tauto
theorem ord1350 : F.o (some 1) (some 3) none (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_last (some 1) (some 3) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1305
  tauto
theorem ord1402 : F.o (some 1) (some 4) (some 0) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1042
  tauto
theorem ord1403 : F.o (some 1) (some 4) (some 0) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 0) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1043
  tauto
theorem ord1432 : F.o (some 1) (some 4) (some 3) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 3) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1342
  tauto
theorem ord1450 : F.o (some 1) (some 4) none (some 0) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_last (some 1) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1405
  tauto
theorem ord1502 : F.o (some 1) none (some 0) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 1) (some 0) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1052
  tauto
theorem ord1503 : F.o (some 1) none (some 0) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 0) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1053
  tauto
theorem ord1504 : F.o (some 1) none (some 0) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 0) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1054
  tauto
theorem ord1532 : F.o (some 1) none (some 3) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 3) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1352
  tauto
theorem ord1542 : F.o (some 1) none (some 4) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1452
  tauto
theorem ord1543 : F.o (some 1) none (some 4) (some 3) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1453
  tauto
theorem ord2031 : F.o (some 2) (some 0) (some 3) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 2) (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0231
  tauto
theorem ord2041 : F.o (some 2) (some 0) (some 4) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 2) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0241
  tauto
theorem ord2051 : F.o (some 2) (some 0) none (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) (some 2) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0251
  tauto
theorem ord2103 : F.o (some 2) (some 1) (some 0) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 1) (some 2) (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1203
  tauto
theorem ord2104 : F.o (some 2) (some 1) (some 0) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 1) (some 2) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1204
  tauto
theorem ord2105 : F.o (some 2) (some 1) (some 0) none ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 1) (some 2) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1205
  tauto
theorem ord2340 : F.o (some 2) (some 3) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 2) (some 3) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2304
  tauto
theorem ord2341 : F.o (some 2) (some 3) (some 4) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_last (some 2) (some 3) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2314
  tauto
theorem ord2350 : F.o (some 2) (some 3) none (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 2) (some 3) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2305
  tauto
theorem ord2351 : F.o (some 2) (some 3) none (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_last (some 2) (some 3) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2315
  tauto
theorem ord2403 : F.o (some 2) (some 4) (some 0) (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 0) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2043
  tauto
theorem ord2413 : F.o (some 2) (some 4) (some 1) (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 1) (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2143
  tauto
theorem ord2450 : F.o (some 2) (some 4) none (some 0) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 2) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2405
  tauto
theorem ord2451 : F.o (some 2) (some 4) none (some 1) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_last (some 2) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2415
  tauto
theorem ord2503 : F.o (some 2) none (some 0) (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 0) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2053
  tauto
theorem ord2504 : F.o (some 2) none (some 0) (some 4) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 0) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2054
  tauto
theorem ord2513 : F.o (some 2) none (some 1) (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 1) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2153
  tauto
theorem ord2514 : F.o (some 2) none (some 1) (some 4) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 1) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2154
  tauto
theorem ord2543 : F.o (some 2) none (some 4) (some 3) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2453
  tauto
theorem ord3012 : F.o (some 3) (some 0) (some 1) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 3) (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0312
  tauto
theorem ord3041 : F.o (some 3) (some 0) (some 4) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 3) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0341
  tauto
theorem ord3042 : F.o (some 3) (some 0) (some 4) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 3) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0342
  tauto
theorem ord3051 : F.o (some 3) (some 0) none (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 3) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0351
  tauto
theorem ord3052 : F.o (some 3) (some 0) none (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) (some 3) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0352
  tauto
theorem ord3104 : F.o (some 3) (some 1) (some 0) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 3) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1304
  tauto
theorem ord3105 : F.o (some 3) (some 1) (some 0) none ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 3) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1305
  tauto
theorem ord3142 : F.o (some 3) (some 1) (some 4) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 3) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1342
  tauto
theorem ord3152 : F.o (some 3) (some 1) none (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 3) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1352
  tauto
theorem ord3204 : F.o (some 3) (some 2) (some 0) (some 4) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 3) (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2304
  tauto
theorem ord3205 : F.o (some 3) (some 2) (some 0) none ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) (some 3) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2305
  tauto
theorem ord3214 : F.o (some 3) (some 2) (some 1) (some 4) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 3) (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2314
  tauto
theorem ord3215 : F.o (some 3) (some 2) (some 1) none ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) (some 3) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2315
  tauto
theorem ord3450 : F.o (some 3) (some 4) none (some 0) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 3) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3405
  tauto
theorem ord3451 : F.o (some 3) (some 4) none (some 1) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 3) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3415
  tauto
theorem ord3452 : F.o (some 3) (some 4) none (some 2) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_last (some 3) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3425
  tauto
theorem ord3504 : F.o (some 3) none (some 0) (some 4) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 0) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3054
  tauto
theorem ord3514 : F.o (some 3) none (some 1) (some 4) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 1) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3154
  tauto
theorem ord3524 : F.o (some 3) none (some 2) (some 4) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 2) none (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3254
  tauto
theorem ord4012 : F.o (some 4) (some 0) (some 1) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0412
  tauto
theorem ord4013 : F.o (some 4) (some 0) (some 1) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0413
  tauto
theorem ord4023 : F.o (some 4) (some 0) (some 2) (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0423
  tauto
theorem ord4051 : F.o (some 4) (some 0) none (some 1) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0451
  tauto
theorem ord4052 : F.o (some 4) (some 0) none (some 2) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0452
  tauto
theorem ord4053 : F.o (some 4) (some 0) none (some 3) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0453
  tauto
theorem ord4105 : F.o (some 4) (some 1) (some 0) none ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1405
  tauto
theorem ord4123 : F.o (some 4) (some 1) (some 2) (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1423
  tauto
theorem ord4152 : F.o (some 4) (some 1) none (some 2) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1452
  tauto
theorem ord4153 : F.o (some 4) (some 1) none (some 3) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1453
  tauto
theorem ord4205 : F.o (some 4) (some 2) (some 0) none ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2405
  tauto
theorem ord4215 : F.o (some 4) (some 2) (some 1) none ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2415
  tauto
theorem ord4253 : F.o (some 4) (some 2) none (some 3) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2453
  tauto
theorem ord4305 : F.o (some 4) (some 3) (some 0) none ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) (some 0) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3405
  tauto
theorem ord4315 : F.o (some 4) (some 3) (some 1) none ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) (some 1) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3415
  tauto
theorem ord4325 : F.o (some 4) (some 3) (some 2) none ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3425
  tauto
theorem ord5012 : F.o none (some 0) (some 1) (some 2) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) none (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0512
  tauto
theorem ord5013 : F.o none (some 0) (some 1) (some 3) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) none (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0513
  tauto
theorem ord5014 : F.o none (some 0) (some 1) (some 4) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0514
  tauto
theorem ord5023 : F.o none (some 0) (some 2) (some 3) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) none (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0523
  tauto
theorem ord5024 : F.o none (some 0) (some 2) (some 4) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0524
  tauto
theorem ord5034 : F.o none (some 0) (some 3) (some 4) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0534
  tauto
theorem ord5123 : F.o none (some 1) (some 2) (some 3) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) none (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1523
  tauto
theorem ord5124 : F.o none (some 1) (some 2) (some 4) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1524
  tauto
theorem ord5134 : F.o none (some 1) (some 3) (some 4) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1534
  tauto
theorem ord5234 : F.o none (some 2) (some 3) (some 4) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2534
  tauto
theorem ord1320 : F.o (some 1) (some 3) (some 2) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 1) (some 2) (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1230
  tauto
theorem ord1420 : F.o (some 1) (some 4) (some 2) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 2) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1240
  tauto
theorem ord1430 : F.o (some 1) (some 4) (some 3) (some 0) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 1) (some 3) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1340
  tauto
theorem ord1520 : F.o (some 1) none (some 2) (some 0) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 1) (some 2) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1250
  tauto
theorem ord1530 : F.o (some 1) none (some 3) (some 0) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 1) (some 3) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1350
  tauto
theorem ord1540 : F.o (some 1) none (some 4) (some 0) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 1) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1450
  tauto
theorem ord2130 : F.o (some 2) (some 1) (some 3) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 1) (some 2) (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1230
  tauto
theorem ord2140 : F.o (some 2) (some 1) (some 4) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 1) (some 2) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1240
  tauto
theorem ord2150 : F.o (some 2) (some 1) none (some 0) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 1) (some 2) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1250
  tauto
theorem ord2301 : F.o (some 2) (some 3) (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 2) (some 0) (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2031
  tauto
theorem ord2401 : F.o (some 2) (some 4) (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 0) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2041
  tauto
theorem ord2430 : F.o (some 2) (some 4) (some 3) (some 0) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 3) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2340
  tauto
theorem ord2431 : F.o (some 2) (some 4) (some 3) (some 1) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 3) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2341
  tauto
theorem ord2501 : F.o (some 2) none (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 2) (some 0) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2051
  tauto
theorem ord2530 : F.o (some 2) none (some 3) (some 0) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 3) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2350
  tauto
theorem ord2531 : F.o (some 2) none (some 3) (some 1) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 2) (some 3) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2351
  tauto
theorem ord2540 : F.o (some 2) none (some 4) (some 0) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2450
  tauto
theorem ord2541 : F.o (some 2) none (some 4) (some 1) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 2) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2451
  tauto
theorem ord3021 : F.o (some 3) (some 0) (some 2) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 0) (some 3) (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0321
  tauto
theorem ord3102 : F.o (some 3) (some 1) (some 0) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 1) (some 3) (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1302
  tauto
theorem ord3140 : F.o (some 3) (some 1) (some 4) (some 0) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 3) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1340
  tauto
theorem ord3150 : F.o (some 3) (some 1) none (some 0) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 1) (some 3) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1350
  tauto
theorem ord3240 : F.o (some 3) (some 2) (some 4) (some 0) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 3) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2340
  tauto
theorem ord3241 : F.o (some 3) (some 2) (some 4) (some 1) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 3) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2341
  tauto
theorem ord3250 : F.o (some 3) (some 2) none (some 0) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) (some 3) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2350
  tauto
theorem ord3251 : F.o (some 3) (some 2) none (some 1) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) (some 3) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2351
  tauto
theorem ord3401 : F.o (some 3) (some 4) (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 0) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3041
  tauto
theorem ord3402 : F.o (some 3) (some 4) (some 0) (some 2) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 0) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3042
  tauto
theorem ord3412 : F.o (some 3) (some 4) (some 1) (some 2) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 1) (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3142
  tauto
theorem ord3501 : F.o (some 3) none (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 0) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3051
  tauto
theorem ord3502 : F.o (some 3) none (some 0) (some 2) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 0) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3052
  tauto
theorem ord3512 : F.o (some 3) none (some 1) (some 2) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 1) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3152
  tauto
theorem ord3540 : F.o (some 3) none (some 4) (some 0) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3450
  tauto
theorem ord3541 : F.o (some 3) none (some 4) (some 1) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3451
  tauto
theorem ord3542 : F.o (some 3) none (some 4) (some 2) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 3) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3452
  tauto
theorem ord4021 : F.o (some 4) (some 0) (some 2) (some 1) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0421
  tauto
theorem ord4031 : F.o (some 4) (some 0) (some 3) (some 1) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0431
  tauto
theorem ord4032 : F.o (some 4) (some 0) (some 3) (some 2) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 0) (some 4) (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0432
  tauto
theorem ord4102 : F.o (some 4) (some 1) (some 0) (some 2) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1402
  tauto
theorem ord4103 : F.o (some 4) (some 1) (some 0) (some 3) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1403
  tauto
theorem ord4132 : F.o (some 4) (some 1) (some 3) (some 2) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1432
  tauto
theorem ord4150 : F.o (some 4) (some 1) none (some 0) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 1) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1450
  tauto
theorem ord4203 : F.o (some 4) (some 2) (some 0) (some 3) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2403
  tauto
theorem ord4213 : F.o (some 4) (some 2) (some 1) (some 3) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2413
  tauto
theorem ord4250 : F.o (some 4) (some 2) none (some 0) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2450
  tauto
theorem ord4251 : F.o (some 4) (some 2) none (some 1) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2451
  tauto
theorem ord4350 : F.o (some 4) (some 3) none (some 0) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3450
  tauto
theorem ord4351 : F.o (some 4) (some 3) none (some 1) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3451
  tauto
theorem ord4352 : F.o (some 4) (some 3) none (some 2) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) (some 4) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3452
  tauto
theorem ord4501 : F.o (some 4) none (some 0) (some 1) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 0) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4051
  tauto
theorem ord4502 : F.o (some 4) none (some 0) (some 2) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 0) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4052
  tauto
theorem ord4503 : F.o (some 4) none (some 0) (some 3) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 0) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4053
  tauto
theorem ord4512 : F.o (some 4) none (some 1) (some 2) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 1) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4152
  tauto
theorem ord4513 : F.o (some 4) none (some 1) (some 3) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 1) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4153
  tauto
theorem ord4523 : F.o (some 4) none (some 2) (some 3) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 2) none (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4253
  tauto
theorem ord5021 : F.o none (some 0) (some 2) (some 1) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 0) none (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0521
  tauto
theorem ord5031 : F.o none (some 0) (some 3) (some 1) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 0) none (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0531
  tauto
theorem ord5032 : F.o none (some 0) (some 3) (some 2) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 0) none (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0532
  tauto
theorem ord5041 : F.o none (some 0) (some 4) (some 1) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0541
  tauto
theorem ord5042 : F.o none (some 0) (some 4) (some 2) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0542
  tauto
theorem ord5043 : F.o none (some 0) (some 4) (some 3) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 0) none (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord0543
  tauto
theorem ord5102 : F.o none (some 1) (some 0) (some 2) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 1) none (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1502
  tauto
theorem ord5103 : F.o none (some 1) (some 0) (some 3) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 1) none (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1503
  tauto
theorem ord5104 : F.o none (some 1) (some 0) (some 4) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1504
  tauto
theorem ord5132 : F.o none (some 1) (some 3) (some 2) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 1) none (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1532
  tauto
theorem ord5142 : F.o none (some 1) (some 4) (some 2) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1542
  tauto
theorem ord5143 : F.o none (some 1) (some 4) (some 3) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1543
  tauto
theorem ord5203 : F.o none (some 2) (some 0) (some 3) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) none (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2503
  tauto
theorem ord5204 : F.o none (some 2) (some 0) (some 4) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2504
  tauto
theorem ord5213 : F.o none (some 2) (some 1) (some 3) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) none (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2513
  tauto
theorem ord5214 : F.o none (some 2) (some 1) (some 4) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2514
  tauto
theorem ord5243 : F.o none (some 2) (some 4) (some 3) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 4) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2543
  tauto
theorem ord5304 : F.o none (some 3) (some 0) (some 4) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 0) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3504
  tauto
theorem ord5314 : F.o none (some 3) (some 1) (some 4) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 1) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3514
  tauto
theorem ord5324 : F.o none (some 3) (some 2) (some 4) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3524
  tauto
theorem ord2310 : F.o (some 2) (some 3) (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_middle (some 2) (some 1) (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2130
  tauto
theorem ord2410 : F.o (some 2) (some 4) (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_middle (some 2) (some 1) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2140
  tauto
theorem ord2510 : F.o (some 2) none (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_middle (some 2) (some 1) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2150
  tauto
theorem ord3120 : F.o (some 3) (some 1) (some 2) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 1) (some 3) (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1320
  tauto
theorem ord3201 : F.o (some 3) (some 2) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 2) (some 3) (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2301
  tauto
theorem ord3410 : F.o (some 3) (some 4) (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 1) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3140
  tauto
theorem ord3420 : F.o (some 3) (some 4) (some 2) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 2) (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3240
  tauto
theorem ord3421 : F.o (some 3) (some 4) (some 2) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_middle (some 3) (some 2) (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3241
  tauto
theorem ord3510 : F.o (some 3) none (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 1) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3150
  tauto
theorem ord3520 : F.o (some 3) none (some 2) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 2) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3250
  tauto
theorem ord3521 : F.o (some 3) none (some 2) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_middle (some 3) (some 2) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3251
  tauto
theorem ord4120 : F.o (some 4) (some 1) (some 2) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1420
  tauto
theorem ord4130 : F.o (some 4) (some 1) (some 3) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 1) (some 4) (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1430
  tauto
theorem ord4201 : F.o (some 4) (some 2) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2401
  tauto
theorem ord4230 : F.o (some 4) (some 2) (some 3) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2430
  tauto
theorem ord4231 : F.o (some 4) (some 2) (some 3) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2431
  tauto
theorem ord4301 : F.o (some 4) (some 3) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3401
  tauto
theorem ord4302 : F.o (some 4) (some 3) (some 0) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3402
  tauto
theorem ord4312 : F.o (some 4) (some 3) (some 1) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3412
  tauto
theorem ord4510 : F.o (some 4) none (some 1) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 1) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4150
  tauto
theorem ord4520 : F.o (some 4) none (some 2) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 2) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4250
  tauto
theorem ord4521 : F.o (some 4) none (some 2) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 2) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4251
  tauto
theorem ord4530 : F.o (some 4) none (some 3) (some 0) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 3) none (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4350
  tauto
theorem ord4531 : F.o (some 4) none (some 3) (some 1) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 3) none (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4351
  tauto
theorem ord4532 : F.o (some 4) none (some 3) (some 2) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_middle (some 4) (some 3) none (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4352
  tauto
theorem ord5120 : F.o none (some 1) (some 2) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 1) none (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1520
  tauto
theorem ord5130 : F.o none (some 1) (some 3) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 1) none (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1530
  tauto
theorem ord5140 : F.o none (some 1) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 1) none (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord1540
  tauto
theorem ord5201 : F.o none (some 2) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 2) none (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2501
  tauto
theorem ord5230 : F.o none (some 2) (some 3) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) none (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2530
  tauto
theorem ord5231 : F.o none (some 2) (some 3) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 2) none (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2531
  tauto
theorem ord5240 : F.o none (some 2) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2540
  tauto
theorem ord5241 : F.o none (some 2) (some 4) (some 1) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 2) none (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2541
  tauto
theorem ord5301 : F.o none (some 3) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3501
  tauto
theorem ord5302 : F.o none (some 3) (some 0) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3502
  tauto
theorem ord5312 : F.o none (some 3) (some 1) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3512
  tauto
theorem ord5340 : F.o none (some 3) (some 4) (some 0) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 4) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3540
  tauto
theorem ord5341 : F.o none (some 3) (some 4) (some 1) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 4) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3541
  tauto
theorem ord5342 : F.o none (some 3) (some 4) (some 2) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 3) none (some 4) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3542
  tauto
theorem ord5401 : F.o none (some 4) (some 0) (some 1) ↔ ¬ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 0) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4501
  tauto
theorem ord5402 : F.o none (some 4) (some 0) (some 2) ↔ ¬ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 0) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4502
  tauto
theorem ord5403 : F.o none (some 4) (some 0) (some 3) ↔ ¬ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 0) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4503
  tauto
theorem ord5412 : F.o none (some 4) (some 1) (some 2) ↔ ¬ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 1) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4512
  tauto
theorem ord5413 : F.o none (some 4) (some 1) (some 3) ↔ ¬ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 1) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4513
  tauto
theorem ord5423 : F.o none (some 4) (some 2) (some 3) ↔ ¬ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4523
  tauto
theorem ord3210 : F.o (some 3) (some 2) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 3) := by
  have step := F.o_swap_first (some 2) (some 3) (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2310
  tauto
theorem ord4210 : F.o (some 4) (some 2) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 2) (some 4) := by
  have step := F.o_swap_first (some 2) (some 4) (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2410
  tauto
theorem ord4310 : F.o (some 4) (some 3) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3410
  tauto
theorem ord4320 : F.o (some 4) (some 3) (some 2) (some 0) ↔ F.o (some 0) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3420
  tauto
theorem ord4321 : F.o (some 4) (some 3) (some 2) (some 1) ↔ F.o (some 1) (some 2) (some 3) (some 4) := by
  have step := F.o_swap_first (some 3) (some 4) (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3421
  tauto
theorem ord5210 : F.o none (some 2) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 2) none := by
  have step := F.o_swap_first (some 2) none (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord2510
  tauto
theorem ord5310 : F.o none (some 3) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3510
  tauto
theorem ord5320 : F.o none (some 3) (some 2) (some 0) ↔ F.o (some 0) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3520
  tauto
theorem ord5321 : F.o none (some 3) (some 2) (some 1) ↔ F.o (some 1) (some 2) (some 3) none := by
  have step := F.o_swap_first (some 3) none (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord3521
  tauto
theorem ord5410 : F.o none (some 4) (some 1) (some 0) ↔ F.o (some 0) (some 1) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 1) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4510
  tauto
theorem ord5420 : F.o none (some 4) (some 2) (some 0) ↔ F.o (some 0) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 2) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4520
  tauto
theorem ord5421 : F.o none (some 4) (some 2) (some 1) ↔ F.o (some 1) (some 2) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 2) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4521
  tauto
theorem ord5430 : F.o none (some 4) (some 3) (some 0) ↔ F.o (some 0) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 3) (some 0) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4530
  tauto
theorem ord5431 : F.o none (some 4) (some 3) (some 1) ↔ F.o (some 1) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 3) (some 1) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4531
  tauto
theorem ord5432 : F.o none (some 4) (some 3) (some 2) ↔ F.o (some 2) (some 3) (some 4) none := by
  have step := F.o_swap_first (some 4) none (some 3) (some 2) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  have prior := F.ord4532
  tauto
theorem circuit01234_0 : ((¬ F.o (some 0) (some 2) (some 3) (some 4)) ∨ (F.o (some 0) (some 1) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 1) (some 2) (some 4)) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (¬ F.o (some 0) (some 2) (some 3) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 0) (some 1) (some 2) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit01234_1 : ((F.o (some 1) (some 2) (some 3) (some 4)) ∨ (F.o (some 0) (some 1) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 1) (some 2) (some 4)) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 1) (some 0) (some 2) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1034, F.ord1024, F.ord1023, not_not] at H
  tauto
theorem circuit01234_2 : ((F.o (some 1) (some 2) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 2) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 1) (some 2) (some 4)) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 2) (some 0) (some 1) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2134, F.ord2034, F.ord2014, F.ord2013, not_not] at H
  tauto
theorem circuit01234_3 : ((F.o (some 1) (some 2) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 2) (some 3) (some 4)) ∨ (F.o (some 0) (some 1) (some 3) (some 4)) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 3) (some 0) (some 1) (some 2) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3124, F.ord3024, F.ord3014, F.ord3012, not_not] at H
  tauto
theorem circuit01234_4 : ((F.o (some 1) (some 2) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 2) (some 3) (some 4)) ∨ (F.o (some 0) (some 1) (some 3) (some 4)) ∨ (¬ F.o (some 0) (some 1) (some 2) (some 4))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) (some 4))) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4))) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) (some 4)))) := by
  have H := F.circuit (some 4) (some 0) (some 1) (some 2) (some 3) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4123, F.ord4023, F.ord4013, F.ord4012, not_not] at H
  tauto
theorem circuit01235_0 : ((¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 0) (some 1) (some 2) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit01235_1 : ((F.o (some 1) (some 2) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 1) (some 0) (some 2) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1035, F.ord1025, F.ord1023, not_not] at H
  tauto
theorem circuit01235_2 : ((F.o (some 1) (some 2) (some 3) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 2) (some 0) (some 1) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2135, F.ord2035, F.ord2015, F.ord2013, not_not] at H
  tauto
theorem circuit01235_3 : ((F.o (some 1) (some 2) (some 3) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) none) ∨ (F.o (some 0) (some 1) (some 2) (some 3))) ∧ ((¬ (F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 3)))) := by
  have H := F.circuit (some 3) (some 0) (some 1) (some 2) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3125, F.ord3025, F.ord3015, F.ord3012, not_not] at H
  tauto
theorem circuit01235_4 : ((F.o (some 1) (some 2) (some 3) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none)) ∧ ((¬ (F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none))) := by
  have H := F.circuit none (some 0) (some 1) (some 2) (some 3) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord5123, F.ord5023, F.ord5013, F.ord5012, not_not] at H
  tauto
theorem circuit01245_0 : ((¬ F.o (some 0) (some 2) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 4))) ∧ ((¬ (¬ F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 4)))) := by
  have H := F.circuit (some 0) (some 1) (some 2) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit01245_1 : ((F.o (some 1) (some 2) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 4))) ∧ ((¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 4)))) := by
  have H := F.circuit (some 1) (some 0) (some 2) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1045, F.ord1025, F.ord1024, not_not] at H
  tauto
theorem circuit01245_2 : ((F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none) ∨ (F.o (some 0) (some 1) (some 2) (some 4))) ∧ ((¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 4)))) := by
  have H := F.circuit (some 2) (some 0) (some 1) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2145, F.ord2045, F.ord2015, F.ord2014, not_not] at H
  tauto
theorem circuit01245_3 : ((F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (F.o (some 0) (some 1) (some 2) (some 4))) ∧ ((¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 2) (some 4)))) := by
  have H := F.circuit (some 4) (some 0) (some 1) (some 2) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4125, F.ord4025, F.ord4015, F.ord4012, not_not] at H
  tauto
theorem circuit01245_4 : ((F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 2) none)) ∧ ((¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 2) none))) := by
  have H := F.circuit none (some 0) (some 1) (some 2) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord5124, F.ord5024, F.ord5014, F.ord5012, not_not] at H
  tauto
theorem circuit01345_0 : ((¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) (some 4))) ∧ ((¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4)))) := by
  have H := F.circuit (some 0) (some 1) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit01345_1 : ((F.o (some 1) (some 3) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) (some 4))) ∧ ((¬ (F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4)))) := by
  have H := F.circuit (some 1) (some 0) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1045, F.ord1035, F.ord1034, not_not] at H
  tauto
theorem circuit01345_2 : ((F.o (some 1) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 3) none) ∨ (F.o (some 0) (some 1) (some 3) (some 4))) ∧ ((¬ (F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 3) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4)))) := by
  have H := F.circuit (some 3) (some 0) (some 1) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3145, F.ord3045, F.ord3015, F.ord3014, not_not] at H
  tauto
theorem circuit01345_3 : ((F.o (some 1) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (F.o (some 0) (some 1) (some 3) (some 4))) ∧ ((¬ (F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 3) (some 4)))) := by
  have H := F.circuit (some 4) (some 0) (some 1) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4135, F.ord4035, F.ord4015, F.ord4013, not_not] at H
  tauto
theorem circuit01345_4 : ((F.o (some 1) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 1) (some 4) none) ∨ (¬ F.o (some 0) (some 1) (some 3) none)) ∧ ((¬ (F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 1) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 1) (some 3) none))) := by
  have H := F.circuit none (some 0) (some 1) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord5134, F.ord5034, F.ord5014, F.ord5013, not_not] at H
  tauto
theorem circuit02345_0 : ((¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 2) (some 3) (some 4))) ∧ ((¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 0) (some 2) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit02345_1 : ((F.o (some 2) (some 3) (some 4) none) ∨ (F.o (some 0) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 2) (some 0) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2045, F.ord2035, F.ord2034, not_not] at H
  tauto
theorem circuit02345_2 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none) ∨ (F.o (some 0) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none)) ∨ (¬ (F.o (some 0) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 3) (some 0) (some 2) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3245, F.ord3045, F.ord3025, F.ord3024, not_not] at H
  tauto
theorem circuit02345_3 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 2) (some 4) none) ∨ (F.o (some 0) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (F.o (some 0) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 4) (some 0) (some 2) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4235, F.ord4035, F.ord4025, F.ord4023, not_not] at H
  tauto
theorem circuit02345_4 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 0) (some 3) (some 4) none) ∨ (F.o (some 0) (some 2) (some 4) none) ∨ (¬ F.o (some 0) (some 2) (some 3) none)) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 3) (some 4) none)) ∨ (¬ (F.o (some 0) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 0) (some 2) (some 3) none))) := by
  have H := F.circuit none (some 0) (some 2) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord5234, F.ord5034, F.ord5024, F.ord5023, not_not] at H
  tauto
theorem circuit12345_0 : ((¬ F.o (some 1) (some 3) (some 4) none) ∨ (F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 1) (some 2) (some 3) none) ∨ (F.o (some 1) (some 2) (some 3) (some 4))) ∧ ((¬ (¬ F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (F.o (some 1) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 1) (some 2) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem circuit12345_1 : ((F.o (some 2) (some 3) (some 4) none) ∨ (F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 1) (some 2) (some 3) none) ∨ (F.o (some 1) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (F.o (some 1) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 2) (some 1) (some 3) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2145, F.ord2135, F.ord2134, not_not] at H
  tauto
theorem circuit12345_2 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 1) (some 3) (some 4) none) ∨ (¬ F.o (some 1) (some 2) (some 3) none) ∨ (F.o (some 1) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 2) (some 3) none)) ∨ (¬ (F.o (some 1) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 3) (some 1) (some 2) (some 4) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3245, F.ord3145, F.ord3125, F.ord3124, not_not] at H
  tauto
theorem circuit12345_3 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 1) (some 3) (some 4) none) ∨ (F.o (some 1) (some 2) (some 4) none) ∨ (F.o (some 1) (some 2) (some 3) (some 4))) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (F.o (some 1) (some 2) (some 3) (some 4)))) := by
  have H := F.circuit (some 4) (some 1) (some 2) (some 3) none (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4235, F.ord4135, F.ord4125, F.ord4123, not_not] at H
  tauto
theorem circuit12345_4 : ((F.o (some 2) (some 3) (some 4) none) ∨ (¬ F.o (some 1) (some 3) (some 4) none) ∨ (F.o (some 1) (some 2) (some 4) none) ∨ (¬ F.o (some 1) (some 2) (some 3) none)) ∧ ((¬ (F.o (some 2) (some 3) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 3) (some 4) none)) ∨ (¬ (F.o (some 1) (some 2) (some 4) none)) ∨ (¬ (¬ F.o (some 1) (some 2) (some 3) none))) := by
  have H := F.circuit none (some 1) (some 2) (some 3) (some 4) (by decide) (by decide) (by decide) (by decide)  (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord5234, F.ord5134, F.ord5124, F.ord5123, not_not] at H
  tauto
theorem gp01 : ((((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 1) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 0) (some 1) (some 3) none))) ∨ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 1) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 1) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 0) (some 1) (some 3) none)))) ∨ (¬ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 1) (some 3) (some 4)))))) := by
  have H := F.gp (some 0) (some 1) (some 2) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  tauto
theorem gp02 : ((((¬ F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 2) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 0) (some 2) (some 3) none))) ∨ (((¬ F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 2) (some 3) (some 4))))) ∧ ((¬ (((¬ F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 2) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 0) (some 2) (some 3) none)))) ∨ (¬ (((¬ F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 0) (some 2) (some 1) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord0213, F.ord0214, F.ord0215, not_not] at H
  tauto
theorem gp03 : ((((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 3) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 0) (some 2) (some 3) none))) ∨ (((¬ F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 0) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 0) (some 3) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 0) (some 2) (some 3) none)))) ∨ (¬ (((¬ F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 0) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 0) (some 3) (some 1) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord0312, F.ord0314, F.ord0325, F.ord0315, F.ord0324, not_not] at H
  tauto
theorem gp04 : ((((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 0) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 0) (some 2) (some 4) none))) ∨ (((¬ F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 0) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 0) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 0) (some 2) (some 4) none)))) ∨ (¬ (((¬ F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 0) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 0) (some 4) (some 1) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord0412, F.ord0435, F.ord0413, F.ord0425, F.ord0415, F.ord0423, not_not] at H
  tauto
theorem gp05 : ((((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 1) (some 3) none) ↔ (F.o (some 0) (some 2) (some 4) none))) ∨ (((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 0) (some 2) (some 3) none)))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 0) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 1) (some 3) none) ↔ (F.o (some 0) (some 2) (some 4) none)))) ∨ (¬ (((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 0) (some 2) (some 3) none))))) := by
  have H := F.gp (some 0) none (some 1) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord0512, F.ord0534, F.ord0513, F.ord0524, F.ord0514, F.ord0523, not_not] at H
  tauto
theorem gp12 : ((((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 1) (some 2) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 1) (some 2) (some 3) none))) ∨ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 1) (some 2) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (F.o (some 1) (some 2) (some 3) none)))) ∨ (¬ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 1) (some 2) (some 0) (some 3) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1203, F.ord1204, F.ord1205, not_not] at H
  tauto
theorem gp13 : ((((¬ F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 1) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 1) (some 2) (some 3) none))) ∨ (((F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((¬ F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 1) (some 2) (some 3) none)))) ∨ (¬ (((F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 1) (some 3) (some 0) (some 2) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1302, F.ord1304, F.ord1325, F.ord1305, F.ord1324, not_not] at H
  tauto
theorem gp14 : ((((¬ F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 1) (some 3) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 1) (some 2) (some 4) none))) ∨ (((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((¬ F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 1) (some 3) (some 4)) ↔ (¬ F.o (some 1) (some 2) (some 4) none)))) ∨ (¬ (((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 1) (some 4) (some 0) (some 2) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1402, F.ord1435, F.ord1403, F.ord1425, F.ord1405, F.ord1423, not_not] at H
  tauto
theorem gp15 : ((((¬ F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 1) (some 3) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 1) (some 3) none) ↔ (F.o (some 1) (some 2) (some 4) none))) ∨ (((¬ F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) none)))) ∧ ((¬ (((¬ F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 1) (some 3) none) ↔ (F.o (some 1) (some 2) (some 4) none)))) ∨ (¬ (((¬ F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) none))))) := by
  have H := F.gp (some 1) none (some 0) (some 2) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord1502, F.ord1534, F.ord1503, F.ord1524, F.ord1504, F.ord1523, not_not] at H
  tauto
theorem gp23 : ((((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 2) (some 3) none))) ∨ (((F.o (some 0) (some 2) (some 3) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 3)) ↔ (F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 2) (some 3) none)))) ∨ (¬ (((F.o (some 0) (some 2) (some 3) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 2) (some 3) (some 0) (some 1) (some 4) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2301, F.ord2304, F.ord2315, F.ord2305, F.ord2314, not_not] at H
  tauto
theorem gp24 : ((((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 2) (some 4) none))) ∨ (((F.o (some 0) (some 2) (some 4) none) ↔ (¬ F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) (some 4)) ↔ (¬ F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 2) (some 4) none)))) ∨ (¬ (((F.o (some 0) (some 2) (some 4) none) ↔ (¬ F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 2) (some 4) (some 0) (some 1) (some 3) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2401, F.ord2435, F.ord2403, F.ord2415, F.ord2405, F.ord2413, not_not] at H
  tauto
theorem gp25 : ((((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((¬ F.o (some 0) (some 2) (some 3) none) ↔ (¬ F.o (some 1) (some 2) (some 4) none))) ∨ (((¬ F.o (some 0) (some 2) (some 4) none) ↔ (¬ F.o (some 1) (some 2) (some 3) none)))) ∧ ((¬ (((F.o (some 0) (some 1) (some 2) none) ↔ (F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((¬ F.o (some 0) (some 2) (some 3) none) ↔ (¬ F.o (some 1) (some 2) (some 4) none)))) ∨ (¬ (((¬ F.o (some 0) (some 2) (some 4) none) ↔ (¬ F.o (some 1) (some 2) (some 3) none))))) := by
  have H := F.gp (some 2) none (some 0) (some 1) (some 3) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord2501, F.ord2534, F.ord2503, F.ord2514, F.ord2504, F.ord2513, not_not] at H
  tauto
theorem gp34 : ((((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 3) (some 4) none))) ∨ (((F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4))))) ∧ ((¬ (((F.o (some 0) (some 1) (some 3) (some 4)) ↔ (F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 2) (some 3) (some 4)) ↔ (F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (((F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) (some 4)))))) := by
  have H := F.gp (some 3) (some 4) (some 0) (some 1) (some 2) none (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3401, F.ord3425, F.ord3402, F.ord3415, F.ord3405, F.ord3412, not_not] at H
  tauto
theorem gp35 : ((((F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 2) (some 3) none) ↔ (¬ F.o (some 1) (some 3) (some 4) none))) ∨ (((¬ F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) none)))) ∧ ((¬ (((F.o (some 0) (some 1) (some 3) none) ↔ (¬ F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 2) (some 3) none) ↔ (¬ F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (((¬ F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 3) none))))) := by
  have H := F.gp (some 3) none (some 0) (some 1) (some 2) (some 4) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord3501, F.ord3524, F.ord3502, F.ord3514, F.ord3504, F.ord3512, not_not] at H
  tauto
theorem gp45 : ((((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 2) (some 3) (some 4) none))) ∨ (¬ ((F.o (some 0) (some 2) (some 4) none) ↔ (F.o (some 1) (some 3) (some 4) none))) ∨ (((F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 4) none)))) ∧ ((¬ (((F.o (some 0) (some 1) (some 4) none) ↔ (F.o (some 2) (some 3) (some 4) none)))) ∨ (¬ (¬ ((F.o (some 0) (some 2) (some 4) none) ↔ (F.o (some 1) (some 3) (some 4) none)))) ∨ (¬ (((F.o (some 0) (some 3) (some 4) none) ↔ (F.o (some 1) (some 2) (some 4) none))))) := by
  have H := F.gp (some 4) none (some 0) (some 1) (some 2) (some 3) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ) (F.raw_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  simp only [F.ord4501, F.ord4523, F.ord4502, F.ord4513, F.ord4503, F.ord4512, not_not] at H
  tauto
end Erdos831.RankedPlane.Frame
