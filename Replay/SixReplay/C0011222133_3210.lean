module

public import Smt
public import Smt.Real
public import Erdos831.RankWords
public import Erdos831.FiveSignOrder

public section
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Erdos831.RankedPlane

theorem eliminate_0011222133_3210 (F : Frame)
    (h012 : F.Hits 0 1 2 3)
    (h013 : F.Hits 0 1 3 3)
    (h014 : F.Hits 0 1 4 2)
    (h023 : F.Hits 0 2 3 2)
    (h024 : F.Hits 0 2 4 1)
    (h034 : F.Hits 0 3 4 1)
    (h123 : F.Hits 1 2 3 1)
    (h124 : F.Hits 1 2 4 2)
    (h134 : F.Hits 1 3 4 0)
    (h234 : F.Hits 2 3 4 0)
    (exclude : ∀
      (v_o0123 v_o0124 v_o0125 v_o0134 v_o0135 v_o0145 v_o0234 v_o0235 v_o0245 v_o0345 v_o1234 v_o1235 v_o1245 v_o1345 v_o2345 : Prop)
      (v_a01_0 v_a01_1 v_a02_0 v_a02_1 v_a02_2 v_a03_0 v_a03_1 v_a03_2 v_a04_1 v_a04_2 v_a12_0 v_a12_1 v_a12_2 v_a13_0 v_a13_2 v_a13_3 v_a14_1 v_a14_3 v_a23_1 v_a23_2 v_a23_3 v_a24_1 v_a24_2 v_a24_3 v_a34_2 v_a34_3 v_d01 v_d02 v_d03 v_d04 v_d12 v_d13 v_d14 v_d23 v_d24 v_d34 v_r0 v_r1 v_r2 v_r3 v_t012 v_t013 v_t014 v_t023 v_t024 v_t034 v_t102 v_t103 v_t104 v_t123 v_t124 v_t134 v_t201 v_t203 v_t204 v_t213 v_t214 v_t234 v_t301 v_t302 v_t304 v_t312 v_t314 v_t324 v_t401 v_t402 v_t403 v_t412 v_t413 v_t423 : ℝ),
      (¬ v_o0125) →
      (v_o1234 ∨ (¬ v_o0234) ∨ v_o0134 ∨ (¬ v_o0124)) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124))) →
      (v_o1234 ∨ (¬ v_o0234) ∨ v_o0134 ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ v_o0123)) →
      (v_o1234 ∨ (¬ v_o0234) ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      (v_o1234 ∨ v_o0134 ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      ((¬ v_o0234) ∨ v_o0134 ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ (¬ v_o0235) ∨ v_o0135 ∨ (¬ v_o0125)) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125))) →
      (v_o1235 ∨ (¬ v_o0235) ∨ v_o0135 ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ (¬ v_o0235) ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ v_o0135 ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      ((¬ v_o0235) ∨ v_o0135 ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      (v_o1245 ∨ (¬ v_o0245) ∨ v_o0145 ∨ (¬ v_o0125)) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125))) →
      (v_o1245 ∨ (¬ v_o0245) ∨ v_o0145 ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ v_o0124)) →
      (v_o1245 ∨ (¬ v_o0245) ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      (v_o1245 ∨ v_o0145 ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      ((¬ v_o0245) ∨ v_o0145 ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      (v_o1345 ∨ (¬ v_o0345) ∨ v_o0145 ∨ (¬ v_o0135)) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135))) →
      (v_o1345 ∨ (¬ v_o0345) ∨ v_o0145 ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ v_o0134)) →
      (v_o1345 ∨ (¬ v_o0345) ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      (v_o1345 ∨ v_o0145 ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      ((¬ v_o0345) ∨ v_o0145 ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      (v_o2345 ∨ (¬ v_o0345) ∨ v_o0245 ∨ (¬ v_o0235)) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235))) →
      (v_o2345 ∨ (¬ v_o0345) ∨ v_o0245 ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ (¬ v_o0345) ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ v_o0245 ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      ((¬ v_o0345) ∨ v_o0245 ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ (¬ v_o1345) ∨ v_o1245 ∨ (¬ v_o1235)) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235))) →
      (v_o2345 ∨ (¬ v_o1345) ∨ v_o1245 ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ v_o1234)) →
      (v_o2345 ∨ (¬ v_o1345) ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      (v_o2345 ∨ v_o1245 ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      ((¬ v_o1345) ∨ v_o1245 ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      ((v_o0123 ↔ v_o0145) ∨ ((v_o0124 ≠ v_o0135)) ∨ (v_o0125 ↔ v_o0134)) →
      ((¬ (v_o0123 ↔ v_o0145)) ∨ (¬ ((v_o0124 ≠ v_o0135))) ∨ (¬ (v_o0125 ↔ v_o0134))) →
      (((¬ v_o0123) ↔ v_o0245) ∨ (((¬ v_o0124) ≠ v_o0235)) ∨ ((¬ v_o0125) ↔ v_o0234)) →
      ((¬ ((¬ v_o0123) ↔ v_o0245)) ∨ (¬ (((¬ v_o0124) ≠ v_o0235))) ∨ (¬ ((¬ v_o0125) ↔ v_o0234))) →
      ((v_o0123 ↔ v_o0345) ∨ (((¬ v_o0134) ≠ (¬ v_o0235))) ∨ ((¬ v_o0135) ↔ (¬ v_o0234))) →
      ((¬ (v_o0123 ↔ v_o0345)) ∨ (¬ (((¬ v_o0134) ≠ (¬ v_o0235)))) ∨ (¬ ((¬ v_o0135) ↔ (¬ v_o0234)))) →
      ((v_o0124 ↔ (¬ v_o0345)) ∨ ((v_o0134 ≠ (¬ v_o0245))) ∨ ((¬ v_o0145) ↔ v_o0234)) →
      ((¬ (v_o0124 ↔ (¬ v_o0345))) ∨ (¬ ((v_o0134 ≠ (¬ v_o0245)))) ∨ (¬ ((¬ v_o0145) ↔ v_o0234))) →
      ((v_o0125 ↔ v_o0345) ∨ ((v_o0135 ≠ v_o0245)) ∨ (v_o0145 ↔ v_o0235)) →
      ((¬ (v_o0125 ↔ v_o0345)) ∨ (¬ ((v_o0135 ≠ v_o0245))) ∨ (¬ (v_o0145 ↔ v_o0235))) →
      ((v_o0123 ↔ v_o1245) ∨ ((v_o0124 ≠ v_o1235)) ∨ (v_o0125 ↔ v_o1234)) →
      ((¬ (v_o0123 ↔ v_o1245)) ∨ (¬ ((v_o0124 ≠ v_o1235))) ∨ (¬ (v_o0125 ↔ v_o1234))) →
      (((¬ v_o0123) ↔ v_o1345) ∨ ((v_o0134 ≠ (¬ v_o1235))) ∨ (v_o0135 ↔ (¬ v_o1234))) →
      ((¬ ((¬ v_o0123) ↔ v_o1345)) ∨ (¬ ((v_o0134 ≠ (¬ v_o1235)))) ∨ (¬ (v_o0135 ↔ (¬ v_o1234)))) →
      (((¬ v_o0124) ↔ (¬ v_o1345)) ∨ (((¬ v_o0134) ≠ (¬ v_o1245))) ∨ (v_o0145 ↔ v_o1234)) →
      ((¬ ((¬ v_o0124) ↔ (¬ v_o1345))) ∨ (¬ (((¬ v_o0134) ≠ (¬ v_o1245)))) ∨ (¬ (v_o0145 ↔ v_o1234))) →
      (((¬ v_o0125) ↔ v_o1345) ∨ (((¬ v_o0135) ≠ v_o1245)) ∨ ((¬ v_o0145) ↔ v_o1235)) →
      ((¬ ((¬ v_o0125) ↔ v_o1345)) ∨ (¬ (((¬ v_o0135) ≠ v_o1245))) ∨ (¬ ((¬ v_o0145) ↔ v_o1235))) →
      ((v_o0123 ↔ v_o2345) ∨ ((v_o0234 ≠ v_o1235)) ∨ (v_o0235 ↔ v_o1234)) →
      ((¬ (v_o0123 ↔ v_o2345)) ∨ (¬ ((v_o0234 ≠ v_o1235))) ∨ (¬ (v_o0235 ↔ v_o1234))) →
      ((v_o0124 ↔ (¬ v_o2345)) ∨ (((¬ v_o0234) ≠ v_o1245)) ∨ (v_o0245 ↔ (¬ v_o1234))) →
      ((¬ (v_o0124 ↔ (¬ v_o2345))) ∨ (¬ (((¬ v_o0234) ≠ v_o1245))) ∨ (¬ (v_o0245 ↔ (¬ v_o1234)))) →
      ((v_o0125 ↔ v_o2345) ∨ (((¬ v_o0235) ≠ (¬ v_o1245))) ∨ ((¬ v_o0245) ↔ (¬ v_o1235))) →
      ((¬ (v_o0125 ↔ v_o2345)) ∨ (¬ (((¬ v_o0235) ≠ (¬ v_o1245)))) ∨ (¬ ((¬ v_o0245) ↔ (¬ v_o1235)))) →
      ((v_o0134 ↔ v_o2345) ∨ ((v_o0234 ≠ v_o1345)) ∨ (v_o0345 ↔ v_o1234)) →
      ((¬ (v_o0134 ↔ v_o2345)) ∨ (¬ ((v_o0234 ≠ v_o1345))) ∨ (¬ (v_o0345 ↔ v_o1234))) →
      ((v_o0135 ↔ (¬ v_o2345)) ∨ ((v_o0235 ≠ (¬ v_o1345))) ∨ ((¬ v_o0345) ↔ v_o1235)) →
      ((¬ (v_o0135 ↔ (¬ v_o2345))) ∨ (¬ ((v_o0235 ≠ (¬ v_o1345)))) ∨ (¬ ((¬ v_o0345) ↔ v_o1235))) →
      ((v_o0145 ↔ v_o2345) ∨ ((v_o0245 ≠ v_o1345)) ∨ (v_o0345 ↔ v_o1245)) →
      ((¬ (v_o0145 ↔ v_o2345)) ∨ (¬ ((v_o0245 ≠ v_o1345))) ∨ (¬ (v_o0345 ↔ v_o1245))) →
      (v_d01 > (0 : ℝ)) →
      (v_d02 > (0 : ℝ)) →
      (v_d03 > (0 : ℝ)) →
      (v_d04 > (0 : ℝ)) →
      (v_d12 > (0 : ℝ)) →
      (v_d13 > (0 : ℝ)) →
      (v_d14 > (0 : ℝ)) →
      (v_d23 > (0 : ℝ)) →
      (v_d24 > (0 : ℝ)) →
      (v_d34 > (0 : ℝ)) →
      (v_d01 = (1 : ℝ)) →
      ((v_r0 ≠ v_r1) ∧ (v_r0 ≠ v_r2) ∧ (v_r0 ≠ v_r3) ∧ (v_r1 ≠ v_r2) ∧ (v_r1 ≠ v_r3) ∧ (v_r2 ≠ v_r3)) →
      (((4 : ℝ) * v_r0) ≥ v_d01) →
      (((4 : ℝ) * v_r0) ≥ v_d02) →
      (((4 : ℝ) * v_r0) ≥ v_d12) →
      (((4 : ℝ) * v_r0) ≥ v_d01) →
      (((4 : ℝ) * v_r0) ≥ v_d03) →
      (((4 : ℝ) * v_r0) ≥ v_d13) →
      (((4 : ℝ) * v_r1) ≥ v_d01) →
      (((4 : ℝ) * v_r1) ≥ v_d04) →
      (((4 : ℝ) * v_r1) ≥ v_d14) →
      (((4 : ℝ) * v_r1) ≥ v_d02) →
      (((4 : ℝ) * v_r1) ≥ v_d03) →
      (((4 : ℝ) * v_r1) ≥ v_d23) →
      (((4 : ℝ) * v_r2) ≥ v_d02) →
      (((4 : ℝ) * v_r2) ≥ v_d04) →
      (((4 : ℝ) * v_r2) ≥ v_d24) →
      (((4 : ℝ) * v_r2) ≥ v_d03) →
      (((4 : ℝ) * v_r2) ≥ v_d04) →
      (((4 : ℝ) * v_r2) ≥ v_d34) →
      (((4 : ℝ) * v_r2) ≥ v_d12) →
      (((4 : ℝ) * v_r2) ≥ v_d13) →
      (((4 : ℝ) * v_r2) ≥ v_d23) →
      (((4 : ℝ) * v_r1) ≥ v_d12) →
      (((4 : ℝ) * v_r1) ≥ v_d14) →
      (((4 : ℝ) * v_r1) ≥ v_d24) →
      (((4 : ℝ) * v_r3) ≥ v_d13) →
      (((4 : ℝ) * v_r3) ≥ v_d14) →
      (((4 : ℝ) * v_r3) ≥ v_d34) →
      (((4 : ℝ) * v_r3) ≥ v_d23) →
      (((4 : ℝ) * v_r3) ≥ v_d24) →
      (((4 : ℝ) * v_r3) ≥ v_d34) →
      (((((v_d02 + v_d12) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d12) - v_d01) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o0135)))) →
      (((((v_d02 + v_d12) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d12) - v_d01) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o0145)))) →
      (((((v_d03 + v_d13) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d13) - v_d01) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ v_o0125)))) →
      (((((v_d03 + v_d13) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d13) - v_d01) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o0145)))) →
      (((((v_d01 + v_d12) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d12) - v_d02) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ v_o0235)))) →
      (((((v_d01 + v_d12) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d12) - v_d02) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ v_o0245)))) →
      (((((v_d03 + v_d23) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d23) - v_d02) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o0245)))) →
      (((((v_d01 + v_d13) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d13) - v_d03) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ (¬ v_o0235))))) →
      (((((v_d01 + v_d13) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d13) - v_d03) > (0 : ℝ)) ↔ ((¬ v_o0134) ↔ (¬ v_o0345)))) →
      (((((v_d02 + v_d23) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d23) - v_d03) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ v_o0345)))) →
      (((((v_d01 + v_d14) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d14) - v_d04) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ (¬ v_o0245))))) →
      (((((v_d01 + v_d14) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d14) - v_d04) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ (¬ v_o0345))))) →
      (((((v_d02 + v_d24) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d24) - v_d04) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ (¬ v_o0345))))) →
      (((((v_d03 + v_d34) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d34) - v_d04) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ (¬ v_o0245))))) →
      (((((v_d01 + v_d02) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d02) - v_d12) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o1235)))) →
      (((((v_d01 + v_d02) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d02) - v_d12) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o1245)))) →
      (((((v_d14 + v_d24) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d14 + v_d24) - v_d12) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1235)))) →
      (((((v_d01 + v_d03) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d03) - v_d13) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ (¬ v_o1235))))) →
      (((((v_d01 + v_d03) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d03) - v_d13) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o1345)))) →
      (((((v_d12 + v_d23) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d23) - v_d13) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1345)))) →
      (((((v_d01 + v_d04) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d04) - v_d14) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ (¬ v_o1245))))) →
      (((((v_d01 + v_d04) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d04) - v_d14) > (0 : ℝ)) ↔ ((¬ v_o0134) ↔ (¬ (¬ v_o1345))))) →
      (((((v_d12 + v_d24) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d24) - v_d14) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o0145)))) →
      (((((v_d12 + v_d24) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d24) - v_d14) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ (¬ v_o1345))))) →
      (((((v_d02 + v_d03) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d03) - v_d23) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o1235)))) →
      (((((v_d02 + v_d03) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d03) - v_d23) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o2345)))) →
      (((((v_d12 + v_d13) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d13) - v_d23) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ v_o2345)))) →
      (((((v_d02 + v_d04) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d04) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ (¬ v_o2345))))) →
      (((((v_d12 + v_d14) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d14) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ v_o0245)))) →
      (((((v_d12 + v_d14) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d14) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ (¬ v_o2345))))) →
      (((((v_d03 + v_d04) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d04) - v_d34) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o1345)))) →
      (((((v_d03 + v_d04) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d04) - v_d34) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o2345)))) →
      (((((v_d13 + v_d14) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d13 + v_d14) - v_d34) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ v_o2345)))) →
      (((((v_d23 + v_d24) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d23 + v_d24) - v_d34) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1345)))) →
      (v_r3 < v_r2) →
      (v_r2 < v_r1) →
      (v_r1 < v_r0) →
      ((v_t012 + v_t102 + v_t201) = (1 : ℝ)) →
      (v_a12_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_0) →
      (v_t012 = (if (((v_d01 + v_d02) - v_d12) ≥ (0 : ℝ)) then v_a12_0 else ((1 : ℝ) - v_a12_0))) →
      (v_a02_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_0) →
      (v_t102 = (if (((v_d01 + v_d12) - v_d02) ≥ (0 : ℝ)) then v_a02_0 else ((1 : ℝ) - v_a02_0))) →
      (v_a01_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_0) →
      (v_t201 = (if (((v_d02 + v_d12) - v_d01) ≥ (0 : ℝ)) then v_a01_0 else ((1 : ℝ) - v_a01_0))) →
      ((v_t013 + v_t103 + v_t301) = (1 : ℝ)) →
      (v_a13_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_0) →
      (v_t013 = (if (((v_d01 + v_d03) - v_d13) ≥ (0 : ℝ)) then v_a13_0 else ((1 : ℝ) - v_a13_0))) →
      (v_a03_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_0) →
      (v_t103 = (if (((v_d01 + v_d13) - v_d03) ≥ (0 : ℝ)) then v_a03_0 else ((1 : ℝ) - v_a03_0))) →
      (v_a01_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_0) →
      (v_t301 = (if (((v_d03 + v_d13) - v_d01) ≥ (0 : ℝ)) then v_a01_0 else ((1 : ℝ) - v_a01_0))) →
      ((v_t014 + v_t104 + v_t401) = (1 : ℝ)) →
      (v_a14_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_1) →
      (v_t014 = (if (((v_d01 + v_d04) - v_d14) ≥ (0 : ℝ)) then v_a14_1 else ((1 : ℝ) - v_a14_1))) →
      (v_a04_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_1) →
      (v_t104 = (if (((v_d01 + v_d14) - v_d04) ≥ (0 : ℝ)) then v_a04_1 else ((1 : ℝ) - v_a04_1))) →
      (v_a01_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_1) →
      (v_t401 = (if (((v_d04 + v_d14) - v_d01) ≥ (0 : ℝ)) then v_a01_1 else ((1 : ℝ) - v_a01_1))) →
      ((v_t023 + v_t203 + v_t302) = (1 : ℝ)) →
      (v_a23_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_1) →
      (v_t023 = (if (((v_d02 + v_d03) - v_d23) ≥ (0 : ℝ)) then v_a23_1 else ((1 : ℝ) - v_a23_1))) →
      (v_a03_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_1) →
      (v_t203 = (if (((v_d02 + v_d23) - v_d03) ≥ (0 : ℝ)) then v_a03_1 else ((1 : ℝ) - v_a03_1))) →
      (v_a02_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_1) →
      (v_t302 = (if (((v_d03 + v_d23) - v_d02) ≥ (0 : ℝ)) then v_a02_1 else ((1 : ℝ) - v_a02_1))) →
      ((v_t024 + v_t204 + v_t402) = (1 : ℝ)) →
      (v_a24_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_2) →
      (v_t024 = (if (((v_d02 + v_d04) - v_d24) ≥ (0 : ℝ)) then v_a24_2 else ((1 : ℝ) - v_a24_2))) →
      (v_a04_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_2) →
      (v_t204 = (if (((v_d02 + v_d24) - v_d04) ≥ (0 : ℝ)) then v_a04_2 else ((1 : ℝ) - v_a04_2))) →
      (v_a02_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_2) →
      (v_t402 = (if (((v_d04 + v_d24) - v_d02) ≥ (0 : ℝ)) then v_a02_2 else ((1 : ℝ) - v_a02_2))) →
      ((v_t034 + v_t304 + v_t403) = (1 : ℝ)) →
      (v_a34_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_2) →
      (v_t034 = (if (((v_d03 + v_d04) - v_d34) ≥ (0 : ℝ)) then v_a34_2 else ((1 : ℝ) - v_a34_2))) →
      (v_a04_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_2) →
      (v_t304 = (if (((v_d03 + v_d34) - v_d04) ≥ (0 : ℝ)) then v_a04_2 else ((1 : ℝ) - v_a04_2))) →
      (v_a03_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_2) →
      (v_t403 = (if (((v_d04 + v_d34) - v_d03) ≥ (0 : ℝ)) then v_a03_2 else ((1 : ℝ) - v_a03_2))) →
      ((v_t123 + v_t213 + v_t312) = (1 : ℝ)) →
      (v_a23_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_2) →
      (v_t123 = (if (((v_d12 + v_d13) - v_d23) ≥ (0 : ℝ)) then v_a23_2 else ((1 : ℝ) - v_a23_2))) →
      (v_a13_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_2) →
      (v_t213 = (if (((v_d12 + v_d23) - v_d13) ≥ (0 : ℝ)) then v_a13_2 else ((1 : ℝ) - v_a13_2))) →
      (v_a12_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_2) →
      (v_t312 = (if (((v_d13 + v_d23) - v_d12) ≥ (0 : ℝ)) then v_a12_2 else ((1 : ℝ) - v_a12_2))) →
      ((v_t124 + v_t214 + v_t412) = (1 : ℝ)) →
      (v_a24_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_1) →
      (v_t124 = (if (((v_d12 + v_d14) - v_d24) ≥ (0 : ℝ)) then v_a24_1 else ((1 : ℝ) - v_a24_1))) →
      (v_a14_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_1) →
      (v_t214 = (if (((v_d12 + v_d24) - v_d14) ≥ (0 : ℝ)) then v_a14_1 else ((1 : ℝ) - v_a14_1))) →
      (v_a12_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_1) →
      (v_t412 = (if (((v_d14 + v_d24) - v_d12) ≥ (0 : ℝ)) then v_a12_1 else ((1 : ℝ) - v_a12_1))) →
      ((v_t134 + v_t314 + v_t413) = (1 : ℝ)) →
      (v_a34_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_3) →
      (v_t134 = (if (((v_d13 + v_d14) - v_d34) ≥ (0 : ℝ)) then v_a34_3 else ((1 : ℝ) - v_a34_3))) →
      (v_a14_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_3) →
      (v_t314 = (if (((v_d13 + v_d34) - v_d14) ≥ (0 : ℝ)) then v_a14_3 else ((1 : ℝ) - v_a14_3))) →
      (v_a13_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_3) →
      (v_t413 = (if (((v_d14 + v_d34) - v_d13) ≥ (0 : ℝ)) then v_a13_3 else ((1 : ℝ) - v_a13_3))) →
      ((v_t234 + v_t324 + v_t423) = (1 : ℝ)) →
      (v_a34_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_3) →
      (v_t234 = (if (((v_d23 + v_d24) - v_d34) ≥ (0 : ℝ)) then v_a34_3 else ((1 : ℝ) - v_a34_3))) →
      (v_a24_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_3) →
      (v_t324 = (if (((v_d23 + v_d34) - v_d24) ≥ (0 : ℝ)) then v_a24_3 else ((1 : ℝ) - v_a24_3))) →
      (v_a23_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_3) →
      (v_t423 = (if (((v_d24 + v_d34) - v_d23) ≥ (0 : ℝ)) then v_a23_3 else ((1 : ℝ) - v_a23_3))) →
      (if ((¬ v_o0125) ↔ (¬ v_o0235)) then (if ((¬ v_o0235) ↔ v_o0135) then (((v_t012 + v_t023) + v_t013) = (2 : ℝ)) else ((v_t012 + v_t023) = v_t013)) else (if ((¬ v_o0235) ↔ v_o0135) then ((v_t023 + v_t013) = v_t012) else ((v_t013 + v_t012) = v_t023))) →
      (if ((¬ v_o0125) ↔ (¬ v_o0245)) then (if ((¬ v_o0245) ↔ v_o0145) then (((v_t012 + v_t024) + v_t014) = (2 : ℝ)) else ((v_t012 + v_t024) = v_t014)) else (if ((¬ v_o0245) ↔ v_o0145) then ((v_t024 + v_t014) = v_t012) else ((v_t014 + v_t012) = v_t024))) →
      (if ((¬ v_o0135) ↔ (¬ v_o0345)) then (if ((¬ v_o0345) ↔ v_o0145) then (((v_t013 + v_t034) + v_t014) = (2 : ℝ)) else ((v_t013 + v_t034) = v_t014)) else (if ((¬ v_o0345) ↔ v_o0145) then ((v_t034 + v_t014) = v_t013) else ((v_t014 + v_t013) = v_t034))) →
      (if ((¬ v_o0235) ↔ (¬ v_o0345)) then (if ((¬ v_o0345) ↔ v_o0245) then (((v_t023 + v_t034) + v_t024) = (2 : ℝ)) else ((v_t023 + v_t034) = v_t024)) else (if ((¬ v_o0345) ↔ v_o0245) then ((v_t034 + v_t024) = v_t023) else ((v_t024 + v_t023) = v_t034))) →
      (if (v_o0125 ↔ (¬ v_o1235)) then (if ((¬ v_o1235) ↔ (¬ v_o0135)) then (((v_t102 + v_t123) + v_t103) = (2 : ℝ)) else ((v_t102 + v_t123) = v_t103)) else (if ((¬ v_o1235) ↔ (¬ v_o0135)) then ((v_t123 + v_t103) = v_t102) else ((v_t103 + v_t102) = v_t123))) →
      (if (v_o0125 ↔ (¬ v_o1245)) then (if ((¬ v_o1245) ↔ (¬ v_o0145)) then (((v_t102 + v_t124) + v_t104) = (2 : ℝ)) else ((v_t102 + v_t124) = v_t104)) else (if ((¬ v_o1245) ↔ (¬ v_o0145)) then ((v_t124 + v_t104) = v_t102) else ((v_t104 + v_t102) = v_t124))) →
      (if (v_o0135 ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ (¬ v_o0145)) then (((v_t103 + v_t134) + v_t104) = (2 : ℝ)) else ((v_t103 + v_t134) = v_t104)) else (if ((¬ v_o1345) ↔ (¬ v_o0145)) then ((v_t134 + v_t104) = v_t103) else ((v_t104 + v_t103) = v_t134))) →
      (if ((¬ v_o1235) ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ v_o1245) then (((v_t123 + v_t134) + v_t124) = (2 : ℝ)) else ((v_t123 + v_t134) = v_t124)) else (if ((¬ v_o1345) ↔ v_o1245) then ((v_t134 + v_t124) = v_t123) else ((v_t124 + v_t123) = v_t134))) →
      (if ((¬ v_o0125) ↔ v_o1235) then (if (v_o1235 ↔ (¬ v_o0235)) then (((v_t201 + v_t213) + v_t203) = (2 : ℝ)) else ((v_t201 + v_t213) = v_t203)) else (if (v_o1235 ↔ (¬ v_o0235)) then ((v_t213 + v_t203) = v_t201) else ((v_t203 + v_t201) = v_t213))) →
      (if ((¬ v_o0125) ↔ v_o1245) then (if (v_o1245 ↔ (¬ v_o0245)) then (((v_t201 + v_t214) + v_t204) = (2 : ℝ)) else ((v_t201 + v_t214) = v_t204)) else (if (v_o1245 ↔ (¬ v_o0245)) then ((v_t214 + v_t204) = v_t201) else ((v_t204 + v_t201) = v_t214))) →
      (if (v_o0235 ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ (¬ v_o0245)) then (((v_t203 + v_t234) + v_t204) = (2 : ℝ)) else ((v_t203 + v_t234) = v_t204)) else (if ((¬ v_o2345) ↔ (¬ v_o0245)) then ((v_t234 + v_t204) = v_t203) else ((v_t204 + v_t203) = v_t234))) →
      (if (v_o1235 ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ (¬ v_o1245)) then (((v_t213 + v_t234) + v_t214) = (2 : ℝ)) else ((v_t213 + v_t234) = v_t214)) else (if ((¬ v_o2345) ↔ (¬ v_o1245)) then ((v_t234 + v_t214) = v_t213) else ((v_t214 + v_t213) = v_t234))) →
      (if ((¬ v_o0135) ↔ (¬ v_o1235)) then (if ((¬ v_o1235) ↔ v_o0235) then (((v_t301 + v_t312) + v_t302) = (2 : ℝ)) else ((v_t301 + v_t312) = v_t302)) else (if ((¬ v_o1235) ↔ v_o0235) then ((v_t312 + v_t302) = v_t301) else ((v_t302 + v_t301) = v_t312))) →
      (if ((¬ v_o0135) ↔ v_o1345) then (if (v_o1345 ↔ (¬ v_o0345)) then (((v_t301 + v_t314) + v_t304) = (2 : ℝ)) else ((v_t301 + v_t314) = v_t304)) else (if (v_o1345 ↔ (¬ v_o0345)) then ((v_t314 + v_t304) = v_t301) else ((v_t304 + v_t301) = v_t314))) →
      (if ((¬ v_o0235) ↔ v_o2345) then (if (v_o2345 ↔ (¬ v_o0345)) then (((v_t302 + v_t324) + v_t304) = (2 : ℝ)) else ((v_t302 + v_t324) = v_t304)) else (if (v_o2345 ↔ (¬ v_o0345)) then ((v_t324 + v_t304) = v_t302) else ((v_t304 + v_t302) = v_t324))) →
      (if ((¬ v_o1235) ↔ v_o2345) then (if (v_o2345 ↔ (¬ v_o1345)) then (((v_t312 + v_t324) + v_t314) = (2 : ℝ)) else ((v_t312 + v_t324) = v_t314)) else (if (v_o2345 ↔ (¬ v_o1345)) then ((v_t324 + v_t314) = v_t312) else ((v_t314 + v_t312) = v_t324))) →
      (if ((¬ v_o0145) ↔ (¬ v_o1245)) then (if ((¬ v_o1245) ↔ v_o0245) then (((v_t401 + v_t412) + v_t402) = (2 : ℝ)) else ((v_t401 + v_t412) = v_t402)) else (if ((¬ v_o1245) ↔ v_o0245) then ((v_t412 + v_t402) = v_t401) else ((v_t402 + v_t401) = v_t412))) →
      (if ((¬ v_o0145) ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ v_o0345) then (((v_t401 + v_t413) + v_t403) = (2 : ℝ)) else ((v_t401 + v_t413) = v_t403)) else (if ((¬ v_o1345) ↔ v_o0345) then ((v_t413 + v_t403) = v_t401) else ((v_t403 + v_t401) = v_t413))) →
      (if ((¬ v_o0245) ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ v_o0345) then (((v_t402 + v_t423) + v_t403) = (2 : ℝ)) else ((v_t402 + v_t423) = v_t403)) else (if ((¬ v_o2345) ↔ v_o0345) then ((v_t423 + v_t403) = v_t402) else ((v_t403 + v_t402) = v_t423))) →
      (if ((¬ v_o1245) ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ v_o1345) then (((v_t412 + v_t423) + v_t413) = (2 : ℝ)) else ((v_t412 + v_t423) = v_t413)) else (if ((¬ v_o2345) ↔ v_o1345) then ((v_t423 + v_t413) = v_t412) else ((v_t413 + v_t412) = v_t423))) →
      ((v_a12_0 > v_a02_0) ↔ (v_d12 > v_d02)) →
      ((v_a12_0 = v_a02_0) ↔ (v_d12 = v_d02)) →
      ((v_a12_0 > v_a01_0) ↔ (v_d12 > v_d01)) →
      ((v_a12_0 = v_a01_0) ↔ (v_d12 = v_d01)) →
      ((v_a12_0 > v_a13_0) ↔ (v_d12 > v_d13)) →
      ((v_a12_0 = v_a13_0) ↔ (v_d12 = v_d13)) →
      ((v_a12_0 > v_a03_0) ↔ (v_d12 > v_d03)) →
      ((v_a12_0 = v_a03_0) ↔ (v_d12 = v_d03)) →
      (v_a12_0 < v_a12_2) →
      (v_a12_0 < v_a12_1) →
      ((v_a02_0 > v_a01_0) ↔ (v_d02 > v_d01)) →
      ((v_a02_0 = v_a01_0) ↔ (v_d02 = v_d01)) →
      ((v_a02_0 > v_a13_0) ↔ (v_d02 > v_d13)) →
      ((v_a02_0 = v_a13_0) ↔ (v_d02 = v_d13)) →
      ((v_a02_0 > v_a03_0) ↔ (v_d02 > v_d03)) →
      ((v_a02_0 = v_a03_0) ↔ (v_d02 = v_d03)) →
      (v_a02_0 < v_a02_1) →
      (v_a02_0 < v_a02_2) →
      ((v_a01_0 > v_a13_0) ↔ (v_d01 > v_d13)) →
      ((v_a01_0 = v_a13_0) ↔ (v_d01 = v_d13)) →
      ((v_a01_0 > v_a03_0) ↔ (v_d01 > v_d03)) →
      ((v_a01_0 = v_a03_0) ↔ (v_d01 = v_d03)) →
      (v_a01_0 < v_a01_1) →
      ((v_a13_0 > v_a03_0) ↔ (v_d13 > v_d03)) →
      ((v_a13_0 = v_a03_0) ↔ (v_d13 = v_d03)) →
      (v_a13_0 < v_a13_2) →
      (v_a13_0 < v_a13_3) →
      (v_a03_0 < v_a03_1) →
      (v_a03_0 < v_a03_2) →
      ((v_a14_1 > v_a04_1) ↔ (v_d14 > v_d04)) →
      ((v_a14_1 = v_a04_1) ↔ (v_d14 = v_d04)) →
      ((v_a14_1 > v_a01_1) ↔ (v_d14 > v_d01)) →
      ((v_a14_1 = v_a01_1) ↔ (v_d14 = v_d01)) →
      ((v_a14_1 > v_a23_1) ↔ (v_d14 > v_d23)) →
      ((v_a14_1 = v_a23_1) ↔ (v_d14 = v_d23)) →
      ((v_a14_1 > v_a03_1) ↔ (v_d14 > v_d03)) →
      ((v_a14_1 = v_a03_1) ↔ (v_d14 = v_d03)) →
      ((v_a14_1 > v_a02_1) ↔ (v_d14 > v_d02)) →
      ((v_a14_1 = v_a02_1) ↔ (v_d14 = v_d02)) →
      ((v_a14_1 > v_a24_1) ↔ (v_d14 > v_d24)) →
      ((v_a14_1 = v_a24_1) ↔ (v_d14 = v_d24)) →
      ((v_a14_1 > v_a12_1) ↔ (v_d14 > v_d12)) →
      ((v_a14_1 = v_a12_1) ↔ (v_d14 = v_d12)) →
      (v_a14_1 < v_a14_3) →
      ((v_a04_1 > v_a01_1) ↔ (v_d04 > v_d01)) →
      ((v_a04_1 = v_a01_1) ↔ (v_d04 = v_d01)) →
      ((v_a04_1 > v_a23_1) ↔ (v_d04 > v_d23)) →
      ((v_a04_1 = v_a23_1) ↔ (v_d04 = v_d23)) →
      ((v_a04_1 > v_a03_1) ↔ (v_d04 > v_d03)) →
      ((v_a04_1 = v_a03_1) ↔ (v_d04 = v_d03)) →
      ((v_a04_1 > v_a02_1) ↔ (v_d04 > v_d02)) →
      ((v_a04_1 = v_a02_1) ↔ (v_d04 = v_d02)) →
      (v_a04_1 < v_a04_2) →
      ((v_a04_1 > v_a24_1) ↔ (v_d04 > v_d24)) →
      ((v_a04_1 = v_a24_1) ↔ (v_d04 = v_d24)) →
      ((v_a04_1 > v_a12_1) ↔ (v_d04 > v_d12)) →
      ((v_a04_1 = v_a12_1) ↔ (v_d04 = v_d12)) →
      ((v_a01_1 > v_a23_1) ↔ (v_d01 > v_d23)) →
      ((v_a01_1 = v_a23_1) ↔ (v_d01 = v_d23)) →
      ((v_a01_1 > v_a03_1) ↔ (v_d01 > v_d03)) →
      ((v_a01_1 = v_a03_1) ↔ (v_d01 = v_d03)) →
      ((v_a01_1 > v_a02_1) ↔ (v_d01 > v_d02)) →
      ((v_a01_1 = v_a02_1) ↔ (v_d01 = v_d02)) →
      ((v_a01_1 > v_a24_1) ↔ (v_d01 > v_d24)) →
      ((v_a01_1 = v_a24_1) ↔ (v_d01 = v_d24)) →
      ((v_a01_1 > v_a12_1) ↔ (v_d01 > v_d12)) →
      ((v_a01_1 = v_a12_1) ↔ (v_d01 = v_d12)) →
      ((v_a23_1 > v_a03_1) ↔ (v_d23 > v_d03)) →
      ((v_a23_1 = v_a03_1) ↔ (v_d23 = v_d03)) →
      ((v_a23_1 > v_a02_1) ↔ (v_d23 > v_d02)) →
      ((v_a23_1 = v_a02_1) ↔ (v_d23 = v_d02)) →
      (v_a23_1 < v_a23_2) →
      ((v_a23_1 > v_a24_1) ↔ (v_d23 > v_d24)) →
      ((v_a23_1 = v_a24_1) ↔ (v_d23 = v_d24)) →
      ((v_a23_1 > v_a12_1) ↔ (v_d23 > v_d12)) →
      ((v_a23_1 = v_a12_1) ↔ (v_d23 = v_d12)) →
      (v_a23_1 < v_a23_3) →
      ((v_a03_1 > v_a02_1) ↔ (v_d03 > v_d02)) →
      ((v_a03_1 = v_a02_1) ↔ (v_d03 = v_d02)) →
      (v_a03_1 < v_a03_2) →
      ((v_a03_1 > v_a24_1) ↔ (v_d03 > v_d24)) →
      ((v_a03_1 = v_a24_1) ↔ (v_d03 = v_d24)) →
      ((v_a03_1 > v_a12_1) ↔ (v_d03 > v_d12)) →
      ((v_a03_1 = v_a12_1) ↔ (v_d03 = v_d12)) →
      (v_a02_1 < v_a02_2) →
      ((v_a02_1 > v_a24_1) ↔ (v_d02 > v_d24)) →
      ((v_a02_1 = v_a24_1) ↔ (v_d02 = v_d24)) →
      ((v_a02_1 > v_a12_1) ↔ (v_d02 > v_d12)) →
      ((v_a02_1 = v_a12_1) ↔ (v_d02 = v_d12)) →
      ((v_a24_2 > v_a04_2) ↔ (v_d24 > v_d04)) →
      ((v_a24_2 = v_a04_2) ↔ (v_d24 = v_d04)) →
      ((v_a24_2 > v_a02_2) ↔ (v_d24 > v_d02)) →
      ((v_a24_2 = v_a02_2) ↔ (v_d24 = v_d02)) →
      ((v_a24_2 > v_a34_2) ↔ (v_d24 > v_d34)) →
      ((v_a24_2 = v_a34_2) ↔ (v_d24 = v_d34)) →
      ((v_a24_2 > v_a03_2) ↔ (v_d24 > v_d03)) →
      ((v_a24_2 = v_a03_2) ↔ (v_d24 = v_d03)) →
      ((v_a24_2 > v_a23_2) ↔ (v_d24 > v_d23)) →
      ((v_a24_2 = v_a23_2) ↔ (v_d24 = v_d23)) →
      ((v_a24_2 > v_a13_2) ↔ (v_d24 > v_d13)) →
      ((v_a24_2 = v_a13_2) ↔ (v_d24 = v_d13)) →
      ((v_a24_2 > v_a12_2) ↔ (v_d24 > v_d12)) →
      ((v_a24_2 = v_a12_2) ↔ (v_d24 = v_d12)) →
      (v_a24_2 > v_a24_1) →
      ((((v_a24_2 - v_a24_1) > (v_a12_2 - v_a12_1)) ↔ (v_d24 > v_d12)) ∧ (((v_a24_2 - v_a24_1) = (v_a12_2 - v_a12_1)) ↔ (v_d24 = v_d12))) →
      (v_a24_2 < v_a24_3) →
      ((v_a04_2 > v_a02_2) ↔ (v_d04 > v_d02)) →
      ((v_a04_2 = v_a02_2) ↔ (v_d04 = v_d02)) →
      ((v_a04_2 > v_a34_2) ↔ (v_d04 > v_d34)) →
      ((v_a04_2 = v_a34_2) ↔ (v_d04 = v_d34)) →
      ((v_a04_2 > v_a03_2) ↔ (v_d04 > v_d03)) →
      ((v_a04_2 = v_a03_2) ↔ (v_d04 = v_d03)) →
      ((v_a04_2 > v_a23_2) ↔ (v_d04 > v_d23)) →
      ((v_a04_2 = v_a23_2) ↔ (v_d04 = v_d23)) →
      ((v_a04_2 > v_a13_2) ↔ (v_d04 > v_d13)) →
      ((v_a04_2 = v_a13_2) ↔ (v_d04 = v_d13)) →
      ((v_a04_2 > v_a12_2) ↔ (v_d04 > v_d12)) →
      ((v_a04_2 = v_a12_2) ↔ (v_d04 = v_d12)) →
      ((((v_a04_2 - v_a04_1) > (v_a24_2 - v_a24_1)) ↔ (v_d04 > v_d24)) ∧ (((v_a04_2 - v_a04_1) = (v_a24_2 - v_a24_1)) ↔ (v_d04 = v_d24))) →
      ((((v_a04_2 - v_a04_1) > (v_a12_2 - v_a12_1)) ↔ (v_d04 > v_d12)) ∧ (((v_a04_2 - v_a04_1) = (v_a12_2 - v_a12_1)) ↔ (v_d04 = v_d12))) →
      ((v_a02_2 > v_a34_2) ↔ (v_d02 > v_d34)) →
      ((v_a02_2 = v_a34_2) ↔ (v_d02 = v_d34)) →
      ((v_a02_2 > v_a03_2) ↔ (v_d02 > v_d03)) →
      ((v_a02_2 = v_a03_2) ↔ (v_d02 = v_d03)) →
      ((v_a02_2 > v_a23_2) ↔ (v_d02 > v_d23)) →
      ((v_a02_2 = v_a23_2) ↔ (v_d02 = v_d23)) →
      ((v_a02_2 > v_a13_2) ↔ (v_d02 > v_d13)) →
      ((v_a02_2 = v_a13_2) ↔ (v_d02 = v_d13)) →
      ((v_a02_2 > v_a12_2) ↔ (v_d02 > v_d12)) →
      ((v_a02_2 = v_a12_2) ↔ (v_d02 = v_d12)) →
      ((((v_a02_2 - v_a02_1) > (v_a24_2 - v_a24_1)) ↔ (v_d02 > v_d24)) ∧ (((v_a02_2 - v_a02_1) = (v_a24_2 - v_a24_1)) ↔ (v_d02 = v_d24))) →
      ((((v_a02_2 - v_a02_1) > (v_a12_2 - v_a12_1)) ↔ (v_d02 > v_d12)) ∧ (((v_a02_2 - v_a02_1) = (v_a12_2 - v_a12_1)) ↔ (v_d02 = v_d12))) →
      ((v_a34_2 > v_a03_2) ↔ (v_d34 > v_d03)) →
      ((v_a34_2 = v_a03_2) ↔ (v_d34 = v_d03)) →
      ((v_a34_2 > v_a23_2) ↔ (v_d34 > v_d23)) →
      ((v_a34_2 = v_a23_2) ↔ (v_d34 = v_d23)) →
      ((v_a34_2 > v_a13_2) ↔ (v_d34 > v_d13)) →
      ((v_a34_2 = v_a13_2) ↔ (v_d34 = v_d13)) →
      ((v_a34_2 > v_a12_2) ↔ (v_d34 > v_d12)) →
      ((v_a34_2 = v_a12_2) ↔ (v_d34 = v_d12)) →
      (v_a34_2 < v_a34_3) →
      ((v_a03_2 > v_a23_2) ↔ (v_d03 > v_d23)) →
      ((v_a03_2 = v_a23_2) ↔ (v_d03 = v_d23)) →
      ((v_a03_2 > v_a13_2) ↔ (v_d03 > v_d13)) →
      ((v_a03_2 = v_a13_2) ↔ (v_d03 = v_d13)) →
      ((v_a03_2 > v_a12_2) ↔ (v_d03 > v_d12)) →
      ((v_a03_2 = v_a12_2) ↔ (v_d03 = v_d12)) →
      ((((v_a03_2 - v_a03_1) > (v_a24_2 - v_a24_1)) ↔ (v_d03 > v_d24)) ∧ (((v_a03_2 - v_a03_1) = (v_a24_2 - v_a24_1)) ↔ (v_d03 = v_d24))) →
      ((((v_a03_2 - v_a03_1) > (v_a12_2 - v_a12_1)) ↔ (v_d03 > v_d12)) ∧ (((v_a03_2 - v_a03_1) = (v_a12_2 - v_a12_1)) ↔ (v_d03 = v_d12))) →
      ((v_a23_2 > v_a13_2) ↔ (v_d23 > v_d13)) →
      ((v_a23_2 = v_a13_2) ↔ (v_d23 = v_d13)) →
      ((v_a23_2 > v_a12_2) ↔ (v_d23 > v_d12)) →
      ((v_a23_2 = v_a12_2) ↔ (v_d23 = v_d12)) →
      ((((v_a23_2 - v_a23_1) > (v_a24_2 - v_a24_1)) ↔ (v_d23 > v_d24)) ∧ (((v_a23_2 - v_a23_1) = (v_a24_2 - v_a24_1)) ↔ (v_d23 = v_d24))) →
      ((((v_a23_2 - v_a23_1) > (v_a12_2 - v_a12_1)) ↔ (v_d23 > v_d12)) ∧ (((v_a23_2 - v_a23_1) = (v_a12_2 - v_a12_1)) ↔ (v_d23 = v_d12))) →
      (v_a23_2 < v_a23_3) →
      ((v_a13_2 > v_a12_2) ↔ (v_d13 > v_d12)) →
      ((v_a13_2 = v_a12_2) ↔ (v_d13 = v_d12)) →
      (v_a13_2 < v_a13_3) →
      ((((v_a12_2 - v_a12_1) > (v_a24_2 - v_a24_1)) ↔ (v_d12 > v_d24)) ∧ (((v_a12_2 - v_a12_1) = (v_a24_2 - v_a24_1)) ↔ (v_d12 = v_d24))) →
      (v_a12_2 > v_a12_1) →
      ((v_a24_1 > v_a12_1) ↔ (v_d24 > v_d12)) →
      ((v_a24_1 = v_a12_1) ↔ (v_d24 = v_d12)) →
      (v_a24_1 < v_a24_3) →
      ((v_a34_3 > v_a14_3) ↔ (v_d34 > v_d14)) →
      ((v_a34_3 = v_a14_3) ↔ (v_d34 = v_d14)) →
      ((v_a34_3 > v_a13_3) ↔ (v_d34 > v_d13)) →
      ((v_a34_3 = v_a13_3) ↔ (v_d34 = v_d13)) →
      ((v_a34_3 > v_a24_3) ↔ (v_d34 > v_d24)) →
      ((v_a34_3 = v_a24_3) ↔ (v_d34 = v_d24)) →
      ((v_a34_3 > v_a23_3) ↔ (v_d34 > v_d23)) →
      ((v_a34_3 = v_a23_3) ↔ (v_d34 = v_d23)) →
      ((v_a14_3 > v_a13_3) ↔ (v_d14 > v_d13)) →
      ((v_a14_3 = v_a13_3) ↔ (v_d14 = v_d13)) →
      ((v_a14_3 > v_a24_3) ↔ (v_d14 > v_d24)) →
      ((v_a14_3 = v_a24_3) ↔ (v_d14 = v_d24)) →
      ((v_a14_3 > v_a23_3) ↔ (v_d14 > v_d23)) →
      ((v_a14_3 = v_a23_3) ↔ (v_d14 = v_d23)) →
      ((v_a13_3 > v_a24_3) ↔ (v_d13 > v_d24)) →
      ((v_a13_3 = v_a24_3) ↔ (v_d13 = v_d24)) →
      ((v_a13_3 > v_a23_3) ↔ (v_d13 > v_d23)) →
      ((v_a13_3 = v_a23_3) ↔ (v_d13 = v_d23)) →
      ((v_a24_3 > v_a23_3) ↔ (v_d24 > v_d23)) →
      ((v_a24_3 = v_a23_3) ↔ (v_d24 = v_d23)) →
      False) : False := by
  have h102 := (F.hits_perm h012).1
  have h021 := (F.hits_perm h012).2
  have h120 := (F.hits_perm h102).2
  have h201 := (F.hits_perm h021).1
  have h210 := (F.hits_perm h120).1
  have h103 := (F.hits_perm h013).1
  have h031 := (F.hits_perm h013).2
  have h130 := (F.hits_perm h103).2
  have h301 := (F.hits_perm h031).1
  have h310 := (F.hits_perm h130).1
  have h104 := (F.hits_perm h014).1
  have h041 := (F.hits_perm h014).2
  have h140 := (F.hits_perm h104).2
  have h401 := (F.hits_perm h041).1
  have h410 := (F.hits_perm h140).1
  have h203 := (F.hits_perm h023).1
  have h032 := (F.hits_perm h023).2
  have h230 := (F.hits_perm h203).2
  have h302 := (F.hits_perm h032).1
  have h320 := (F.hits_perm h230).1
  have h204 := (F.hits_perm h024).1
  have h042 := (F.hits_perm h024).2
  have h240 := (F.hits_perm h204).2
  have h402 := (F.hits_perm h042).1
  have h420 := (F.hits_perm h240).1
  have h304 := (F.hits_perm h034).1
  have h043 := (F.hits_perm h034).2
  have h340 := (F.hits_perm h304).2
  have h403 := (F.hits_perm h043).1
  have h430 := (F.hits_perm h340).1
  have h213 := (F.hits_perm h123).1
  have h132 := (F.hits_perm h123).2
  have h231 := (F.hits_perm h213).2
  have h312 := (F.hits_perm h132).1
  have h321 := (F.hits_perm h231).1
  have h214 := (F.hits_perm h124).1
  have h142 := (F.hits_perm h124).2
  have h241 := (F.hits_perm h214).2
  have h412 := (F.hits_perm h142).1
  have h421 := (F.hits_perm h241).1
  have h314 := (F.hits_perm h134).1
  have h143 := (F.hits_perm h134).2
  have h341 := (F.hits_perm h314).2
  have h413 := (F.hits_perm h143).1
  have h431 := (F.hits_perm h341).1
  have h324 := (F.hits_perm h234).1
  have h243 := (F.hits_perm h234).2
  have h342 := (F.hits_perm h324).2
  have h423 := (F.hits_perm h243).1
  have h432 := (F.hits_perm h342).1
  apply exclude (F.o (some 0) (some 1) (some 2) (some 3)) (F.o (some 0) (some 1) (some 2) (some 4)) (F.o (some 0) (some 1) (some 2) none) (F.o (some 0) (some 1) (some 3) (some 4)) (F.o (some 0) (some 1) (some 3) none) (F.o (some 0) (some 1) (some 4) none) (F.o (some 0) (some 2) (some 3) (some 4)) (F.o (some 0) (some 2) (some 3) none) (F.o (some 0) (some 2) (some 4) none) (F.o (some 0) (some 3) (some 4) none) (F.o (some 1) (some 2) (some 3) (some 4)) (F.o (some 1) (some 2) (some 3) none) (F.o (some 1) (some 2) (some 4) none) (F.o (some 1) (some 3) (some 4) none) (F.o (some 2) (some 3) (some 4) none) (F.alpha 0 1 3) (F.alpha 0 1 2) (F.alpha 0 2 3) (F.alpha 0 2 2) (F.alpha 0 2 1) (F.alpha 0 3 3) (F.alpha 0 3 2) (F.alpha 0 3 1) (F.alpha 0 4 2) (F.alpha 0 4 1) (F.alpha 1 2 3) (F.alpha 1 2 2) (F.alpha 1 2 1) (F.alpha 1 3 3) (F.alpha 1 3 1) (F.alpha 1 3 0) (F.alpha 1 4 2) (F.alpha 1 4 0) (F.alpha 2 3 2) (F.alpha 2 3 1) (F.alpha 2 3 0) (F.alpha 2 4 2) (F.alpha 2 4 1) (F.alpha 2 4 0) (F.alpha 3 4 1) (F.alpha 3 4 0) (F.d 0 1) (F.d 0 2) (F.d 0 3) (F.d 0 4) (F.d 1 2) (F.d 1 3) (F.d 1 4) (F.d 2 3) (F.d 2 4) (F.d 3 4) (F.r 3) (F.r 2) (F.r 1) (F.r 0) (F.theta 0 1 2) (F.theta 0 1 3) (F.theta 0 1 4) (F.theta 0 2 3) (F.theta 0 2 4) (F.theta 0 3 4) (F.theta 1 0 2) (F.theta 1 0 3) (F.theta 1 0 4) (F.theta 1 2 3) (F.theta 1 2 4) (F.theta 1 3 4) (F.theta 2 0 1) (F.theta 2 0 3) (F.theta 2 0 4) (F.theta 2 1 3) (F.theta 2 1 4) (F.theta 2 3 4) (F.theta 3 0 1) (F.theta 3 0 2) (F.theta 3 0 4) (F.theta 3 1 2) (F.theta 3 1 4) (F.theta 3 2 4) (F.theta 4 0 1) (F.theta 4 0 2) (F.theta 4 0 3) (F.theta 4 1 2) (F.theta 4 1 3) (F.theta 4 2 3)
  · exact (F.at_infinity (by decide) (by decide) (by decide)).mp F.ccw012
  · exact (F.circuit01234_4).1
  · exact (F.circuit01234_4).2
  · exact (F.circuit01234_3).1
  · exact (F.circuit01234_3).2
  · exact (F.circuit01234_2).1
  · exact (F.circuit01234_2).2
  · exact (F.circuit01234_1).1
  · exact (F.circuit01234_1).2
  · exact (F.circuit01234_0).1
  · exact (F.circuit01234_0).2
  · exact (F.circuit01235_4).1
  · exact (F.circuit01235_4).2
  · exact (F.circuit01235_3).1
  · exact (F.circuit01235_3).2
  · exact (F.circuit01235_2).1
  · exact (F.circuit01235_2).2
  · exact (F.circuit01235_1).1
  · exact (F.circuit01235_1).2
  · exact (F.circuit01235_0).1
  · exact (F.circuit01235_0).2
  · exact (F.circuit01245_4).1
  · exact (F.circuit01245_4).2
  · exact (F.circuit01245_3).1
  · exact (F.circuit01245_3).2
  · exact (F.circuit01245_2).1
  · exact (F.circuit01245_2).2
  · exact (F.circuit01245_1).1
  · exact (F.circuit01245_1).2
  · exact (F.circuit01245_0).1
  · exact (F.circuit01245_0).2
  · exact (F.circuit01345_4).1
  · exact (F.circuit01345_4).2
  · exact (F.circuit01345_3).1
  · exact (F.circuit01345_3).2
  · exact (F.circuit01345_2).1
  · exact (F.circuit01345_2).2
  · exact (F.circuit01345_1).1
  · exact (F.circuit01345_1).2
  · exact (F.circuit01345_0).1
  · exact (F.circuit01345_0).2
  · exact (F.circuit02345_4).1
  · exact (F.circuit02345_4).2
  · exact (F.circuit02345_3).1
  · exact (F.circuit02345_3).2
  · exact (F.circuit02345_2).1
  · exact (F.circuit02345_2).2
  · exact (F.circuit02345_1).1
  · exact (F.circuit02345_1).2
  · exact (F.circuit02345_0).1
  · exact (F.circuit02345_0).2
  · exact (F.circuit12345_4).1
  · exact (F.circuit12345_4).2
  · exact (F.circuit12345_3).1
  · exact (F.circuit12345_3).2
  · exact (F.circuit12345_2).1
  · exact (F.circuit12345_2).2
  · exact (F.circuit12345_1).1
  · exact (F.circuit12345_1).2
  · exact (F.circuit12345_0).1
  · exact (F.circuit12345_0).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp01).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp01).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp02).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp02).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp03).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp03).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp04).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp04).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp05).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp05).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp12).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp12).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp13).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp13).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp14).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp14).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp15).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp15).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp23).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp23).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp24).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp24).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp25).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp25).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp34).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp34).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp35).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp35).2
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp45).1
  · simpa only [ne_eq,eq_iff_iff,not_not] using (F.gp45).2
  · exact F.d_pos (i := 0) (j := 1) (by decide)
  · exact F.d_pos (i := 0) (j := 2) (by decide)
  · exact F.d_pos (i := 0) (j := 3) (by decide)
  · exact F.d_pos (i := 0) (j := 4) (by decide)
  · exact F.d_pos (i := 1) (j := 2) (by decide)
  · exact F.d_pos (i := 1) (j := 3) (by decide)
  · exact F.d_pos (i := 1) (j := 4) (by decide)
  · exact F.d_pos (i := 2) (j := 3) (by decide)
  · exact F.d_pos (i := 2) (j := 4) (by decide)
  · exact F.d_pos (i := 3) (j := 4) (by decide)
  · exact F.d01
  · exact ⟨F.r_increasing.injective.ne (by decide : (3 : Fin 4) ≠ 2), F.r_increasing.injective.ne (by decide : (3 : Fin 4) ≠ 1), F.r_increasing.injective.ne (by decide : (3 : Fin 4) ≠ 0), F.r_increasing.injective.ne (by decide : (2 : Fin 4) ≠ 1), F.r_increasing.injective.ne (by decide : (2 : Fin 4) ≠ 0), F.r_increasing.injective.ne (by decide : (1 : Fin 4) ≠ 0)⟩
  · exact F.chord h012
  · exact F.chord h021
  · exact F.chord h120
  · exact F.chord h013
  · exact F.chord h031
  · exact F.chord h130
  · exact F.chord h014
  · exact F.chord h041
  · exact F.chord h140
  · exact F.chord h023
  · exact F.chord h032
  · exact F.chord h230
  · exact F.chord h024
  · exact F.chord h042
  · exact F.chord h240
  · exact F.chord h034
  · exact F.chord h043
  · exact F.chord h340
  · exact F.chord h123
  · exact F.chord h132
  · exact F.chord h231
  · exact F.chord h124
  · exact F.chord h142
  · exact F.chord h241
  · exact F.chord h134
  · exact F.chord h143
  · exact F.chord h341
  · exact F.chord h234
  · exact F.chord h243
  · exact F.chord h342
  · simpa only [F.at_infinity (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide), not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h012 h013 (by decide))
  · simpa only [F.at_infinity (i := 0) (j := 1) (k := 4) (by decide) (by decide) (by decide), not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h012 h014 (by decide))
  · simpa only [F.at_infinity (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.ord0132, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h013 h012 (by decide))
  · simpa only [F.at_infinity (i := 0) (j := 1) (k := 4) (by decide) (by decide) (by decide), not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h013 h014 (by decide))
  · simpa only [F.d_symm 2 1, F.at_infinity (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.ord0213, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h021 h023 (by decide))
  · simpa only [F.d_symm 2 1, F.at_infinity (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.ord0214, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h021 h024 (by decide))
  · simpa only [F.at_infinity (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide), not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h023 h024 (by decide))
  · simpa only [F.d_symm 3 1, F.at_infinity (i := 0) (j := 3) (k := 2) (by decide) (by decide) (by decide), F.ord0312, F.ord0325, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h031 h032 (by decide))
  · simpa only [F.d_symm 3 1, F.at_infinity (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord0314, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h031 h034 (by decide))
  · simpa only [F.d_symm 3 2, F.at_infinity (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord0324, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h032 h034 (by decide))
  · simpa only [F.d_symm 4 1, F.at_infinity (i := 0) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord0412, F.ord0425, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h041 h042 (by decide))
  · simpa only [F.d_symm 4 1, F.at_infinity (i := 0) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord0413, F.ord0435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h041 h043 (by decide))
  · simpa only [F.d_symm 4 2, F.at_infinity (i := 0) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord0423, F.ord0435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h042 h043 (by decide))
  · simpa only [F.d_symm 4 3, F.at_infinity (i := 0) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord0432, F.ord0425, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h043 h042 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 2 0, F.at_infinity (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.ord1203, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h120 h123 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 2 0, F.at_infinity (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.ord1204, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h120 h124 (by decide))
  · simpa only [F.at_infinity (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.ord1243, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h124 h123 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 3 0, F.at_infinity (i := 1) (j := 3) (k := 2) (by decide) (by decide) (by decide), F.ord1302, F.ord1325, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h130 h132 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 3 0, F.at_infinity (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord1304, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h130 h134 (by decide))
  · simpa only [F.d_symm 3 2, F.at_infinity (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord1324, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h132 h134 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 4 0, F.at_infinity (i := 1) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord1402, F.ord1425, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h140 h142 (by decide))
  · simpa only [F.d_symm 1 0, F.d_symm 4 0, F.at_infinity (i := 1) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord1403, F.ord1435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h140 h143 (by decide))
  · simpa only [F.d_symm 4 2, F.at_infinity (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord1420, F.ord1405, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h142 h140 (by decide))
  · simpa only [F.d_symm 4 2, F.at_infinity (i := 1) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord1423, F.ord1435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h142 h143 (by decide))
  · simpa only [F.d_symm 2 0, F.d_symm 3 0, F.at_infinity (i := 2) (j := 3) (k := 1) (by decide) (by decide) (by decide), F.ord2301, F.ord2315, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h230 h231 (by decide))
  · simpa only [F.d_symm 2 0, F.d_symm 3 0, F.at_infinity (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord2304, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h230 h234 (by decide))
  · simpa only [F.d_symm 2 1, F.d_symm 3 1, F.at_infinity (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.ord2314, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h231 h234 (by decide))
  · simpa only [F.d_symm 2 0, F.d_symm 4 0, F.at_infinity (i := 2) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord2403, F.ord2435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h240 h243 (by decide))
  · simpa only [F.d_symm 2 1, F.d_symm 4 1, F.at_infinity (i := 2) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord2410, F.ord2405, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h241 h240 (by decide))
  · simpa only [F.d_symm 2 1, F.d_symm 4 1, F.at_infinity (i := 2) (j := 4) (k := 3) (by decide) (by decide) (by decide), F.ord2413, F.ord2435, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h241 h243 (by decide))
  · simpa only [F.d_symm 3 0, F.d_symm 4 0, F.at_infinity (i := 3) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord3401, F.ord3415, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h340 h341 (by decide))
  · simpa only [F.d_symm 3 0, F.d_symm 4 0, F.at_infinity (i := 3) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord3402, F.ord3425, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h340 h342 (by decide))
  · simpa only [F.d_symm 3 1, F.d_symm 4 1, F.at_infinity (i := 3) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord3412, F.ord3425, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h341 h342 (by decide))
  · simpa only [F.d_symm 3 2, F.d_symm 4 2, F.at_infinity (i := 3) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord3421, F.ord3415, not_not] using (F.incircle (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h342 h341 (by decide))
  · exact F.r_increasing (by decide)
  · exact F.r_increasing (by decide)
  · exact F.r_increasing (by decide)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 1) (F.p 2) (F.p.injective.ne (by decide))
    change F.theta 1 0 2 + F.theta 2 1 0 + F.theta 0 2 1 = 1 at H
    rw [F.theta_symm 2 1 0, F.theta_symm 0 2 1] at H
    linarith only [H]
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 3).1
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 3).2
  · simpa only [F.d_symm 1 0, F.d_symm 2 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h120)
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 3).1
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 3).2
  · simpa only [F.d_symm 2 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h021)
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 3).1
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 3).2
  · exact (F.opposite (by decide) (by decide) (by decide) h012)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 1) (F.p 3) (F.p.injective.ne (by decide))
    change F.theta 1 0 3 + F.theta 3 1 0 + F.theta 0 3 1 = 1 at H
    rw [F.theta_symm 3 1 0, F.theta_symm 0 3 1] at H
    linarith only [H]
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 3).1
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 3).2
  · simpa only [F.d_symm 1 0, F.d_symm 3 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h130)
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 3).1
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 3).2
  · simpa only [F.d_symm 3 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h031)
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 3).1
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 3).2
  · exact (F.opposite (by decide) (by decide) (by decide) h013)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 1) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 1 0 4 + F.theta 4 1 0 + F.theta 0 4 1 = 1 at H
    rw [F.theta_symm 4 1 0, F.theta_symm 0 4 1] at H
    linarith only [H]
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 2).1
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 2).2
  · simpa only [F.d_symm 1 0, F.d_symm 4 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h140)
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 2).1
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 2).2
  · simpa only [F.d_symm 4 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h041)
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 2).1
  · exact (F.alpha_range (i := 0) (j := 1) (by decide) 2).2
  · exact (F.opposite (by decide) (by decide) (by decide) h014)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 2) (F.p 3) (F.p.injective.ne (by decide))
    change F.theta 2 0 3 + F.theta 3 2 0 + F.theta 0 3 2 = 1 at H
    rw [F.theta_symm 3 2 0, F.theta_symm 0 3 2] at H
    linarith only [H]
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 2).1
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 2).2
  · simpa only [F.d_symm 2 0, F.d_symm 3 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h230)
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 2).1
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 2).2
  · simpa only [F.d_symm 3 2, not_not] using (F.opposite (by decide) (by decide) (by decide) h032)
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 2).1
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 2).2
  · exact (F.opposite (by decide) (by decide) (by decide) h023)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 2) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 2 0 4 + F.theta 4 2 0 + F.theta 0 4 2 = 1 at H
    rw [F.theta_symm 4 2 0, F.theta_symm 0 4 2] at H
    linarith only [H]
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 1).1
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 1).2
  · simpa only [F.d_symm 2 0, F.d_symm 4 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h240)
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 1).1
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 1).2
  · simpa only [F.d_symm 4 2, not_not] using (F.opposite (by decide) (by decide) (by decide) h042)
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 1).1
  · exact (F.alpha_range (i := 0) (j := 2) (by decide) 1).2
  · exact (F.opposite (by decide) (by decide) (by decide) h024)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 0) (F.p 3) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 3 0 4 + F.theta 4 3 0 + F.theta 0 4 3 = 1 at H
    rw [F.theta_symm 4 3 0, F.theta_symm 0 4 3] at H
    linarith only [H]
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 1).1
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 1).2
  · simpa only [F.d_symm 3 0, F.d_symm 4 0, not_not] using (F.opposite (by decide) (by decide) (by decide) h340)
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 1).1
  · exact (F.alpha_range (i := 0) (j := 4) (by decide) 1).2
  · simpa only [F.d_symm 4 3, not_not] using (F.opposite (by decide) (by decide) (by decide) h043)
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 1).1
  · exact (F.alpha_range (i := 0) (j := 3) (by decide) 1).2
  · exact (F.opposite (by decide) (by decide) (by decide) h034)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 1) (F.p 2) (F.p 3) (F.p.injective.ne (by decide))
    change F.theta 2 1 3 + F.theta 3 2 1 + F.theta 1 3 2 = 1 at H
    rw [F.theta_symm 3 2 1, F.theta_symm 1 3 2] at H
    linarith only [H]
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 1).1
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 1).2
  · simpa only [F.d_symm 2 1, F.d_symm 3 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h231)
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 1).1
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 1).2
  · simpa only [F.d_symm 3 2, not_not] using (F.opposite (by decide) (by decide) (by decide) h132)
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 1).1
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 1).2
  · exact (F.opposite (by decide) (by decide) (by decide) h123)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 1) (F.p 2) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 2 1 4 + F.theta 4 2 1 + F.theta 1 4 2 = 1 at H
    rw [F.theta_symm 4 2 1, F.theta_symm 1 4 2] at H
    linarith only [H]
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 2).1
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 2).2
  · simpa only [F.d_symm 2 1, F.d_symm 4 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h241)
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 2).1
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 2).2
  · simpa only [F.d_symm 4 2, not_not] using (F.opposite (by decide) (by decide) (by decide) h142)
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 2).1
  · exact (F.alpha_range (i := 1) (j := 2) (by decide) 2).2
  · exact (F.opposite (by decide) (by decide) (by decide) h124)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 1) (F.p 3) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 3 1 4 + F.theta 4 3 1 + F.theta 1 4 3 = 1 at H
    rw [F.theta_symm 4 3 1, F.theta_symm 1 4 3] at H
    linarith only [H]
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 0).1
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 0).2
  · simpa only [F.d_symm 3 1, F.d_symm 4 1, not_not] using (F.opposite (by decide) (by decide) (by decide) h341)
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 0).1
  · exact (F.alpha_range (i := 1) (j := 4) (by decide) 0).2
  · simpa only [F.d_symm 4 3, not_not] using (F.opposite (by decide) (by decide) (by decide) h143)
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 0).1
  · exact (F.alpha_range (i := 1) (j := 3) (by decide) 0).2
  · exact (F.opposite (by decide) (by decide) (by decide) h134)
  · have H := Erdos831.ArcGeometry.triangle_sum (F.p 2) (F.p 3) (F.p 4) (F.p.injective.ne (by decide))
    change F.theta 3 2 4 + F.theta 4 3 2 + F.theta 2 4 3 = 1 at H
    rw [F.theta_symm 4 3 2, F.theta_symm 2 4 3] at H
    linarith only [H]
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 0).1
  · exact (F.alpha_range (i := 3) (j := 4) (by decide) 0).2
  · simpa only [F.d_symm 3 2, F.d_symm 4 2, not_not] using (F.opposite (by decide) (by decide) (by decide) h342)
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 0).1
  · exact (F.alpha_range (i := 2) (j := 4) (by decide) 0).2
  · simpa only [F.d_symm 4 3, not_not] using (F.opposite (by decide) (by decide) (by decide) h243)
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 0).1
  · exact (F.alpha_range (i := 2) (j := 3) (by decide) 0).2
  · exact (F.opposite (by decide) (by decide) (by decide) h234)
  · simpa only [F.theta_symm 0 3 1, F.at_infinity (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 3) (k := 1) (by decide) (by decide) (by decide), F.ord0315, not_not] using (F.pencil (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 0 4 1, F.at_infinity (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord0415, not_not] using (F.pencil (i := 0) (j := 1) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 0 4 1, F.at_infinity (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord0415, not_not] using (F.pencil (i := 0) (j := 1) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 0 4 2, F.at_infinity (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 0) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord0425, not_not] using (F.pencil (i := 0) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 1 3 0, F.at_infinity (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 3) (k := 0) (by decide) (by decide) (by decide), F.ord1025, F.ord1305, not_not] using (F.pencil (i := 1) (j := 0) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 1 4 0, F.at_infinity (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord1025, F.ord1405, not_not] using (F.pencil (i := 1) (j := 0) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 1 4 0, F.at_infinity (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord1035, F.ord1405, not_not] using (F.pencil (i := 1) (j := 0) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 1 4 2, F.at_infinity (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 1) (j := 4) (k := 2) (by decide) (by decide) (by decide), F.ord1425, not_not] using (F.pencil (i := 1) (j := 2) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 2 3 0, F.at_infinity (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 3) (k := 0) (by decide) (by decide) (by decide), F.ord2015, F.ord2135, F.ord2305, not_not] using (F.pencil (i := 2) (j := 0) (k := 1) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 2 4 0, F.at_infinity (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 1) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord2015, F.ord2145, F.ord2405, not_not] using (F.pencil (i := 2) (j := 0) (k := 1) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 2 4 0, F.at_infinity (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord2035, F.ord2405, not_not] using (F.pencil (i := 2) (j := 0) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 2 4 1, F.at_infinity (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 2) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord2135, F.ord2415, not_not] using (F.pencil (i := 2) (j := 1) (k := 3) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 3 2 0, F.at_infinity (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 2) (k := 0) (by decide) (by decide) (by decide), F.ord3015, F.ord3125, F.ord3205, not_not] using (F.pencil (i := 3) (j := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 3 4 0, F.at_infinity (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 1) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord3015, F.ord3145, F.ord3405, not_not] using (F.pencil (i := 3) (j := 0) (k := 1) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 3 4 0, F.at_infinity (i := 3) (j := 0) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 4) (k := 0) (by decide) (by decide) (by decide), F.ord3025, F.ord3245, F.ord3405, not_not] using (F.pencil (i := 3) (j := 0) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 3 4 1, F.at_infinity (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 2) (k := 4) (by decide) (by decide) (by decide), F.at_infinity (i := 3) (j := 4) (k := 1) (by decide) (by decide) (by decide), F.ord3125, F.ord3245, F.ord3415, not_not] using (F.pencil (i := 3) (j := 1) (k := 2) (l := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 4 2 0, F.at_infinity (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 2) (k := 0) (by decide) (by decide) (by decide), F.ord4015, F.ord4125, F.ord4205, not_not] using (F.pencil (i := 4) (j := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 4 3 0, F.at_infinity (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 1) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 3) (k := 0) (by decide) (by decide) (by decide), F.ord4015, F.ord4135, F.ord4305, not_not] using (F.pencil (i := 4) (j := 0) (k := 1) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 4 3 0, F.at_infinity (i := 4) (j := 0) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 3) (k := 0) (by decide) (by decide) (by decide), F.ord4025, F.ord4235, F.ord4305, not_not] using (F.pencil (i := 4) (j := 0) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · simpa only [F.theta_symm 4 3 1, F.at_infinity (i := 4) (j := 1) (k := 2) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 2) (k := 3) (by decide) (by decide) (by decide), F.at_infinity (i := 4) (j := 3) (k := 1) (by decide) (by decide) (by decide), F.ord4125, F.ord4235, F.ord4315, not_not] using (F.pencil (i := 4) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) )
  · exact (F.same_radius_order h021 h120).1
  · exact (F.same_radius_order h120 h021).2
  · exact (F.same_radius_order h012 h120).1
  · exact (F.same_radius_order h120 h012).2
  · exact (F.same_radius_order h130 h120).1
  · exact (F.same_radius_order h120 h130).2
  · exact (F.same_radius_order h031 h120).1
  · exact (F.same_radius_order h120 h031).2
  · exact F.rank_angle_order (by decide) (by decide) h123
  · exact F.rank_angle_order (by decide) (by decide) h124
  · exact (F.same_radius_order h012 h021).1
  · exact (F.same_radius_order h021 h012).2
  · exact (F.same_radius_order h130 h021).1
  · exact (F.same_radius_order h021 h130).2
  · exact (F.same_radius_order h031 h021).1
  · exact (F.same_radius_order h021 h031).2
  · exact F.rank_angle_order (by decide) (by decide) h023
  · exact F.rank_angle_order (by decide) (by decide) h024
  · exact (F.same_radius_order h130 h012).1
  · exact (F.same_radius_order h012 h130).2
  · exact (F.same_radius_order h031 h012).1
  · exact (F.same_radius_order h012 h031).2
  · exact F.rank_angle_order (by decide) (by decide) h014
  · exact (F.same_radius_order h031 h130).1
  · exact (F.same_radius_order h130 h031).2
  · exact F.rank_angle_order (by decide) (by decide) h132
  · exact F.rank_angle_order (by decide) (by decide) h134
  · exact F.rank_angle_order (by decide) (by decide) h032
  · exact F.rank_angle_order (by decide) (by decide) h034
  · exact (F.same_radius_order h041 h140).1
  · exact (F.same_radius_order h140 h041).2
  · exact (F.same_radius_order h014 h140).1
  · exact (F.same_radius_order h140 h014).2
  · exact (F.same_radius_order h230 h140).1
  · exact (F.same_radius_order h140 h230).2
  · exact (F.same_radius_order h032 h140).1
  · exact (F.same_radius_order h140 h032).2
  · exact (F.same_radius_order h023 h140).1
  · exact (F.same_radius_order h140 h023).2
  · exact (F.same_radius_order h241 h140).1
  · exact (F.same_radius_order h140 h241).2
  · exact (F.same_radius_order h124 h140).1
  · exact (F.same_radius_order h140 h124).2
  · exact F.rank_angle_order (by decide) (by decide) h143
  · exact (F.same_radius_order h014 h041).1
  · exact (F.same_radius_order h041 h014).2
  · exact (F.same_radius_order h230 h041).1
  · exact (F.same_radius_order h041 h230).2
  · exact (F.same_radius_order h032 h041).1
  · exact (F.same_radius_order h041 h032).2
  · exact (F.same_radius_order h023 h041).1
  · exact (F.same_radius_order h041 h023).2
  · exact F.rank_angle_order (by decide) (by decide) h042
  · exact (F.same_radius_order h241 h041).1
  · exact (F.same_radius_order h041 h241).2
  · exact (F.same_radius_order h124 h041).1
  · exact (F.same_radius_order h041 h124).2
  · exact (F.same_radius_order h230 h014).1
  · exact (F.same_radius_order h014 h230).2
  · exact (F.same_radius_order h032 h014).1
  · exact (F.same_radius_order h014 h032).2
  · exact (F.same_radius_order h023 h014).1
  · exact (F.same_radius_order h014 h023).2
  · exact (F.same_radius_order h241 h014).1
  · exact (F.same_radius_order h014 h241).2
  · exact (F.same_radius_order h124 h014).1
  · exact (F.same_radius_order h014 h124).2
  · exact (F.same_radius_order h032 h230).1
  · exact (F.same_radius_order h230 h032).2
  · exact (F.same_radius_order h023 h230).1
  · exact (F.same_radius_order h230 h023).2
  · exact F.rank_angle_order (by decide) (by decide) h231
  · exact (F.same_radius_order h241 h230).1
  · exact (F.same_radius_order h230 h241).2
  · exact (F.same_radius_order h124 h230).1
  · exact (F.same_radius_order h230 h124).2
  · exact F.rank_angle_order (by decide) (by decide) h234
  · exact (F.same_radius_order h023 h032).1
  · exact (F.same_radius_order h032 h023).2
  · exact F.rank_angle_order (by decide) (by decide) h034
  · exact (F.same_radius_order h241 h032).1
  · exact (F.same_radius_order h032 h241).2
  · exact (F.same_radius_order h124 h032).1
  · exact (F.same_radius_order h032 h124).2
  · exact F.rank_angle_order (by decide) (by decide) h024
  · exact (F.same_radius_order h241 h023).1
  · exact (F.same_radius_order h023 h241).2
  · exact (F.same_radius_order h124 h023).1
  · exact (F.same_radius_order h023 h124).2
  · exact (F.same_radius_order h042 h240).1
  · exact (F.same_radius_order h240 h042).2
  · exact (F.same_radius_order h024 h240).1
  · exact (F.same_radius_order h240 h024).2
  · exact (F.same_radius_order h340 h240).1
  · exact (F.same_radius_order h240 h340).2
  · exact (F.same_radius_order h034 h240).1
  · exact (F.same_radius_order h240 h034).2
  · exact (F.same_radius_order h231 h240).1
  · exact (F.same_radius_order h240 h231).2
  · exact (F.same_radius_order h132 h240).1
  · exact (F.same_radius_order h240 h132).2
  · exact (F.same_radius_order h123 h240).1
  · exact (F.same_radius_order h240 h123).2
  · exact F.rank_angle_order (by decide) (by decide) h240
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h240).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h123).2⟩
  · exact F.rank_angle_order (by decide) (by decide) h243
  · exact (F.same_radius_order h024 h042).1
  · exact (F.same_radius_order h042 h024).2
  · exact (F.same_radius_order h340 h042).1
  · exact (F.same_radius_order h042 h340).2
  · exact (F.same_radius_order h034 h042).1
  · exact (F.same_radius_order h042 h034).2
  · exact (F.same_radius_order h231 h042).1
  · exact (F.same_radius_order h042 h231).2
  · exact (F.same_radius_order h132 h042).1
  · exact (F.same_radius_order h042 h132).2
  · exact (F.same_radius_order h123 h042).1
  · exact (F.same_radius_order h042 h123).2
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h042).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h042 h240).2⟩
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h042).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h042 h123).2⟩
  · exact (F.same_radius_order h340 h024).1
  · exact (F.same_radius_order h024 h340).2
  · exact (F.same_radius_order h034 h024).1
  · exact (F.same_radius_order h024 h034).2
  · exact (F.same_radius_order h231 h024).1
  · exact (F.same_radius_order h024 h231).2
  · exact (F.same_radius_order h132 h024).1
  · exact (F.same_radius_order h024 h132).2
  · exact (F.same_radius_order h123 h024).1
  · exact (F.same_radius_order h024 h123).2
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h024).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h024 h240).2⟩
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h024).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h024 h123).2⟩
  · exact (F.same_radius_order h034 h340).1
  · exact (F.same_radius_order h340 h034).2
  · exact (F.same_radius_order h231 h340).1
  · exact (F.same_radius_order h340 h231).2
  · exact (F.same_radius_order h132 h340).1
  · exact (F.same_radius_order h340 h132).2
  · exact (F.same_radius_order h123 h340).1
  · exact (F.same_radius_order h340 h123).2
  · exact F.rank_angle_order (by decide) (by decide) h341
  · exact (F.same_radius_order h231 h034).1
  · exact (F.same_radius_order h034 h231).2
  · exact (F.same_radius_order h132 h034).1
  · exact (F.same_radius_order h034 h132).2
  · exact (F.same_radius_order h123 h034).1
  · exact (F.same_radius_order h034 h123).2
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h034).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h034 h240).2⟩
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h034).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h034 h123).2⟩
  · exact (F.same_radius_order h132 h231).1
  · exact (F.same_radius_order h231 h132).2
  · exact (F.same_radius_order h123 h231).1
  · exact (F.same_radius_order h231 h123).2
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h231).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h231 h240).2⟩
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h231).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h231 h123).2⟩
  · exact F.rank_angle_order (by decide) (by decide) h234
  · exact (F.same_radius_order h123 h132).1
  · exact (F.same_radius_order h132 h123).2
  · exact F.rank_angle_order (by decide) (by decide) h134
  · exact ⟨(F.crossed_order (by decide : (1 : Fin 4) < 2) h240 h123).1, (F.crossed_order (by decide : (1 : Fin 4) < 2) h123 h240).2⟩
  · exact F.rank_angle_order (by decide) (by decide) h123
  · exact (F.same_radius_order h124 h241).1
  · exact (F.same_radius_order h241 h124).2
  · exact F.rank_angle_order (by decide) (by decide) h243
  · exact (F.same_radius_order h143 h341).1
  · exact (F.same_radius_order h341 h143).2
  · exact (F.same_radius_order h134 h341).1
  · exact (F.same_radius_order h341 h134).2
  · exact (F.same_radius_order h243 h341).1
  · exact (F.same_radius_order h341 h243).2
  · exact (F.same_radius_order h234 h341).1
  · exact (F.same_radius_order h341 h234).2
  · exact (F.same_radius_order h134 h143).1
  · exact (F.same_radius_order h143 h134).2
  · exact (F.same_radius_order h243 h143).1
  · exact (F.same_radius_order h143 h243).2
  · exact (F.same_radius_order h234 h143).1
  · exact (F.same_radius_order h143 h234).2
  · exact (F.same_radius_order h243 h134).1
  · exact (F.same_radius_order h134 h243).2
  · exact (F.same_radius_order h234 h134).1
  · exact (F.same_radius_order h134 h234).2
  · exact (F.same_radius_order h234 h243).1
  · exact (F.same_radius_order h243 h234).2
#print axioms eliminate_0011222133_3210

set_option maxHeartbeats 16000000 in
private theorem arithmetic : ∀
      (v_o0123 v_o0124 v_o0125 v_o0134 v_o0135 v_o0145 v_o0234 v_o0235 v_o0245 v_o0345 v_o1234 v_o1235 v_o1245 v_o1345 v_o2345 : Prop)
      (v_a01_0 v_a01_1 v_a02_0 v_a02_1 v_a02_2 v_a03_0 v_a03_1 v_a03_2 v_a04_1 v_a04_2 v_a12_0 v_a12_1 v_a12_2 v_a13_0 v_a13_2 v_a13_3 v_a14_1 v_a14_3 v_a23_1 v_a23_2 v_a23_3 v_a24_1 v_a24_2 v_a24_3 v_a34_2 v_a34_3 v_d01 v_d02 v_d03 v_d04 v_d12 v_d13 v_d14 v_d23 v_d24 v_d34 v_r0 v_r1 v_r2 v_r3 v_t012 v_t013 v_t014 v_t023 v_t024 v_t034 v_t102 v_t103 v_t104 v_t123 v_t124 v_t134 v_t201 v_t203 v_t204 v_t213 v_t214 v_t234 v_t301 v_t302 v_t304 v_t312 v_t314 v_t324 v_t401 v_t402 v_t403 v_t412 v_t413 v_t423 : ℝ),
      (¬ v_o0125) →
      (v_o1234 ∨ (¬ v_o0234) ∨ v_o0134 ∨ (¬ v_o0124)) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124))) →
      (v_o1234 ∨ (¬ v_o0234) ∨ v_o0134 ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ v_o0123)) →
      (v_o1234 ∨ (¬ v_o0234) ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ (¬ v_o0234)) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      (v_o1234 ∨ v_o0134 ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ v_o1234) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      ((¬ v_o0234) ∨ v_o0134 ∨ (¬ v_o0124) ∨ v_o0123) →
      ((¬ (¬ v_o0234)) ∨ (¬ v_o0134) ∨ (¬ (¬ v_o0124)) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ (¬ v_o0235) ∨ v_o0135 ∨ (¬ v_o0125)) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125))) →
      (v_o1235 ∨ (¬ v_o0235) ∨ v_o0135 ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ (¬ v_o0235) ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ (¬ v_o0235)) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      (v_o1235 ∨ v_o0135 ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ v_o1235) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      ((¬ v_o0235) ∨ v_o0135 ∨ (¬ v_o0125) ∨ v_o0123) →
      ((¬ (¬ v_o0235)) ∨ (¬ v_o0135) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0123)) →
      (v_o1245 ∨ (¬ v_o0245) ∨ v_o0145 ∨ (¬ v_o0125)) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125))) →
      (v_o1245 ∨ (¬ v_o0245) ∨ v_o0145 ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ v_o0124)) →
      (v_o1245 ∨ (¬ v_o0245) ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ (¬ v_o0245)) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      (v_o1245 ∨ v_o0145 ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ v_o1245) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      ((¬ v_o0245) ∨ v_o0145 ∨ (¬ v_o0125) ∨ v_o0124) →
      ((¬ (¬ v_o0245)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0125)) ∨ (¬ v_o0124)) →
      (v_o1345 ∨ (¬ v_o0345) ∨ v_o0145 ∨ (¬ v_o0135)) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135))) →
      (v_o1345 ∨ (¬ v_o0345) ∨ v_o0145 ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ v_o0134)) →
      (v_o1345 ∨ (¬ v_o0345) ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ (¬ v_o0345)) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      (v_o1345 ∨ v_o0145 ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ v_o1345) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      ((¬ v_o0345) ∨ v_o0145 ∨ (¬ v_o0135) ∨ v_o0134) →
      ((¬ (¬ v_o0345)) ∨ (¬ v_o0145) ∨ (¬ (¬ v_o0135)) ∨ (¬ v_o0134)) →
      (v_o2345 ∨ (¬ v_o0345) ∨ v_o0245 ∨ (¬ v_o0235)) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235))) →
      (v_o2345 ∨ (¬ v_o0345) ∨ v_o0245 ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ (¬ v_o0345) ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o0345)) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ v_o0245 ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ v_o2345) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      ((¬ v_o0345) ∨ v_o0245 ∨ (¬ v_o0235) ∨ v_o0234) →
      ((¬ (¬ v_o0345)) ∨ (¬ v_o0245) ∨ (¬ (¬ v_o0235)) ∨ (¬ v_o0234)) →
      (v_o2345 ∨ (¬ v_o1345) ∨ v_o1245 ∨ (¬ v_o1235)) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235))) →
      (v_o2345 ∨ (¬ v_o1345) ∨ v_o1245 ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ v_o1234)) →
      (v_o2345 ∨ (¬ v_o1345) ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ (¬ v_o1345)) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      (v_o2345 ∨ v_o1245 ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ v_o2345) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      ((¬ v_o1345) ∨ v_o1245 ∨ (¬ v_o1235) ∨ v_o1234) →
      ((¬ (¬ v_o1345)) ∨ (¬ v_o1245) ∨ (¬ (¬ v_o1235)) ∨ (¬ v_o1234)) →
      ((v_o0123 ↔ v_o0145) ∨ ((v_o0124 ≠ v_o0135)) ∨ (v_o0125 ↔ v_o0134)) →
      ((¬ (v_o0123 ↔ v_o0145)) ∨ (¬ ((v_o0124 ≠ v_o0135))) ∨ (¬ (v_o0125 ↔ v_o0134))) →
      (((¬ v_o0123) ↔ v_o0245) ∨ (((¬ v_o0124) ≠ v_o0235)) ∨ ((¬ v_o0125) ↔ v_o0234)) →
      ((¬ ((¬ v_o0123) ↔ v_o0245)) ∨ (¬ (((¬ v_o0124) ≠ v_o0235))) ∨ (¬ ((¬ v_o0125) ↔ v_o0234))) →
      ((v_o0123 ↔ v_o0345) ∨ (((¬ v_o0134) ≠ (¬ v_o0235))) ∨ ((¬ v_o0135) ↔ (¬ v_o0234))) →
      ((¬ (v_o0123 ↔ v_o0345)) ∨ (¬ (((¬ v_o0134) ≠ (¬ v_o0235)))) ∨ (¬ ((¬ v_o0135) ↔ (¬ v_o0234)))) →
      ((v_o0124 ↔ (¬ v_o0345)) ∨ ((v_o0134 ≠ (¬ v_o0245))) ∨ ((¬ v_o0145) ↔ v_o0234)) →
      ((¬ (v_o0124 ↔ (¬ v_o0345))) ∨ (¬ ((v_o0134 ≠ (¬ v_o0245)))) ∨ (¬ ((¬ v_o0145) ↔ v_o0234))) →
      ((v_o0125 ↔ v_o0345) ∨ ((v_o0135 ≠ v_o0245)) ∨ (v_o0145 ↔ v_o0235)) →
      ((¬ (v_o0125 ↔ v_o0345)) ∨ (¬ ((v_o0135 ≠ v_o0245))) ∨ (¬ (v_o0145 ↔ v_o0235))) →
      ((v_o0123 ↔ v_o1245) ∨ ((v_o0124 ≠ v_o1235)) ∨ (v_o0125 ↔ v_o1234)) →
      ((¬ (v_o0123 ↔ v_o1245)) ∨ (¬ ((v_o0124 ≠ v_o1235))) ∨ (¬ (v_o0125 ↔ v_o1234))) →
      (((¬ v_o0123) ↔ v_o1345) ∨ ((v_o0134 ≠ (¬ v_o1235))) ∨ (v_o0135 ↔ (¬ v_o1234))) →
      ((¬ ((¬ v_o0123) ↔ v_o1345)) ∨ (¬ ((v_o0134 ≠ (¬ v_o1235)))) ∨ (¬ (v_o0135 ↔ (¬ v_o1234)))) →
      (((¬ v_o0124) ↔ (¬ v_o1345)) ∨ (((¬ v_o0134) ≠ (¬ v_o1245))) ∨ (v_o0145 ↔ v_o1234)) →
      ((¬ ((¬ v_o0124) ↔ (¬ v_o1345))) ∨ (¬ (((¬ v_o0134) ≠ (¬ v_o1245)))) ∨ (¬ (v_o0145 ↔ v_o1234))) →
      (((¬ v_o0125) ↔ v_o1345) ∨ (((¬ v_o0135) ≠ v_o1245)) ∨ ((¬ v_o0145) ↔ v_o1235)) →
      ((¬ ((¬ v_o0125) ↔ v_o1345)) ∨ (¬ (((¬ v_o0135) ≠ v_o1245))) ∨ (¬ ((¬ v_o0145) ↔ v_o1235))) →
      ((v_o0123 ↔ v_o2345) ∨ ((v_o0234 ≠ v_o1235)) ∨ (v_o0235 ↔ v_o1234)) →
      ((¬ (v_o0123 ↔ v_o2345)) ∨ (¬ ((v_o0234 ≠ v_o1235))) ∨ (¬ (v_o0235 ↔ v_o1234))) →
      ((v_o0124 ↔ (¬ v_o2345)) ∨ (((¬ v_o0234) ≠ v_o1245)) ∨ (v_o0245 ↔ (¬ v_o1234))) →
      ((¬ (v_o0124 ↔ (¬ v_o2345))) ∨ (¬ (((¬ v_o0234) ≠ v_o1245))) ∨ (¬ (v_o0245 ↔ (¬ v_o1234)))) →
      ((v_o0125 ↔ v_o2345) ∨ (((¬ v_o0235) ≠ (¬ v_o1245))) ∨ ((¬ v_o0245) ↔ (¬ v_o1235))) →
      ((¬ (v_o0125 ↔ v_o2345)) ∨ (¬ (((¬ v_o0235) ≠ (¬ v_o1245)))) ∨ (¬ ((¬ v_o0245) ↔ (¬ v_o1235)))) →
      ((v_o0134 ↔ v_o2345) ∨ ((v_o0234 ≠ v_o1345)) ∨ (v_o0345 ↔ v_o1234)) →
      ((¬ (v_o0134 ↔ v_o2345)) ∨ (¬ ((v_o0234 ≠ v_o1345))) ∨ (¬ (v_o0345 ↔ v_o1234))) →
      ((v_o0135 ↔ (¬ v_o2345)) ∨ ((v_o0235 ≠ (¬ v_o1345))) ∨ ((¬ v_o0345) ↔ v_o1235)) →
      ((¬ (v_o0135 ↔ (¬ v_o2345))) ∨ (¬ ((v_o0235 ≠ (¬ v_o1345)))) ∨ (¬ ((¬ v_o0345) ↔ v_o1235))) →
      ((v_o0145 ↔ v_o2345) ∨ ((v_o0245 ≠ v_o1345)) ∨ (v_o0345 ↔ v_o1245)) →
      ((¬ (v_o0145 ↔ v_o2345)) ∨ (¬ ((v_o0245 ≠ v_o1345))) ∨ (¬ (v_o0345 ↔ v_o1245))) →
      (v_d01 > (0 : ℝ)) →
      (v_d02 > (0 : ℝ)) →
      (v_d03 > (0 : ℝ)) →
      (v_d04 > (0 : ℝ)) →
      (v_d12 > (0 : ℝ)) →
      (v_d13 > (0 : ℝ)) →
      (v_d14 > (0 : ℝ)) →
      (v_d23 > (0 : ℝ)) →
      (v_d24 > (0 : ℝ)) →
      (v_d34 > (0 : ℝ)) →
      (v_d01 = (1 : ℝ)) →
      ((v_r0 ≠ v_r1) ∧ (v_r0 ≠ v_r2) ∧ (v_r0 ≠ v_r3) ∧ (v_r1 ≠ v_r2) ∧ (v_r1 ≠ v_r3) ∧ (v_r2 ≠ v_r3)) →
      (((4 : ℝ) * v_r0) ≥ v_d01) →
      (((4 : ℝ) * v_r0) ≥ v_d02) →
      (((4 : ℝ) * v_r0) ≥ v_d12) →
      (((4 : ℝ) * v_r0) ≥ v_d01) →
      (((4 : ℝ) * v_r0) ≥ v_d03) →
      (((4 : ℝ) * v_r0) ≥ v_d13) →
      (((4 : ℝ) * v_r1) ≥ v_d01) →
      (((4 : ℝ) * v_r1) ≥ v_d04) →
      (((4 : ℝ) * v_r1) ≥ v_d14) →
      (((4 : ℝ) * v_r1) ≥ v_d02) →
      (((4 : ℝ) * v_r1) ≥ v_d03) →
      (((4 : ℝ) * v_r1) ≥ v_d23) →
      (((4 : ℝ) * v_r2) ≥ v_d02) →
      (((4 : ℝ) * v_r2) ≥ v_d04) →
      (((4 : ℝ) * v_r2) ≥ v_d24) →
      (((4 : ℝ) * v_r2) ≥ v_d03) →
      (((4 : ℝ) * v_r2) ≥ v_d04) →
      (((4 : ℝ) * v_r2) ≥ v_d34) →
      (((4 : ℝ) * v_r2) ≥ v_d12) →
      (((4 : ℝ) * v_r2) ≥ v_d13) →
      (((4 : ℝ) * v_r2) ≥ v_d23) →
      (((4 : ℝ) * v_r1) ≥ v_d12) →
      (((4 : ℝ) * v_r1) ≥ v_d14) →
      (((4 : ℝ) * v_r1) ≥ v_d24) →
      (((4 : ℝ) * v_r3) ≥ v_d13) →
      (((4 : ℝ) * v_r3) ≥ v_d14) →
      (((4 : ℝ) * v_r3) ≥ v_d34) →
      (((4 : ℝ) * v_r3) ≥ v_d23) →
      (((4 : ℝ) * v_r3) ≥ v_d24) →
      (((4 : ℝ) * v_r3) ≥ v_d34) →
      (((((v_d02 + v_d12) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d12) - v_d01) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o0135)))) →
      (((((v_d02 + v_d12) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d12) - v_d01) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o0145)))) →
      (((((v_d03 + v_d13) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d13) - v_d01) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ v_o0125)))) →
      (((((v_d03 + v_d13) - v_d01) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d13) - v_d01) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o0145)))) →
      (((((v_d01 + v_d12) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d12) - v_d02) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ v_o0235)))) →
      (((((v_d01 + v_d12) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d12) - v_d02) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ v_o0245)))) →
      (((((v_d03 + v_d23) - v_d02) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d23) - v_d02) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o0245)))) →
      (((((v_d01 + v_d13) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d13) - v_d03) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ (¬ v_o0235))))) →
      (((((v_d01 + v_d13) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d13) - v_d03) > (0 : ℝ)) ↔ ((¬ v_o0134) ↔ (¬ v_o0345)))) →
      (((((v_d02 + v_d23) - v_d03) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d23) - v_d03) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ v_o0345)))) →
      (((((v_d01 + v_d14) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d14) - v_d04) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ (¬ v_o0245))))) →
      (((((v_d01 + v_d14) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d14) - v_d04) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ (¬ v_o0345))))) →
      (((((v_d02 + v_d24) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d24) - v_d04) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ (¬ v_o0345))))) →
      (((((v_d03 + v_d34) - v_d04) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d34) - v_d04) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ (¬ v_o0245))))) →
      (((((v_d01 + v_d02) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d02) - v_d12) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o1235)))) →
      (((((v_d01 + v_d02) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d02) - v_d12) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o1245)))) →
      (((((v_d14 + v_d24) - v_d12) ≠ (0 : ℝ))) ∧ ((((v_d14 + v_d24) - v_d12) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1235)))) →
      (((((v_d01 + v_d03) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d03) - v_d13) > (0 : ℝ)) ↔ ((¬ v_o0123) ↔ (¬ (¬ v_o1235))))) →
      (((((v_d01 + v_d03) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d03) - v_d13) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o1345)))) →
      (((((v_d12 + v_d23) - v_d13) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d23) - v_d13) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1345)))) →
      (((((v_d01 + v_d04) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d04) - v_d14) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ (¬ v_o1245))))) →
      (((((v_d01 + v_d04) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d01 + v_d04) - v_d14) > (0 : ℝ)) ↔ ((¬ v_o0134) ↔ (¬ (¬ v_o1345))))) →
      (((((v_d12 + v_d24) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d24) - v_d14) > (0 : ℝ)) ↔ (v_o0124 ↔ (¬ v_o0145)))) →
      (((((v_d12 + v_d24) - v_d14) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d24) - v_d14) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ (¬ v_o1345))))) →
      (((((v_d02 + v_d03) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d03) - v_d23) > (0 : ℝ)) ↔ (v_o0123 ↔ (¬ v_o1235)))) →
      (((((v_d02 + v_d03) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d03) - v_d23) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o2345)))) →
      (((((v_d12 + v_d13) - v_d23) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d13) - v_d23) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ v_o2345)))) →
      (((((v_d02 + v_d04) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d02 + v_d04) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o0234) ↔ (¬ (¬ v_o2345))))) →
      (((((v_d12 + v_d14) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d14) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o0124) ↔ (¬ v_o0245)))) →
      (((((v_d12 + v_d14) - v_d24) ≠ (0 : ℝ))) ∧ ((((v_d12 + v_d14) - v_d24) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ (¬ v_o2345))))) →
      (((((v_d03 + v_d04) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d04) - v_d34) > (0 : ℝ)) ↔ (v_o0134 ↔ (¬ v_o1345)))) →
      (((((v_d03 + v_d04) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d03 + v_d04) - v_d34) > (0 : ℝ)) ↔ (v_o0234 ↔ (¬ v_o2345)))) →
      (((((v_d13 + v_d14) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d13 + v_d14) - v_d34) > (0 : ℝ)) ↔ (v_o1234 ↔ (¬ v_o2345)))) →
      (((((v_d23 + v_d24) - v_d34) ≠ (0 : ℝ))) ∧ ((((v_d23 + v_d24) - v_d34) > (0 : ℝ)) ↔ ((¬ v_o1234) ↔ (¬ v_o1345)))) →
      (v_r3 < v_r2) →
      (v_r2 < v_r1) →
      (v_r1 < v_r0) →
      ((v_t012 + v_t102 + v_t201) = (1 : ℝ)) →
      (v_a12_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_0) →
      (v_t012 = (if (((v_d01 + v_d02) - v_d12) ≥ (0 : ℝ)) then v_a12_0 else ((1 : ℝ) - v_a12_0))) →
      (v_a02_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_0) →
      (v_t102 = (if (((v_d01 + v_d12) - v_d02) ≥ (0 : ℝ)) then v_a02_0 else ((1 : ℝ) - v_a02_0))) →
      (v_a01_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_0) →
      (v_t201 = (if (((v_d02 + v_d12) - v_d01) ≥ (0 : ℝ)) then v_a01_0 else ((1 : ℝ) - v_a01_0))) →
      ((v_t013 + v_t103 + v_t301) = (1 : ℝ)) →
      (v_a13_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_0) →
      (v_t013 = (if (((v_d01 + v_d03) - v_d13) ≥ (0 : ℝ)) then v_a13_0 else ((1 : ℝ) - v_a13_0))) →
      (v_a03_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_0) →
      (v_t103 = (if (((v_d01 + v_d13) - v_d03) ≥ (0 : ℝ)) then v_a03_0 else ((1 : ℝ) - v_a03_0))) →
      (v_a01_0 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_0) →
      (v_t301 = (if (((v_d03 + v_d13) - v_d01) ≥ (0 : ℝ)) then v_a01_0 else ((1 : ℝ) - v_a01_0))) →
      ((v_t014 + v_t104 + v_t401) = (1 : ℝ)) →
      (v_a14_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_1) →
      (v_t014 = (if (((v_d01 + v_d04) - v_d14) ≥ (0 : ℝ)) then v_a14_1 else ((1 : ℝ) - v_a14_1))) →
      (v_a04_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_1) →
      (v_t104 = (if (((v_d01 + v_d14) - v_d04) ≥ (0 : ℝ)) then v_a04_1 else ((1 : ℝ) - v_a04_1))) →
      (v_a01_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a01_1) →
      (v_t401 = (if (((v_d04 + v_d14) - v_d01) ≥ (0 : ℝ)) then v_a01_1 else ((1 : ℝ) - v_a01_1))) →
      ((v_t023 + v_t203 + v_t302) = (1 : ℝ)) →
      (v_a23_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_1) →
      (v_t023 = (if (((v_d02 + v_d03) - v_d23) ≥ (0 : ℝ)) then v_a23_1 else ((1 : ℝ) - v_a23_1))) →
      (v_a03_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_1) →
      (v_t203 = (if (((v_d02 + v_d23) - v_d03) ≥ (0 : ℝ)) then v_a03_1 else ((1 : ℝ) - v_a03_1))) →
      (v_a02_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_1) →
      (v_t302 = (if (((v_d03 + v_d23) - v_d02) ≥ (0 : ℝ)) then v_a02_1 else ((1 : ℝ) - v_a02_1))) →
      ((v_t024 + v_t204 + v_t402) = (1 : ℝ)) →
      (v_a24_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_2) →
      (v_t024 = (if (((v_d02 + v_d04) - v_d24) ≥ (0 : ℝ)) then v_a24_2 else ((1 : ℝ) - v_a24_2))) →
      (v_a04_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_2) →
      (v_t204 = (if (((v_d02 + v_d24) - v_d04) ≥ (0 : ℝ)) then v_a04_2 else ((1 : ℝ) - v_a04_2))) →
      (v_a02_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a02_2) →
      (v_t402 = (if (((v_d04 + v_d24) - v_d02) ≥ (0 : ℝ)) then v_a02_2 else ((1 : ℝ) - v_a02_2))) →
      ((v_t034 + v_t304 + v_t403) = (1 : ℝ)) →
      (v_a34_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_2) →
      (v_t034 = (if (((v_d03 + v_d04) - v_d34) ≥ (0 : ℝ)) then v_a34_2 else ((1 : ℝ) - v_a34_2))) →
      (v_a04_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a04_2) →
      (v_t304 = (if (((v_d03 + v_d34) - v_d04) ≥ (0 : ℝ)) then v_a04_2 else ((1 : ℝ) - v_a04_2))) →
      (v_a03_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a03_2) →
      (v_t403 = (if (((v_d04 + v_d34) - v_d03) ≥ (0 : ℝ)) then v_a03_2 else ((1 : ℝ) - v_a03_2))) →
      ((v_t123 + v_t213 + v_t312) = (1 : ℝ)) →
      (v_a23_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_2) →
      (v_t123 = (if (((v_d12 + v_d13) - v_d23) ≥ (0 : ℝ)) then v_a23_2 else ((1 : ℝ) - v_a23_2))) →
      (v_a13_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_2) →
      (v_t213 = (if (((v_d12 + v_d23) - v_d13) ≥ (0 : ℝ)) then v_a13_2 else ((1 : ℝ) - v_a13_2))) →
      (v_a12_2 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_2) →
      (v_t312 = (if (((v_d13 + v_d23) - v_d12) ≥ (0 : ℝ)) then v_a12_2 else ((1 : ℝ) - v_a12_2))) →
      ((v_t124 + v_t214 + v_t412) = (1 : ℝ)) →
      (v_a24_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_1) →
      (v_t124 = (if (((v_d12 + v_d14) - v_d24) ≥ (0 : ℝ)) then v_a24_1 else ((1 : ℝ) - v_a24_1))) →
      (v_a14_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_1) →
      (v_t214 = (if (((v_d12 + v_d24) - v_d14) ≥ (0 : ℝ)) then v_a14_1 else ((1 : ℝ) - v_a14_1))) →
      (v_a12_1 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a12_1) →
      (v_t412 = (if (((v_d14 + v_d24) - v_d12) ≥ (0 : ℝ)) then v_a12_1 else ((1 : ℝ) - v_a12_1))) →
      ((v_t134 + v_t314 + v_t413) = (1 : ℝ)) →
      (v_a34_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_3) →
      (v_t134 = (if (((v_d13 + v_d14) - v_d34) ≥ (0 : ℝ)) then v_a34_3 else ((1 : ℝ) - v_a34_3))) →
      (v_a14_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a14_3) →
      (v_t314 = (if (((v_d13 + v_d34) - v_d14) ≥ (0 : ℝ)) then v_a14_3 else ((1 : ℝ) - v_a14_3))) →
      (v_a13_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a13_3) →
      (v_t413 = (if (((v_d14 + v_d34) - v_d13) ≥ (0 : ℝ)) then v_a13_3 else ((1 : ℝ) - v_a13_3))) →
      ((v_t234 + v_t324 + v_t423) = (1 : ℝ)) →
      (v_a34_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a34_3) →
      (v_t234 = (if (((v_d23 + v_d24) - v_d34) ≥ (0 : ℝ)) then v_a34_3 else ((1 : ℝ) - v_a34_3))) →
      (v_a24_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a24_3) →
      (v_t324 = (if (((v_d23 + v_d34) - v_d24) ≥ (0 : ℝ)) then v_a24_3 else ((1 : ℝ) - v_a24_3))) →
      (v_a23_3 > (0 : ℝ)) →
      ((1 / 2 : ℝ) ≥ v_a23_3) →
      (v_t423 = (if (((v_d24 + v_d34) - v_d23) ≥ (0 : ℝ)) then v_a23_3 else ((1 : ℝ) - v_a23_3))) →
      (if ((¬ v_o0125) ↔ (¬ v_o0235)) then (if ((¬ v_o0235) ↔ v_o0135) then (((v_t012 + v_t023) + v_t013) = (2 : ℝ)) else ((v_t012 + v_t023) = v_t013)) else (if ((¬ v_o0235) ↔ v_o0135) then ((v_t023 + v_t013) = v_t012) else ((v_t013 + v_t012) = v_t023))) →
      (if ((¬ v_o0125) ↔ (¬ v_o0245)) then (if ((¬ v_o0245) ↔ v_o0145) then (((v_t012 + v_t024) + v_t014) = (2 : ℝ)) else ((v_t012 + v_t024) = v_t014)) else (if ((¬ v_o0245) ↔ v_o0145) then ((v_t024 + v_t014) = v_t012) else ((v_t014 + v_t012) = v_t024))) →
      (if ((¬ v_o0135) ↔ (¬ v_o0345)) then (if ((¬ v_o0345) ↔ v_o0145) then (((v_t013 + v_t034) + v_t014) = (2 : ℝ)) else ((v_t013 + v_t034) = v_t014)) else (if ((¬ v_o0345) ↔ v_o0145) then ((v_t034 + v_t014) = v_t013) else ((v_t014 + v_t013) = v_t034))) →
      (if ((¬ v_o0235) ↔ (¬ v_o0345)) then (if ((¬ v_o0345) ↔ v_o0245) then (((v_t023 + v_t034) + v_t024) = (2 : ℝ)) else ((v_t023 + v_t034) = v_t024)) else (if ((¬ v_o0345) ↔ v_o0245) then ((v_t034 + v_t024) = v_t023) else ((v_t024 + v_t023) = v_t034))) →
      (if (v_o0125 ↔ (¬ v_o1235)) then (if ((¬ v_o1235) ↔ (¬ v_o0135)) then (((v_t102 + v_t123) + v_t103) = (2 : ℝ)) else ((v_t102 + v_t123) = v_t103)) else (if ((¬ v_o1235) ↔ (¬ v_o0135)) then ((v_t123 + v_t103) = v_t102) else ((v_t103 + v_t102) = v_t123))) →
      (if (v_o0125 ↔ (¬ v_o1245)) then (if ((¬ v_o1245) ↔ (¬ v_o0145)) then (((v_t102 + v_t124) + v_t104) = (2 : ℝ)) else ((v_t102 + v_t124) = v_t104)) else (if ((¬ v_o1245) ↔ (¬ v_o0145)) then ((v_t124 + v_t104) = v_t102) else ((v_t104 + v_t102) = v_t124))) →
      (if (v_o0135 ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ (¬ v_o0145)) then (((v_t103 + v_t134) + v_t104) = (2 : ℝ)) else ((v_t103 + v_t134) = v_t104)) else (if ((¬ v_o1345) ↔ (¬ v_o0145)) then ((v_t134 + v_t104) = v_t103) else ((v_t104 + v_t103) = v_t134))) →
      (if ((¬ v_o1235) ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ v_o1245) then (((v_t123 + v_t134) + v_t124) = (2 : ℝ)) else ((v_t123 + v_t134) = v_t124)) else (if ((¬ v_o1345) ↔ v_o1245) then ((v_t134 + v_t124) = v_t123) else ((v_t124 + v_t123) = v_t134))) →
      (if ((¬ v_o0125) ↔ v_o1235) then (if (v_o1235 ↔ (¬ v_o0235)) then (((v_t201 + v_t213) + v_t203) = (2 : ℝ)) else ((v_t201 + v_t213) = v_t203)) else (if (v_o1235 ↔ (¬ v_o0235)) then ((v_t213 + v_t203) = v_t201) else ((v_t203 + v_t201) = v_t213))) →
      (if ((¬ v_o0125) ↔ v_o1245) then (if (v_o1245 ↔ (¬ v_o0245)) then (((v_t201 + v_t214) + v_t204) = (2 : ℝ)) else ((v_t201 + v_t214) = v_t204)) else (if (v_o1245 ↔ (¬ v_o0245)) then ((v_t214 + v_t204) = v_t201) else ((v_t204 + v_t201) = v_t214))) →
      (if (v_o0235 ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ (¬ v_o0245)) then (((v_t203 + v_t234) + v_t204) = (2 : ℝ)) else ((v_t203 + v_t234) = v_t204)) else (if ((¬ v_o2345) ↔ (¬ v_o0245)) then ((v_t234 + v_t204) = v_t203) else ((v_t204 + v_t203) = v_t234))) →
      (if (v_o1235 ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ (¬ v_o1245)) then (((v_t213 + v_t234) + v_t214) = (2 : ℝ)) else ((v_t213 + v_t234) = v_t214)) else (if ((¬ v_o2345) ↔ (¬ v_o1245)) then ((v_t234 + v_t214) = v_t213) else ((v_t214 + v_t213) = v_t234))) →
      (if ((¬ v_o0135) ↔ (¬ v_o1235)) then (if ((¬ v_o1235) ↔ v_o0235) then (((v_t301 + v_t312) + v_t302) = (2 : ℝ)) else ((v_t301 + v_t312) = v_t302)) else (if ((¬ v_o1235) ↔ v_o0235) then ((v_t312 + v_t302) = v_t301) else ((v_t302 + v_t301) = v_t312))) →
      (if ((¬ v_o0135) ↔ v_o1345) then (if (v_o1345 ↔ (¬ v_o0345)) then (((v_t301 + v_t314) + v_t304) = (2 : ℝ)) else ((v_t301 + v_t314) = v_t304)) else (if (v_o1345 ↔ (¬ v_o0345)) then ((v_t314 + v_t304) = v_t301) else ((v_t304 + v_t301) = v_t314))) →
      (if ((¬ v_o0235) ↔ v_o2345) then (if (v_o2345 ↔ (¬ v_o0345)) then (((v_t302 + v_t324) + v_t304) = (2 : ℝ)) else ((v_t302 + v_t324) = v_t304)) else (if (v_o2345 ↔ (¬ v_o0345)) then ((v_t324 + v_t304) = v_t302) else ((v_t304 + v_t302) = v_t324))) →
      (if ((¬ v_o1235) ↔ v_o2345) then (if (v_o2345 ↔ (¬ v_o1345)) then (((v_t312 + v_t324) + v_t314) = (2 : ℝ)) else ((v_t312 + v_t324) = v_t314)) else (if (v_o2345 ↔ (¬ v_o1345)) then ((v_t324 + v_t314) = v_t312) else ((v_t314 + v_t312) = v_t324))) →
      (if ((¬ v_o0145) ↔ (¬ v_o1245)) then (if ((¬ v_o1245) ↔ v_o0245) then (((v_t401 + v_t412) + v_t402) = (2 : ℝ)) else ((v_t401 + v_t412) = v_t402)) else (if ((¬ v_o1245) ↔ v_o0245) then ((v_t412 + v_t402) = v_t401) else ((v_t402 + v_t401) = v_t412))) →
      (if ((¬ v_o0145) ↔ (¬ v_o1345)) then (if ((¬ v_o1345) ↔ v_o0345) then (((v_t401 + v_t413) + v_t403) = (2 : ℝ)) else ((v_t401 + v_t413) = v_t403)) else (if ((¬ v_o1345) ↔ v_o0345) then ((v_t413 + v_t403) = v_t401) else ((v_t403 + v_t401) = v_t413))) →
      (if ((¬ v_o0245) ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ v_o0345) then (((v_t402 + v_t423) + v_t403) = (2 : ℝ)) else ((v_t402 + v_t423) = v_t403)) else (if ((¬ v_o2345) ↔ v_o0345) then ((v_t423 + v_t403) = v_t402) else ((v_t403 + v_t402) = v_t423))) →
      (if ((¬ v_o1245) ↔ (¬ v_o2345)) then (if ((¬ v_o2345) ↔ v_o1345) then (((v_t412 + v_t423) + v_t413) = (2 : ℝ)) else ((v_t412 + v_t423) = v_t413)) else (if ((¬ v_o2345) ↔ v_o1345) then ((v_t423 + v_t413) = v_t412) else ((v_t413 + v_t412) = v_t423))) →
      ((v_a12_0 > v_a02_0) ↔ (v_d12 > v_d02)) →
      ((v_a12_0 = v_a02_0) ↔ (v_d12 = v_d02)) →
      ((v_a12_0 > v_a01_0) ↔ (v_d12 > v_d01)) →
      ((v_a12_0 = v_a01_0) ↔ (v_d12 = v_d01)) →
      ((v_a12_0 > v_a13_0) ↔ (v_d12 > v_d13)) →
      ((v_a12_0 = v_a13_0) ↔ (v_d12 = v_d13)) →
      ((v_a12_0 > v_a03_0) ↔ (v_d12 > v_d03)) →
      ((v_a12_0 = v_a03_0) ↔ (v_d12 = v_d03)) →
      (v_a12_0 < v_a12_2) →
      (v_a12_0 < v_a12_1) →
      ((v_a02_0 > v_a01_0) ↔ (v_d02 > v_d01)) →
      ((v_a02_0 = v_a01_0) ↔ (v_d02 = v_d01)) →
      ((v_a02_0 > v_a13_0) ↔ (v_d02 > v_d13)) →
      ((v_a02_0 = v_a13_0) ↔ (v_d02 = v_d13)) →
      ((v_a02_0 > v_a03_0) ↔ (v_d02 > v_d03)) →
      ((v_a02_0 = v_a03_0) ↔ (v_d02 = v_d03)) →
      (v_a02_0 < v_a02_1) →
      (v_a02_0 < v_a02_2) →
      ((v_a01_0 > v_a13_0) ↔ (v_d01 > v_d13)) →
      ((v_a01_0 = v_a13_0) ↔ (v_d01 = v_d13)) →
      ((v_a01_0 > v_a03_0) ↔ (v_d01 > v_d03)) →
      ((v_a01_0 = v_a03_0) ↔ (v_d01 = v_d03)) →
      (v_a01_0 < v_a01_1) →
      ((v_a13_0 > v_a03_0) ↔ (v_d13 > v_d03)) →
      ((v_a13_0 = v_a03_0) ↔ (v_d13 = v_d03)) →
      (v_a13_0 < v_a13_2) →
      (v_a13_0 < v_a13_3) →
      (v_a03_0 < v_a03_1) →
      (v_a03_0 < v_a03_2) →
      ((v_a14_1 > v_a04_1) ↔ (v_d14 > v_d04)) →
      ((v_a14_1 = v_a04_1) ↔ (v_d14 = v_d04)) →
      ((v_a14_1 > v_a01_1) ↔ (v_d14 > v_d01)) →
      ((v_a14_1 = v_a01_1) ↔ (v_d14 = v_d01)) →
      ((v_a14_1 > v_a23_1) ↔ (v_d14 > v_d23)) →
      ((v_a14_1 = v_a23_1) ↔ (v_d14 = v_d23)) →
      ((v_a14_1 > v_a03_1) ↔ (v_d14 > v_d03)) →
      ((v_a14_1 = v_a03_1) ↔ (v_d14 = v_d03)) →
      ((v_a14_1 > v_a02_1) ↔ (v_d14 > v_d02)) →
      ((v_a14_1 = v_a02_1) ↔ (v_d14 = v_d02)) →
      ((v_a14_1 > v_a24_1) ↔ (v_d14 > v_d24)) →
      ((v_a14_1 = v_a24_1) ↔ (v_d14 = v_d24)) →
      ((v_a14_1 > v_a12_1) ↔ (v_d14 > v_d12)) →
      ((v_a14_1 = v_a12_1) ↔ (v_d14 = v_d12)) →
      (v_a14_1 < v_a14_3) →
      ((v_a04_1 > v_a01_1) ↔ (v_d04 > v_d01)) →
      ((v_a04_1 = v_a01_1) ↔ (v_d04 = v_d01)) →
      ((v_a04_1 > v_a23_1) ↔ (v_d04 > v_d23)) →
      ((v_a04_1 = v_a23_1) ↔ (v_d04 = v_d23)) →
      ((v_a04_1 > v_a03_1) ↔ (v_d04 > v_d03)) →
      ((v_a04_1 = v_a03_1) ↔ (v_d04 = v_d03)) →
      ((v_a04_1 > v_a02_1) ↔ (v_d04 > v_d02)) →
      ((v_a04_1 = v_a02_1) ↔ (v_d04 = v_d02)) →
      (v_a04_1 < v_a04_2) →
      ((v_a04_1 > v_a24_1) ↔ (v_d04 > v_d24)) →
      ((v_a04_1 = v_a24_1) ↔ (v_d04 = v_d24)) →
      ((v_a04_1 > v_a12_1) ↔ (v_d04 > v_d12)) →
      ((v_a04_1 = v_a12_1) ↔ (v_d04 = v_d12)) →
      ((v_a01_1 > v_a23_1) ↔ (v_d01 > v_d23)) →
      ((v_a01_1 = v_a23_1) ↔ (v_d01 = v_d23)) →
      ((v_a01_1 > v_a03_1) ↔ (v_d01 > v_d03)) →
      ((v_a01_1 = v_a03_1) ↔ (v_d01 = v_d03)) →
      ((v_a01_1 > v_a02_1) ↔ (v_d01 > v_d02)) →
      ((v_a01_1 = v_a02_1) ↔ (v_d01 = v_d02)) →
      ((v_a01_1 > v_a24_1) ↔ (v_d01 > v_d24)) →
      ((v_a01_1 = v_a24_1) ↔ (v_d01 = v_d24)) →
      ((v_a01_1 > v_a12_1) ↔ (v_d01 > v_d12)) →
      ((v_a01_1 = v_a12_1) ↔ (v_d01 = v_d12)) →
      ((v_a23_1 > v_a03_1) ↔ (v_d23 > v_d03)) →
      ((v_a23_1 = v_a03_1) ↔ (v_d23 = v_d03)) →
      ((v_a23_1 > v_a02_1) ↔ (v_d23 > v_d02)) →
      ((v_a23_1 = v_a02_1) ↔ (v_d23 = v_d02)) →
      (v_a23_1 < v_a23_2) →
      ((v_a23_1 > v_a24_1) ↔ (v_d23 > v_d24)) →
      ((v_a23_1 = v_a24_1) ↔ (v_d23 = v_d24)) →
      ((v_a23_1 > v_a12_1) ↔ (v_d23 > v_d12)) →
      ((v_a23_1 = v_a12_1) ↔ (v_d23 = v_d12)) →
      (v_a23_1 < v_a23_3) →
      ((v_a03_1 > v_a02_1) ↔ (v_d03 > v_d02)) →
      ((v_a03_1 = v_a02_1) ↔ (v_d03 = v_d02)) →
      (v_a03_1 < v_a03_2) →
      ((v_a03_1 > v_a24_1) ↔ (v_d03 > v_d24)) →
      ((v_a03_1 = v_a24_1) ↔ (v_d03 = v_d24)) →
      ((v_a03_1 > v_a12_1) ↔ (v_d03 > v_d12)) →
      ((v_a03_1 = v_a12_1) ↔ (v_d03 = v_d12)) →
      (v_a02_1 < v_a02_2) →
      ((v_a02_1 > v_a24_1) ↔ (v_d02 > v_d24)) →
      ((v_a02_1 = v_a24_1) ↔ (v_d02 = v_d24)) →
      ((v_a02_1 > v_a12_1) ↔ (v_d02 > v_d12)) →
      ((v_a02_1 = v_a12_1) ↔ (v_d02 = v_d12)) →
      ((v_a24_2 > v_a04_2) ↔ (v_d24 > v_d04)) →
      ((v_a24_2 = v_a04_2) ↔ (v_d24 = v_d04)) →
      ((v_a24_2 > v_a02_2) ↔ (v_d24 > v_d02)) →
      ((v_a24_2 = v_a02_2) ↔ (v_d24 = v_d02)) →
      ((v_a24_2 > v_a34_2) ↔ (v_d24 > v_d34)) →
      ((v_a24_2 = v_a34_2) ↔ (v_d24 = v_d34)) →
      ((v_a24_2 > v_a03_2) ↔ (v_d24 > v_d03)) →
      ((v_a24_2 = v_a03_2) ↔ (v_d24 = v_d03)) →
      ((v_a24_2 > v_a23_2) ↔ (v_d24 > v_d23)) →
      ((v_a24_2 = v_a23_2) ↔ (v_d24 = v_d23)) →
      ((v_a24_2 > v_a13_2) ↔ (v_d24 > v_d13)) →
      ((v_a24_2 = v_a13_2) ↔ (v_d24 = v_d13)) →
      ((v_a24_2 > v_a12_2) ↔ (v_d24 > v_d12)) →
      ((v_a24_2 = v_a12_2) ↔ (v_d24 = v_d12)) →
      (v_a24_2 > v_a24_1) →
      ((((v_a24_2 - v_a24_1) > (v_a12_2 - v_a12_1)) ↔ (v_d24 > v_d12)) ∧ (((v_a24_2 - v_a24_1) = (v_a12_2 - v_a12_1)) ↔ (v_d24 = v_d12))) →
      (v_a24_2 < v_a24_3) →
      ((v_a04_2 > v_a02_2) ↔ (v_d04 > v_d02)) →
      ((v_a04_2 = v_a02_2) ↔ (v_d04 = v_d02)) →
      ((v_a04_2 > v_a34_2) ↔ (v_d04 > v_d34)) →
      ((v_a04_2 = v_a34_2) ↔ (v_d04 = v_d34)) →
      ((v_a04_2 > v_a03_2) ↔ (v_d04 > v_d03)) →
      ((v_a04_2 = v_a03_2) ↔ (v_d04 = v_d03)) →
      ((v_a04_2 > v_a23_2) ↔ (v_d04 > v_d23)) →
      ((v_a04_2 = v_a23_2) ↔ (v_d04 = v_d23)) →
      ((v_a04_2 > v_a13_2) ↔ (v_d04 > v_d13)) →
      ((v_a04_2 = v_a13_2) ↔ (v_d04 = v_d13)) →
      ((v_a04_2 > v_a12_2) ↔ (v_d04 > v_d12)) →
      ((v_a04_2 = v_a12_2) ↔ (v_d04 = v_d12)) →
      ((((v_a04_2 - v_a04_1) > (v_a24_2 - v_a24_1)) ↔ (v_d04 > v_d24)) ∧ (((v_a04_2 - v_a04_1) = (v_a24_2 - v_a24_1)) ↔ (v_d04 = v_d24))) →
      ((((v_a04_2 - v_a04_1) > (v_a12_2 - v_a12_1)) ↔ (v_d04 > v_d12)) ∧ (((v_a04_2 - v_a04_1) = (v_a12_2 - v_a12_1)) ↔ (v_d04 = v_d12))) →
      ((v_a02_2 > v_a34_2) ↔ (v_d02 > v_d34)) →
      ((v_a02_2 = v_a34_2) ↔ (v_d02 = v_d34)) →
      ((v_a02_2 > v_a03_2) ↔ (v_d02 > v_d03)) →
      ((v_a02_2 = v_a03_2) ↔ (v_d02 = v_d03)) →
      ((v_a02_2 > v_a23_2) ↔ (v_d02 > v_d23)) →
      ((v_a02_2 = v_a23_2) ↔ (v_d02 = v_d23)) →
      ((v_a02_2 > v_a13_2) ↔ (v_d02 > v_d13)) →
      ((v_a02_2 = v_a13_2) ↔ (v_d02 = v_d13)) →
      ((v_a02_2 > v_a12_2) ↔ (v_d02 > v_d12)) →
      ((v_a02_2 = v_a12_2) ↔ (v_d02 = v_d12)) →
      ((((v_a02_2 - v_a02_1) > (v_a24_2 - v_a24_1)) ↔ (v_d02 > v_d24)) ∧ (((v_a02_2 - v_a02_1) = (v_a24_2 - v_a24_1)) ↔ (v_d02 = v_d24))) →
      ((((v_a02_2 - v_a02_1) > (v_a12_2 - v_a12_1)) ↔ (v_d02 > v_d12)) ∧ (((v_a02_2 - v_a02_1) = (v_a12_2 - v_a12_1)) ↔ (v_d02 = v_d12))) →
      ((v_a34_2 > v_a03_2) ↔ (v_d34 > v_d03)) →
      ((v_a34_2 = v_a03_2) ↔ (v_d34 = v_d03)) →
      ((v_a34_2 > v_a23_2) ↔ (v_d34 > v_d23)) →
      ((v_a34_2 = v_a23_2) ↔ (v_d34 = v_d23)) →
      ((v_a34_2 > v_a13_2) ↔ (v_d34 > v_d13)) →
      ((v_a34_2 = v_a13_2) ↔ (v_d34 = v_d13)) →
      ((v_a34_2 > v_a12_2) ↔ (v_d34 > v_d12)) →
      ((v_a34_2 = v_a12_2) ↔ (v_d34 = v_d12)) →
      (v_a34_2 < v_a34_3) →
      ((v_a03_2 > v_a23_2) ↔ (v_d03 > v_d23)) →
      ((v_a03_2 = v_a23_2) ↔ (v_d03 = v_d23)) →
      ((v_a03_2 > v_a13_2) ↔ (v_d03 > v_d13)) →
      ((v_a03_2 = v_a13_2) ↔ (v_d03 = v_d13)) →
      ((v_a03_2 > v_a12_2) ↔ (v_d03 > v_d12)) →
      ((v_a03_2 = v_a12_2) ↔ (v_d03 = v_d12)) →
      ((((v_a03_2 - v_a03_1) > (v_a24_2 - v_a24_1)) ↔ (v_d03 > v_d24)) ∧ (((v_a03_2 - v_a03_1) = (v_a24_2 - v_a24_1)) ↔ (v_d03 = v_d24))) →
      ((((v_a03_2 - v_a03_1) > (v_a12_2 - v_a12_1)) ↔ (v_d03 > v_d12)) ∧ (((v_a03_2 - v_a03_1) = (v_a12_2 - v_a12_1)) ↔ (v_d03 = v_d12))) →
      ((v_a23_2 > v_a13_2) ↔ (v_d23 > v_d13)) →
      ((v_a23_2 = v_a13_2) ↔ (v_d23 = v_d13)) →
      ((v_a23_2 > v_a12_2) ↔ (v_d23 > v_d12)) →
      ((v_a23_2 = v_a12_2) ↔ (v_d23 = v_d12)) →
      ((((v_a23_2 - v_a23_1) > (v_a24_2 - v_a24_1)) ↔ (v_d23 > v_d24)) ∧ (((v_a23_2 - v_a23_1) = (v_a24_2 - v_a24_1)) ↔ (v_d23 = v_d24))) →
      ((((v_a23_2 - v_a23_1) > (v_a12_2 - v_a12_1)) ↔ (v_d23 > v_d12)) ∧ (((v_a23_2 - v_a23_1) = (v_a12_2 - v_a12_1)) ↔ (v_d23 = v_d12))) →
      (v_a23_2 < v_a23_3) →
      ((v_a13_2 > v_a12_2) ↔ (v_d13 > v_d12)) →
      ((v_a13_2 = v_a12_2) ↔ (v_d13 = v_d12)) →
      (v_a13_2 < v_a13_3) →
      ((((v_a12_2 - v_a12_1) > (v_a24_2 - v_a24_1)) ↔ (v_d12 > v_d24)) ∧ (((v_a12_2 - v_a12_1) = (v_a24_2 - v_a24_1)) ↔ (v_d12 = v_d24))) →
      (v_a12_2 > v_a12_1) →
      ((v_a24_1 > v_a12_1) ↔ (v_d24 > v_d12)) →
      ((v_a24_1 = v_a12_1) ↔ (v_d24 = v_d12)) →
      (v_a24_1 < v_a24_3) →
      ((v_a34_3 > v_a14_3) ↔ (v_d34 > v_d14)) →
      ((v_a34_3 = v_a14_3) ↔ (v_d34 = v_d14)) →
      ((v_a34_3 > v_a13_3) ↔ (v_d34 > v_d13)) →
      ((v_a34_3 = v_a13_3) ↔ (v_d34 = v_d13)) →
      ((v_a34_3 > v_a24_3) ↔ (v_d34 > v_d24)) →
      ((v_a34_3 = v_a24_3) ↔ (v_d34 = v_d24)) →
      ((v_a34_3 > v_a23_3) ↔ (v_d34 > v_d23)) →
      ((v_a34_3 = v_a23_3) ↔ (v_d34 = v_d23)) →
      ((v_a14_3 > v_a13_3) ↔ (v_d14 > v_d13)) →
      ((v_a14_3 = v_a13_3) ↔ (v_d14 = v_d13)) →
      ((v_a14_3 > v_a24_3) ↔ (v_d14 > v_d24)) →
      ((v_a14_3 = v_a24_3) ↔ (v_d14 = v_d24)) →
      ((v_a14_3 > v_a23_3) ↔ (v_d14 > v_d23)) →
      ((v_a14_3 = v_a23_3) ↔ (v_d14 = v_d23)) →
      ((v_a13_3 > v_a24_3) ↔ (v_d13 > v_d24)) →
      ((v_a13_3 = v_a24_3) ↔ (v_d13 = v_d24)) →
      ((v_a13_3 > v_a23_3) ↔ (v_d13 > v_d23)) →
      ((v_a13_3 = v_a23_3) ↔ (v_d13 = v_d23)) →
      ((v_a24_3 > v_a23_3) ↔ (v_d24 > v_d23)) →
      ((v_a24_3 = v_a23_3) ↔ (v_d24 = v_d23)) →
      False := by
  intros
  smt [*]

theorem excluded_0011222133_3210 : Excluded 38319 := by
  intro F h
  exact eliminate_0011222133_3210 F (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) arithmetic

#print axioms excluded_0011222133_3210
end Erdos831.RankedPlane
