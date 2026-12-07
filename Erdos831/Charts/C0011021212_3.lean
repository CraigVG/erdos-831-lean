module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0011021212_3 (L : Labelled [0,0,1,1,0,2,1,2,1,2]) (a b : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = (-a*b^2))
    (t03 : normSlope L.p 0 3 = (-b))
    (t04 : normSlope L.p 0 4 = (a*b))
    (t12 : normSlope L.p 1 2 = (b))
    (t13 : normSlope L.p 1 3 = (a*b^2))
    (t14 : normSlope L.p 1 4 = (-a^2))
    (t23 : normSlope L.p 2 3 = (-a^2))
    (t24 : normSlope L.p 2 4 = (a))
    (t34 : normSlope L.p 3 4 = (b)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = (-a*b^2) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = (-b) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = (a*b) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = (b) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = (a*b^2) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (-a^2) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (-a^2) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (a) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (b) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-(-a*b^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor2 : (a*b^2 + 1) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (a*b^2 + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor3 : (b - 1) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (b - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : ((-a*b^2)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (a*b + 1) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (a*b + 1)*(-b)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (b + 1) ≠ 0 := by
    intro he; apply nzG3
    calc _ = (b + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG4 : ((1 : ℂ)-(a*b^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (a*b^2 - 1) ≠ 0 := by
    intro he; apply nzG4
    calc _ = (a*b^2 - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG5 : ((-b)-(a*b^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-(a*b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (a*b - 1) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (a*b - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (a^2 + 1) ≠ 0 := by
    intro he; apply nzG7
    calc _ = (a^2 + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG8 : ((a*b)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (a + b) ≠ 0 := by
    intro he; apply nzG8
    calc _ = (a + b)*(a)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG9 : ((-a*b^2)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG10 : ((-a*b^2)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (a - b^2) ≠ 0 := by
    intro he; apply nzG10
    calc _ = (a - b^2)*(a)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG11 : ((-b)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (a^2 - b) ≠ 0 := by
    intro he; apply nzG11
    calc _ = (a^2 - b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG12 : ((-a*b^2)-(a*b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG13 : ((-a*b^2)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (b^2 + 1) ≠ 0 := by
    intro he; apply nzG13
    calc _ = (b^2 + 1)*(-a)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG14 : ((a*b)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG15 : ((-b)-(a*b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (a + 1) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (a + 1)*(-b)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : ((-b)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG17 : ((a*b)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (a - 1) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (a - 1)*(b)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : ((b)-(a*b^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG19 : ((b)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (a^2 + b) ≠ 0 := by
    intro he; apply nzG19
    calc _ = (a^2 + b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG20 : ((a*b^2)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (a + b^2) ≠ 0 := by
    intro he; apply nzG20
    calc _ = (a + b^2)*(a)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG21 : ((b)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG22 : ((b)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (a - b) ≠ 0 := by
    intro he; apply nzG22
    calc _ = (a - b)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG23 : ((-a^2)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG24 : ((a*b^2)-(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG25 : ((a*b^2)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG26 : ((-a^2)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG27 : ((-a^2)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG28 : ((-a^2)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG30 : ((-a*b^2)*(a*b^2)-(-b)*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG31 : ((-a*b^2)*(-a^2)-(a*b)*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG32 : ((-b)*(-a^2)-(a*b)*(a*b^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG33 : ((-b)*(a)-(a*b)*(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG34 : ((a*b^2)*(a)-(-a^2)*(-a^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have den0 : (-2*b) ≠ 0 := (by rw [show (-2*b) = (-2:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzb)))
  have den1 : (-a + b) ≠ 0 := (by rw [show (-a + b) = (-1:ℂ)*(a - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor17)))
  have den2 : (-a^2 - a) ≠ 0 := (by rw [show (-a^2 - a) = (-1:ℂ)*(a)^1*(a + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor13)))
  have den3 : (-a^2 - b) ≠ 0 := (by rw [show (-a^2 - b) = (-1:ℂ)*(a^2 + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor15)))
  have den4 : (-a^2*b^3 + a^2*b) ≠ 0 := (by rw [show (-a^2*b^3 + a^2*b) = (-1:ℂ)*(b - 1)^1*(b)^1*(b + 1)^1*(a)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor5)) (pow_ne_zero 2 nza)))
  have den5 : (-a^2*b^4 + b^2) ≠ 0 := (by rw [show (-a^2*b^4 + b^2) = (-1:ℂ)*(b)^2*(a*b - 1)^1*(a*b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 nzb)) (pow_ne_zero 1 factor7)) (pow_ne_zero 1 factor4)))
  have den6 : (-a^4 + a^2*b^2) ≠ 0 := (by rw [show (-a^4 + a^2*b^2) = (-1:ℂ)*(a)^2*(a - b)^1*(a + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 1 factor17)) (pow_ne_zero 1 factor9)))
  have den7 : (-a*b + 1) ≠ 0 := (by rw [show (-a*b + 1) = (-1:ℂ)*(a*b - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor7)))
  have den8 : (-a*b - b) ≠ 0 := (by rw [show (-a*b - b) = (-1:ℂ)*(b)^1*(a + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor13)))
  have den9 : (-a*b^2 + 1) ≠ 0 := (by rw [show (-a*b^2 + 1) = (-1:ℂ)*(a*b^2 - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor6)))
  have den10 : (-a*b^2 + b) ≠ 0 := (by rw [show (-a*b^2 + b) = (-1:ℂ)*(b)^1*(a*b - 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor7)))
  have den11 : (-a*b^2 - a) ≠ 0 := (by rw [show (-a*b^2 - a) = (-1:ℂ)*(a)^1*(b^2 + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor12)))
  have den12 : (-a*b^2 - a*b) ≠ 0 := (by rw [show (-a*b^2 - a*b) = (-1:ℂ)*(a)^1*(b)^1*(b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor5)))
  have den13 : (-a*b^2 - b) ≠ 0 := (by rw [show (-a*b^2 - b) = (-1:ℂ)*(b)^1*(a*b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor4)))
  have den14 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den15 : (1 - b) ≠ 0 := (by rw [show (1 - b) = (-1:ℂ)*(b - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)))
  have den24 : (a^2 + a*b) ≠ 0 := (by rw [show (a^2 + a*b) = (1:ℂ)*(a)^1*(a + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor9)))
  have den25 : (a^2 + a*b^2) ≠ 0 := (by rw [show (a^2 + a*b^2) = (1:ℂ)*(a)^1*(a + b^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor16)))
  have den27 : (a^2 - a*b^2) ≠ 0 := (by rw [show (a^2 - a*b^2) = (1:ℂ)*(a)^1*(a - b^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor10)))
  have den29 : (a^3*b - a*b) ≠ 0 := (by rw [show (a^3*b - a*b) = (1:ℂ)*(a - 1)^1*(a)^1*(b)^1*(a + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor14)) (pow_ne_zero 1 nza)) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor13)))
  have den30 : (a^3*b^2 - a*b^2) ≠ 0 := (by rw [show (a^3*b^2 - a*b^2) = (1:ℂ)*(a - 1)^1*(a)^1*(a + 1)^1*(b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor14)) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor13)) (pow_ne_zero 2 nzb)))
  have den33 : (a*b - a) ≠ 0 := (by rw [show (a*b - a) = (1:ℂ)*(b - 1)^1*(a)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)) (pow_ne_zero 1 nza)))
  have den34 : (a*b - b) ≠ 0 := (by rw [show (a*b - b) = (1:ℂ)*(a - 1)^1*(b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor14)) (pow_ne_zero 1 nzb)))
  have den37 : (a*b^2 - b) ≠ 0 := (by rw [show (a*b^2 - b) = (1:ℂ)*(b)^1*(a*b - 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor7)))
  have e0raw : ((-a*b^2)-(-a^2))*((1 : ℂ)-(b))*((-b)-(a*b^2)) = ((-b)-(-a^2))*((1 : ℂ)-(a*b^2))*((-a*b^2)-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (-a^4*b^4 + a^2*b^4 + a^2*b^2 - b^2) = 0 := by
    calc _ = (((-a*b^2)-(-a^2))*((1 : ℂ)-(b))*((-b)-(a*b^2))-(((-b)-(-a^2))*((1 : ℂ)-(a*b^2))*((-a*b^2)-(b))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor13,factor9,factor16,factor14,factor17,factor10,factor8,den24,den25,factor15,den27,factor11,den29,den30,factor4,factor7,den33,den34,factor2,factor6,den37,nzb,factor5,factor3,factor12,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG24,nzG22,nzG27,nzG25,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : ((-a*b^2)-(a))*((1 : ℂ)-(b))*((a*b)-(-a^2)) = ((a*b)-(a))*((1 : ℂ)-(-a^2))*((-a*b^2)-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : (a^4*b^3 - a^4*b^2 + a^3*b^3 - a^3 + a^2*b^4 - a^2*b + a*b^2 - a*b) = 0 := by
    calc _ = (((-a*b^2)-(a))*((1 : ℂ)-(b))*((a*b)-(-a^2))-(((a*b)-(a))*((1 : ℂ)-(-a^2))*((-a*b^2)-(b))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor13,factor9,factor16,factor14,factor17,factor10,factor8,den24,den25,factor15,den27,factor11,den29,den30,factor4,factor7,den33,den34,factor2,factor6,den37,nzb,factor5,factor3,factor12,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG24,nzG22,nzG27,nzG25,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : ((-b)-(b))*((1 : ℂ)-(a*b^2))*((a*b)-(-a^2)) = ((a*b)-(b))*((1 : ℂ)-(-a^2))*((-b)-(a*b^2)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (b*(a*b - 1)*(a^3*b + a^2*b + 2*a^2 + 2*a*b^2 + a*b + b)) = 0 := by
    calc _ = (((-b)-(b))*((1 : ℂ)-(a*b^2))*((a*b)-(-a^2))-(((a*b)-(b))*((1 : ℂ)-(-a^2))*((-b)-(a*b^2))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor13,factor9,factor16,factor14,factor17,factor10,factor8,den24,den25,factor15,den27,factor11,den29,den30,factor4,factor7,den33,den34,factor2,factor6,den37,nzb,factor5,factor3,factor12,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG24,nzG22,nzG27,nzG25,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : ((-b)-(b))*((-a*b^2)-(-a^2))*((a*b)-(a)) = ((a*b)-(b))*((-a*b^2)-(a))*((-b)-(-a^2)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (a*b*(a + 1)*(a^2*b^2 + a^2 - 2*a*b^2 - 2*a*b + b^3 + b)) = 0 := by
    calc _ = (((-b)-(b))*((-a*b^2)-(-a^2))*((a*b)-(a))-(((a*b)-(b))*((-a*b^2)-(a))*((-b)-(-a^2))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor13,factor9,factor16,factor14,factor17,factor10,factor8,den24,den25,factor15,den27,factor11,den29,den30,factor4,factor7,den33,den34,factor2,factor6,den37,nzb,factor5,factor3,factor12,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG24,nzG22,nzG27,nzG25,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have e4raw : ((a*b^2)-(b))*((b)-(-a^2))*((-a^2)-(a)) = ((-a^2)-(b))*((b)-(a))*((a*b^2)-(-a^2)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e4 : (-a^5*b^2 - a^5 - 2*a^4*b^2 + 2*a^4*b - 2*a^2*b^3 + 2*a^2*b^2 + a*b^4 + a*b^2) = 0 := by
    calc _ = (((a*b^2)-(b))*((b)-(-a^2))*((-a^2)-(a))-(((-a^2)-(b))*((b)-(a))*((a*b^2)-(-a^2))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor13,factor9,factor16,factor14,factor17,factor10,factor8,den24,den25,factor15,den27,factor11,den29,den30,factor4,factor7,den33,den34,factor2,factor6,den37,nzb,factor5,factor3,factor12,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG24,nzG22,nzG27,nzG25,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e4raw,sub_self,zero_mul]
  exact LowerFive.reduced_0011021212_3 a b e0 e1 e2 e3 e4 nza factor13 factor9 factor16 factor14 factor17 factor10 factor8 factor15 factor11 factor4 factor7 factor2 factor6 nzb factor5 factor3 factor12
end Erdos831.Laurent
