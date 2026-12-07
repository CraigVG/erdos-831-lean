module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0010122211_3 (L : Labelled [0,0,1,0,1,2,2,2,1,1]) (a b c : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (nzc : c ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = (-b))
    (t03 : normSlope L.p 0 3 = (-a))
    (t04 : normSlope L.p 0 4 = ((b)/(c)))
    (t12 : normSlope L.p 1 2 = (a))
    (t13 : normSlope L.p 1 3 = (b))
    (t14 : normSlope L.p 1 4 = (-1 : ℂ))
    (t23 : normSlope L.p 2 3 = (-1 : ℂ))
    (t24 : normSlope L.p 2 4 = (b))
    (t34 : normSlope L.p 3 4 = (c)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = (-b) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = (-a) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = ((b)/(c)) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = (a) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = (b) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (-1 : ℂ) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (-1 : ℂ) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (b) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (c) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor3 : (b + 1) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (b + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (a - 1) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (a - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : ((-b)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (a + b) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (a + b)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-(-a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (a + 1) ≠ 0 := by
    intro he; apply nzG3
    calc _ = (a + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG4 : ((1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (b - 1) ≠ 0 := by
    intro he; apply nzG4
    calc _ = (b - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG5 : ((-a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (b - c) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (b - c)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG8 : (((b)/(c))-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (b + c) ≠ 0 := by
    intro he; apply nzG8
    calc _ = (b + c)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG9 : ((-b)-(-a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (a - b) ≠ 0 := by
    intro he; apply nzG9
    calc _ = (a - b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG10 : ((-b)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG11 : ((-a)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG12 : ((-b)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (c + 1) ≠ 0 := by
    intro he; apply nzG12
    calc _ = (c + 1)*(-b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG13 : ((-b)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG14 : (((b)/(c))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (c - 1) ≠ 0 := by
    intro he; apply nzG14
    calc _ = (c - 1)*(-b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG15 : ((-a)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (a*c + b) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (a*c + b)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : ((-a)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (a + c) ≠ 0 := by
    intro he; apply nzG16
    calc _ = (a + c)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG17 : (((b)/(c))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (b - c^2) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (b - c^2)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG19 : ((a)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG20 : ((b)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG21 : ((a)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG22 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG23 : ((-1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG24 : ((b)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG25 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG26 : ((-1 : ℂ)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG27 : ((-1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG28 : ((-1 : ℂ)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG30 : ((-b)*(b)-(-a)*(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG31 : ((-b)*(-1 : ℂ)-((b)/(c))*(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (a - c) ≠ 0 := by
    intro he; apply nzG31
    calc _ = (a - c)*(-b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG32 : ((-a)*(-1 : ℂ)-((b)/(c))*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (a*c - b^2) ≠ 0 := by
    intro he; apply nzG32
    calc _ = (a*c - b^2)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG33 : ((-a)*(b)-((b)/(c))*(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor18 : (a*c - 1) ≠ 0 := by
    intro he; apply nzG33
    calc _ = (a*c - 1)*(-b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG34 : ((b)*(b)-(-1 : ℂ)*(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have den0 : (-2*b) ≠ 0 := (by rw [show (-2*b) = (-2:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzb)))
  have den1 : (-a - b) ≠ 0 := (by rw [show (-a - b) = (-1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor5)))
  have den2 : (-a - c) ≠ 0 := (by rw [show (-a - c) = (-1:ℂ)*(a + c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor14)))
  have den3 : (-a*b + b*c) ≠ 0 := (by rw [show (-a*b + b*c) = (-1:ℂ)*(b)^1*(a - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor16)))
  have den4 : (-a*b*c + b) ≠ 0 := (by rw [show (-a*b*c + b) = (-1:ℂ)*(b)^1*(a*c - 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor18)))
  have den5 : (-a*c - b) ≠ 0 := (by rw [show (-a*c - b) = (-1:ℂ)*(a*c + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor13)))
  have den6 : (-b + c) ≠ 0 := (by rw [show (-b + c) = (-1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor8)))
  have den7 : (-b - 1) ≠ 0 := (by rw [show (-b - 1) = (-1:ℂ)*(b + 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)))
  have den8 : (-b*c + b) ≠ 0 := (by rw [show (-b*c + b) = (-1:ℂ)*(c - 1)^1*(b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor12)) (pow_ne_zero 1 nzb)))
  have den9 : (-b*c - b) ≠ 0 := (by rw [show (-b*c - b) = (-1:ℂ)*(b)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor11)))
  have den10 : (-c - 1) ≠ 0 := (by rw [show (-c - 1) = (-1:ℂ)*(c + 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor11)))
  have den11 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den12 : (1 - a) ≠ 0 := (by rw [show (1 - a) = (-1:ℂ)*(a - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor4)))
  have den13 : (1 - b) ≠ 0 := (by rw [show (1 - b) = (-1:ℂ)*(b - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor7)))
  have den14 : (2 : ℂ) ≠ 0 := (by rw [show (2 : ℂ) = (2:ℂ) by ring]; exact (by norm_num : (2:ℂ) ≠ 0))
  have den22 : (a^2 - b^2) ≠ 0 := (by rw [show (a^2 - b^2) = (1:ℂ)*(a - b)^1*(a + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor10)) (pow_ne_zero 1 factor5)))
  have den32 : (b^2 - 1) ≠ 0 := (by rw [show (b^2 - 1) = (1:ℂ)*(b - 1)^1*(b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor7)) (pow_ne_zero 1 factor3)))
  have e0raw : ((-b)-(b))*((1 : ℂ)-(a))*(((b)/(c))-(-1 : ℂ)) = (((b)/(c))-(b))*((1 : ℂ)-(-1 : ℂ))*((-b)-(a)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (2*a*b^2 + 2*a*b - 2*b^2*c - 2*b*c) = 0 := by
    calc _ = (((-b)-(b))*((1 : ℂ)-(a))*(((b)/(c))-(-1 : ℂ))-((((b)/(c))-(b))*((1 : ℂ)-(-1 : ℂ))*((-b)-(a))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,nza,factor6,factor5,factor14,factor4,factor10,factor16,den22,factor13,factor18,factor17,nzb,factor3,factor9,factor7,factor8,factor15,den32,nzc,factor11,factor12,nzG24,nzG11,nzG5,nzG21,nzG10,nzG6,nzG7,nzG8,nzG22,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG27,nzG29,nzG28,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : ((-a)-(c))*((1 : ℂ)-(b))*(((b)/(c))-(-1 : ℂ)) = (((b)/(c))-(c))*((1 : ℂ)-(-1 : ℂ))*((-a)-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : (a*b^2 + a*b*c + a*b - 2*a*c^2 - a*c + b^2*c + 2*b^2 - b*c^2 - b*c - c^2) = 0 := by
    calc _ = (((-a)-(c))*((1 : ℂ)-(b))*(((b)/(c))-(-1 : ℂ))-((((b)/(c))-(c))*((1 : ℂ)-(-1 : ℂ))*((-a)-(b))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,nza,factor6,factor5,factor14,factor4,factor10,factor16,den22,factor13,factor18,factor17,nzb,factor3,factor9,factor7,factor8,factor15,den32,nzc,factor11,factor12,nzG24,nzG11,nzG5,nzG21,nzG10,nzG6,nzG7,nzG8,nzG22,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG27,nzG29,nzG28,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : ((-a)-(c))*((-b)-(-1 : ℂ))*(((b)/(c))-(b)) = (((b)/(c))-(c))*((-b)-(b))*((-a)-(-1 : ℂ)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (-a*b^2*c - a*b^2 + 2*a*b*c^2 + a*b*c - a*b - b^2*c^2 + b^2*c + 2*b^2 - b*c^2 - b*c) = 0 := by
    calc _ = (((-a)-(c))*((-b)-(-1 : ℂ))*(((b)/(c))-(b))-((((b)/(c))-(c))*((-b)-(b))*((-a)-(-1 : ℂ))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,nza,factor6,factor5,factor14,factor4,factor10,factor16,den22,factor13,factor18,factor17,nzb,factor3,factor9,factor7,factor8,factor15,den32,nzc,factor11,factor12,nzG24,nzG11,nzG5,nzG21,nzG10,nzG6,nzG7,nzG8,nzG22,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG27,nzG29,nzG28,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : ((b)-(c))*((a)-(-1 : ℂ))*((-1 : ℂ)-(b)) = ((-1 : ℂ)-(c))*((a)-(b))*((b)-(-1 : ℂ)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (-a*b^2 + 2*a*b*c + 2*a*c + a - b^2*c - 2*b^2 - 2*b + c) = 0 := by
    calc _ = (((b)-(c))*((a)-(-1 : ℂ))*((-1 : ℂ)-(b))-(((-1 : ℂ)-(c))*((a)-(b))*((b)-(-1 : ℂ))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,nza,factor6,factor5,factor14,factor4,factor10,factor16,den22,factor13,factor18,factor17,nzb,factor3,factor9,factor7,factor8,factor15,den32,nzc,factor11,factor12,nzG24,nzG11,nzG5,nzG21,nzG10,nzG6,nzG7,nzG8,nzG22,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG27,nzG29,nzG28,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have z2 : zx L.p 2 = ((1-(a))/((-b)-(a))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z3 : zx L.p 3 = ((1-(b))/((-a)-(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z4 : zx L.p 4 = ((1-(-1 : ℂ))/(((b)/(c))-(-1 : ℂ))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have rat0 : (-a) = ((-a)/(1 : ℂ)) := by
    simp
  have rat1 : (-(-a)) = ((a)/(1 : ℂ)) := by
    calc _ = (-((-a)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat0
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat2 : ((b)/(c)) = ((b)/(c)) := by
    simp
  have rat3 : ((-(-a))*((b)/(c))) = ((a*b)/(c)) := by
    calc _ = (((a)/(1 : ℂ))*((b)/(c))) := congrArg₂ (fun a b : ℂ => a*b) rat1 rat2
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat4 : (c) = ((c)/(1 : ℂ)) := by
    simp
  have rat5 : (((-(-a))*((b)/(c)))*(c)) = ((a*b)/(1 : ℂ)) := by
    calc _ = (((a*b)/(c))*((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat3 rat4
         _ = _ := frac_mul (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat6 : (0 : ℂ) = ((0 : ℂ)/(1 : ℂ)) := by
    simp
  have rat7 : (1 : ℂ) = ((1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat8 : (b) = ((b)/(1 : ℂ)) := by
    simp
  have rat9 : ((1 : ℂ)-(b)) = ((1 - b)/(1 : ℂ)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat10 : ((-a)-(b)) = ((-a - b)/(1 : ℂ)) := by
    calc _ = (((-a)/(1 : ℂ))-((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat11 : (((1 : ℂ)-(b))/((-a)-(b))) = ((b - 1)/(a + b)) := by
    calc _ = (((1 - b)/(1 : ℂ))/((-a - b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat9 rat10
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (-a - b) = (-1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat12 : ((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))) = ((1 - b)/(a + b)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((b - 1)/(a + b))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat11
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat13 : (((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))))^2 = ((b^2 - 2*b + 1)/(a^2 + 2*a*b + b^2)) := by
    calc _ = (((1 - b)/(a + b)))^2 := congrArg (fun v : ℂ => v^2) rat12
         _ = _ := frac_sq (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat14 : ((((-(-a))*((b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))))^2) = ((a*b^3 - 2*a*b^2 + a*b)/(a^2 + 2*a*b + b^2)) := by
    calc _ = (((a*b)/(1 : ℂ))*((b^2 - 2*b + 1)/(a^2 + 2*a*b + b^2))) := congrArg₂ (fun a b : ℂ => a*b) rat5 rat13
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat15 : (((b)/(c))-(c)) = ((b - c^2)/(c)) := by
    calc _ = (((b)/(c))-((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat4
         _ = _ := frac_sub (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat16 : ((((b)/(c))-(c)))^2 = ((b^2 - 2*b*c^2 + c^4)/(c^2)) := by
    calc _ = (((b - c^2)/(c)))^2 := congrArg (fun v : ℂ => v^2) rat15
         _ = _ := frac_sq (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c^2) = (1:ℂ)*(c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzc))) (by ring)
  have rat17 : (((((-(-a))*((b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))))^2)/((((b)/(c))-(c)))^2) = ((a*b^3*c^2 - 2*a*b^2*c^2 + a*b*c^2)/((a + b)^2*(b - c^2)^2)) := by
    calc _ = (((a*b^3 - 2*a*b^2 + a*b)/(a^2 + 2*a*b + b^2))/((b^2 - 2*b*c^2 + c^4)/(c^2))) := congrArg₂ (fun a b : ℂ => a/b) rat14 rat16
         _ = _ := frac_div (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (b^2 - 2*b*c^2 + c^4) = (1:ℂ)*(b - c^2)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor15))) (by rw [show ((a + b)^2*(b - c^2)^2) = (1:ℂ)*(b - c^2)^2*(a + b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor15)) (pow_ne_zero 2 factor5))) (by ring)
  have rat18 : (a) = ((a)/(1 : ℂ)) := by
    simp
  have rat19 : (-(a)) = ((-a)/(1 : ℂ)) := by
    calc _ = (-((a)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat18
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat20 : ((-(a))*(b)) = ((-a*b)/(1 : ℂ)) := by
    calc _ = (((-a)/(1 : ℂ))*((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat19 rat8
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat21 : (-1 : ℂ) = ((-1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat22 : (((-(a))*(b))*(-1 : ℂ)) = ((a*b)/(1 : ℂ)) := by
    calc _ = (((-a*b)/(1 : ℂ))*((-1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat20 rat21
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat23 : ((1 : ℂ)-(a)) = ((1 - a)/(1 : ℂ)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat24 : (-b) = ((-b)/(1 : ℂ)) := by
    simp
  have rat25 : ((-b)-(a)) = ((-a - b)/(1 : ℂ)) := by
    calc _ = (((-b)/(1 : ℂ))-((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat24 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat26 : (((1 : ℂ)-(a))/((-b)-(a))) = ((a - 1)/(a + b)) := by
    calc _ = (((1 - a)/(1 : ℂ))/((-a - b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat23 rat25
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (-a - b) = (-1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat27 : ((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))) = ((b + 1)/(a + b)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a - 1)/(a + b))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat26
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat28 : (((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))))^2 = ((b^2 + 2*b + 1)/(a^2 + 2*a*b + b^2)) := by
    calc _ = (((b + 1)/(a + b)))^2 := congrArg (fun v : ℂ => v^2) rat27
         _ = _ := frac_sq (by rw [show (a + b) = (1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat29 : ((((-(a))*(b))*(-1 : ℂ))*(((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))))^2) = ((a*b^3 + 2*a*b^2 + a*b)/(a^2 + 2*a*b + b^2)) := by
    calc _ = (((a*b)/(1 : ℂ))*((b^2 + 2*b + 1)/(a^2 + 2*a*b + b^2))) := congrArg₂ (fun a b : ℂ => a*b) rat22 rat28
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat30 : ((b)-(-1 : ℂ)) = ((b + 1)/(1 : ℂ)) := by
    calc _ = (((b)/(1 : ℂ))-((-1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat8 rat21
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat31 : (((b)-(-1 : ℂ)))^2 = ((b^2 + 2*b + 1)/(1 : ℂ)) := by
    calc _ = (((b + 1)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat30
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat32 : (((((-(a))*(b))*(-1 : ℂ))*(((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))))^2)/(((b)-(-1 : ℂ)))^2) = ((a*b)/(a^2 + 2*a*b + b^2)) := by
    calc _ = (((a*b^3 + 2*a*b^2 + a*b)/(a^2 + 2*a*b + b^2))/((b^2 + 2*b + 1)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat29 rat31
         _ = _ := frac_div (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (b^2 + 2*b + 1) = (1:ℂ)*(b + 1)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor3))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat33 : ((((((-(-a))*((b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))))^2)/((((b)/(c))-(c)))^2)-(((((-(a))*(b))*(-1 : ℂ))*(((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))))^2)/(((b)-(-1 : ℂ)))^2)) = ((a*b^3*c^2 - a*b^3 - a*b*c^4 + a*b*c^2)/((a + b)^2*(b - c^2)^2)) := by
    calc _ = (((a*b^3*c^2 - 2*a*b^2*c^2 + a*b*c^2)/((a + b)^2*(b - c^2)^2))-((a*b)/(a^2 + 2*a*b + b^2))) := congrArg₂ (fun a b : ℂ => a-b) rat17 rat32
         _ = _ := frac_sub (by rw [show ((a + b)^2*(b - c^2)^2) = (1:ℂ)*(b - c^2)^2*(a + b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor15)) (pow_ne_zero 2 factor5))) (by rw [show (a^2 + 2*a*b + b^2) = (1:ℂ)*(a + b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show ((a + b)^2*(b - c^2)^2) = (1:ℂ)*(b - c^2)^2*(a + b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor15)) (pow_ne_zero 2 factor5))) (by ring)
  have e4raw : (((((-(-a))*((b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(b))/((-a)-(b)))))^2)/((((b)/(c))-(c)))^2) = (((((-(a))*(b))*(-1 : ℂ))*(((1 : ℂ)-(((1 : ℂ)-(a))/((-b)-(a)))))^2)/(((b)-(-1 : ℂ)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 3) (c := 4) (i := 1) (j := 2) (k := 3) (t := 5) (u := 6) (by decide +kernel))
  have e4 : (a*b^3*c^2 - a*b^3 - a*b*c^4 + a*b*c^2) = 0 := by
    rw [e4raw,sub_self] at rat33
    exact (div_eq_zero_iff.mp rat33.symm).resolve_right (by rw [show ((a + b)^2*(b - c^2)^2) = (1:ℂ)*(b - c^2)^2*(a + b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor15)) (pow_ne_zero 2 factor5)))
  exact LowerFive.reduced_0010122211_3 a b c e0 e1 e2 e3 e4 nza factor6 factor5 factor14 factor4 factor10 factor16 factor13 factor18 factor17 nzb factor3 factor9 factor7 factor8 factor15 nzc factor11 factor12
end Erdos831.Laurent
