module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0011021202_1 (L : Labelled [0,0,1,1,0,2,1,2,0,2]) (a b c : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (nzc : c ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = (a))
    (t03 : normSlope L.p 0 3 = ((b)/(c)))
    (t04 : normSlope L.p 0 4 = (-b))
    (t12 : normSlope L.p 1 2 = ((b)/(c)))
    (t13 : normSlope L.p 1 3 = (a))
    (t14 : normSlope L.p 1 4 = (b))
    (t23 : normSlope L.p 2 3 = (c^2))
    (t24 : normSlope L.p 2 4 = (-c))
    (t34 : normSlope L.p 3 4 = (c)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = (a) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = ((b)/(c)) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = (-b) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = ((b)/(c)) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = (a) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (b) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (c^2) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (-c) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (c) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor3 : (a - 1) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (a - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (b - c) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (b - c)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : ((a)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (a*c - b) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (a*c - b)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG4 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG5 : (((b)/(c))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (b + 1) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (b + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (b - 1) ≠ 0 := by
    intro he; apply nzG7
    calc _ = (b - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG8 : ((-b)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG9 : ((a)-((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG10 : ((a)-(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (a - c^2) ≠ 0 := by
    intro he; apply nzG10
    calc _ = (a - c^2)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG11 : (((b)/(c))-(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (b - c^3) ≠ 0 := by
    intro he; apply nzG11
    calc _ = (b - c^3)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG12 : ((a)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (a + b) ≠ 0 := by
    intro he; apply nzG12
    calc _ = (a + b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG13 : ((a)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (a + c) ≠ 0 := by
    intro he; apply nzG13
    calc _ = (a + c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG14 : ((-b)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG15 : (((b)/(c))-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (c + 1) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (c + 1)*(b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : (((b)/(c))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (b - c^2) ≠ 0 := by
    intro he; apply nzG16
    calc _ = (b - c^2)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG17 : ((-b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (b + c) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (b + c)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : (((b)/(c))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG19 : (((b)/(c))-(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG20 : ((a)-(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG21 : (((b)/(c))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (c - 1) ≠ 0 := by
    intro he; apply nzG21
    calc _ = (c - 1)*(-b)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG22 : (((b)/(c))-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (b + c^2) ≠ 0 := by
    intro he; apply nzG22
    calc _ = (b + c^2)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG23 : ((b)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG24 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (a - b) ≠ 0 := by
    intro he; apply nzG24
    calc _ = (a - b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG25 : ((a)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor18 : (a - c) ≠ 0 := by
    intro he; apply nzG25
    calc _ = (a - c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG26 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG27 : ((c^2)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG28 : ((c^2)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((-c)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG30 : ((a)*(a)-((b)/(c))*((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor19 : (a*c + b) ≠ 0 := by
    intro he; apply nzG30
    calc _ = (a*c + b)*(a*c - b)/(c^2) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG31 : ((a)*(b)-(-b)*((b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG32 : (((b)/(c))*(b)-(-b)*(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG33 : (((b)/(c))*(-c)-(-b)*(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG34 : ((a)*(-c)-(b)*(c^2)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor20 : (a + b*c) ≠ 0 := by
    intro he; apply nzG34
    calc _ = (a + b*c)*(-c)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have den0 : (-2*b) ≠ 0 := (by rw [show (-2*b) = (-2:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzb)))
  have den1 : (-2*c) ≠ 0 := (by rw [show (-2*c) = (-2:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzc)))
  have den2 : (-a*c + b) ≠ 0 := (by rw [show (-a*c + b) = (-1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor5)))
  have den3 : (-a*c - b*c^2) ≠ 0 := (by rw [show (-a*c - b*c^2) = (-1:ℂ)*(c)^1*(a + b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor20)))
  have den4 : (-b + c) ≠ 0 := (by rw [show (-b + c) = (-1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor4)))
  have den5 : (-b - c) ≠ 0 := (by rw [show (-b - c) = (-1:ℂ)*(b + c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor14)))
  have den6 : (-b*c + b) ≠ 0 := (by rw [show (-b*c + b) = (-1:ℂ)*(c - 1)^1*(b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor15)) (pow_ne_zero 1 nzb)))
  have den7 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den8 : (1 - a) ≠ 0 := (by rw [show (1 - a) = (-1:ℂ)*(a - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)))
  have den9 : (1 - b) ≠ 0 := (by rw [show (1 - b) = (-1:ℂ)*(b - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor7)))
  have den18 : (a^2*c^2 - b^2) ≠ 0 := (by rw [show (a^2*c^2 - b^2) = (1:ℂ)*(a*c - b)^1*(a*c + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5)) (pow_ne_zero 1 factor19)))
  have den19 : (a*b*c + b^2) ≠ 0 := (by rw [show (a*b*c + b^2) = (1:ℂ)*(b)^1*(a*c + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor19)))
  have den30 : (b*c + b) ≠ 0 := (by rw [show (b*c + b) = (1:ℂ)*(b)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor12)))
  have den31 : (b*c^2 - b) ≠ 0 := (by rw [show (b*c^2 - b) = (1:ℂ)*(c - 1)^1*(b)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor15)) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor12)))
  have den35 : (c^2) ≠ 0 := (by rw [show (c^2) = (1:ℂ)*(c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzc)))
  have den36 : (c^2 + c) ≠ 0 := (by rw [show (c^2 + c) = (1:ℂ)*(c)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor12)))
  have den37 : (c^2 - c) ≠ 0 := (by rw [show (c^2 - c) = (1:ℂ)*(c - 1)^1*(c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor15)) (pow_ne_zero 1 nzc)))
  have e0raw : ((a)-(c^2))*((1 : ℂ)-((b)/(c)))*(((b)/(c))-(a)) = (((b)/(c))-(c^2))*((1 : ℂ)-(a))*((a)-((b)/(c))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (2*a^2*b*c - a^2*c^4 - a^2*c^2 - 2*a*b^2 + 2*a*c^4 + b^2*c^2 + b^2 - 2*b*c^3) = 0 := by
    calc _ = (((a)-(c^2))*((1 : ℂ)-((b)/(c)))*(((b)/(c))-(a))-((((b)/(c))-(c^2))*((1 : ℂ)-(a))*((a)-((b)/(c)))))*(c^2) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,nza,factor10,factor20,factor11,factor3,factor17,factor18,factor8,den18,den19,factor19,factor5,nzb,factor6,factor14,factor16,factor7,factor4,factor13,factor9,den30,den31,nzc,factor12,factor15,den35,den36,den37,nzG4,nzG3,nzG9,nzG18,nzG6,nzG7,nzG8,nzG20,nzG19,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : ((a)-(-c))*((1 : ℂ)-((b)/(c)))*((-b)-(b)) = ((-b)-(-c))*((1 : ℂ)-(b))*((a)-((b)/(c))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : (-a*b^2*c + 2*a*b^2 + a*b*c^2 - a*b*c - a*c^2 + b^3 + b^2*c - b^2 - 2*b*c^2 + b*c) = 0 := by
    calc _ = (((a)-(-c))*((1 : ℂ)-((b)/(c)))*((-b)-(b))-(((-b)-(-c))*((1 : ℂ)-(b))*((a)-((b)/(c)))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,nza,factor10,factor20,factor11,factor3,factor17,factor18,factor8,den18,den19,factor19,factor5,nzb,factor6,factor14,factor16,factor7,factor4,factor13,factor9,den30,den31,nzc,factor12,factor15,den35,den36,den37,nzG4,nzG3,nzG9,nzG18,nzG6,nzG7,nzG8,nzG20,nzG19,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : (((b)/(c))-(c))*((1 : ℂ)-(a))*((-b)-(b)) = ((-b)-(c))*((1 : ℂ)-(b))*(((b)/(c))-(a)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (a*b^2*c + 2*a*b^2 - a*b*c^2 - a*b*c - a*c^2 - b^3 - b^2*c - b^2 + 2*b*c^2 + b*c) = 0 := by
    calc _ = ((((b)/(c))-(c))*((1 : ℂ)-(a))*((-b)-(b))-(((-b)-(c))*((1 : ℂ)-(b))*(((b)/(c))-(a))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,nza,factor10,factor20,factor11,factor3,factor17,factor18,factor8,den18,den19,factor19,factor5,nzb,factor6,factor14,factor16,factor7,factor4,factor13,factor9,den30,den31,nzc,factor12,factor15,den35,den36,den37,nzG4,nzG3,nzG9,nzG18,nzG6,nzG7,nzG8,nzG20,nzG19,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : (((b)/(c))-(c))*((a)-(c^2))*((-b)-(-c)) = ((-b)-(c))*((a)-(-c))*(((b)/(c))-(c^2)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (-a*b*c^2 + a*b*c + 2*a*b - a*c^3 - a*c^2 + b^2*c + b^2 - 2*b*c^3 - b*c^2 + b*c) = 0 := by
    calc _ = ((((b)/(c))-(c))*((a)-(c^2))*((-b)-(-c))-(((-b)-(c))*((a)-(-c))*(((b)/(c))-(c^2))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,nza,factor10,factor20,factor11,factor3,factor17,factor18,factor8,den18,den19,factor19,factor5,nzb,factor6,factor14,factor16,factor7,factor4,factor13,factor9,den30,den31,nzc,factor12,factor15,den35,den36,den37,nzG4,nzG3,nzG9,nzG18,nzG6,nzG7,nzG8,nzG20,nzG19,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have e4raw : ((a)-(c))*(((b)/(c))-(c^2))*((b)-(-c)) = ((b)-(c))*(((b)/(c))-(-c))*((a)-(c^2)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e4 : (-a*b*c^2 - a*b*c + 2*a*b - a*c^3 + a*c^2 + b^2*c - b^2 + 2*b*c^3 - b*c^2 - b*c) = 0 := by
    calc _ = (((a)-(c))*(((b)/(c))-(c^2))*((b)-(-c))-(((b)-(c))*(((b)/(c))-(-c))*((a)-(c^2))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,nza,factor10,factor20,factor11,factor3,factor17,factor18,factor8,den18,den19,factor19,factor5,nzb,factor6,factor14,factor16,factor7,factor4,factor13,factor9,den30,den31,nzc,factor12,factor15,den35,den36,den37,nzG4,nzG3,nzG9,nzG18,nzG6,nzG7,nzG8,nzG20,nzG19,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e4raw,sub_self,zero_mul]
  have z2 : zx L.p 2 = ((1-((b)/(c)))/((a)-((b)/(c)))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z3 : zx L.p 3 = ((1-(a))/(((b)/(c))-(a))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z4 : zx L.p 4 = ((1-(b))/((-b)-(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have rat0 : (1 : ℂ) = ((1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat1 : (-(1 : ℂ)) = ((-1 : ℂ)/(1 : ℂ)) := by
    calc _ = (-((1 : ℂ)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat0
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat2 : (-b) = ((-b)/(1 : ℂ)) := by
    simp
  have rat3 : ((-(1 : ℂ))*(-b)) = ((b)/(1 : ℂ)) := by
    calc _ = (((-1 : ℂ)/(1 : ℂ))*((-b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat1 rat2
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat4 : (b) = ((b)/(1 : ℂ)) := by
    simp
  have rat5 : (((-(1 : ℂ))*(-b))*(b)) = ((b^2)/(1 : ℂ)) := by
    calc _ = (((b)/(1 : ℂ))*((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat3 rat4
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat6 : (0 : ℂ) = ((0 : ℂ)/(1 : ℂ)) := by
    simp
  have rat7 : ((0 : ℂ)-(1 : ℂ)) = ((-1 : ℂ)/(1 : ℂ)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat0
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat8 : (((0 : ℂ)-(1 : ℂ)))^2 = ((1 : ℂ)/(1 : ℂ)) := by
    calc _ = (((-1 : ℂ)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat7
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat9 : ((((-(1 : ℂ))*(-b))*(b))*(((0 : ℂ)-(1 : ℂ)))^2) = ((b^2)/(1 : ℂ)) := by
    calc _ = (((b^2)/(1 : ℂ))*((1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat5 rat8
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat10 : ((-b)-(b)) = ((-2*b)/(1 : ℂ)) := by
    calc _ = (((-b)/(1 : ℂ))-((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat4
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat11 : (((-b)-(b)))^2 = ((4*b^2)/(1 : ℂ)) := by
    calc _ = (((-2*b)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat10
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat12 : (((((-(1 : ℂ))*(-b))*(b))*(((0 : ℂ)-(1 : ℂ)))^2)/(((-b)-(b)))^2) = ((1 : ℂ)/(4 : ℂ)) := by
    calc _ = (((b^2)/(1 : ℂ))/((4*b^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat9 rat11
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (4*b^2) = (4:ℂ)*(b)^2 by ring]; exact (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 2 nzb))) (by rw [show (4 : ℂ) = (4:ℂ) by ring]; exact (by norm_num : (4:ℂ) ≠ 0)) (by ring)
  have rat13 : (a) = ((a)/(1 : ℂ)) := by
    simp
  have rat14 : (-(a)) = ((-a)/(1 : ℂ)) := by
    calc _ = (-((a)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat13
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat15 : ((b)/(c)) = ((b)/(c)) := by
    simp
  have rat16 : ((-(a))*((b)/(c))) = ((-a*b)/(c)) := by
    calc _ = (((-a)/(1 : ℂ))*((b)/(c))) := congrArg₂ (fun a b : ℂ => a*b) rat14 rat15
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat17 : (c^2) = ((c^2)/(1 : ℂ)) := by
    simp
  have rat18 : (((-(a))*((b)/(c)))*(c^2)) = ((-a*b*c)/(1 : ℂ)) := by
    calc _ = (((-a*b)/(c))*((c^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat16 rat17
         _ = _ := frac_mul (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat19 : ((1 : ℂ)-((b)/(c))) = ((-b + c)/(c)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((b)/(c))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat15
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat20 : ((a)-((b)/(c))) = ((a*c - b)/(c)) := by
    calc _ = (((a)/(1 : ℂ))-((b)/(c))) := congrArg₂ (fun a b : ℂ => a-b) rat13 rat15
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat21 : (((1 : ℂ)-((b)/(c)))/((a)-((b)/(c)))) = ((-b + c)/(a*c - b)) := by
    calc _ = (((-b + c)/(c))/((a*c - b)/(c))) := congrArg₂ (fun a b : ℂ => a/b) rat19 rat20
         _ = _ := frac_div (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (a*c - b) = (1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a*c - b) = (1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat22 : ((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))) = ((b - c)/(a*c - b)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((-b + c)/(a*c - b))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat21
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a*c - b) = (1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a*c - b) = (1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat23 : (((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))))^2 = ((b^2 - 2*b*c + c^2)/(a^2*c^2 - 2*a*b*c + b^2)) := by
    calc _ = (((b - c)/(a*c - b)))^2 := congrArg (fun v : ℂ => v^2) rat22
         _ = _ := frac_sq (by rw [show (a*c - b) = (1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (a^2*c^2 - 2*a*b*c + b^2) = (1:ℂ)*(a*c - b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat24 : ((((-(a))*((b)/(c)))*(c^2))*(((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))))^2) = ((-a*b^3*c + 2*a*b^2*c^2 - a*b*c^3)/(a^2*c^2 - 2*a*b*c + b^2)) := by
    calc _ = (((-a*b*c)/(1 : ℂ))*((b^2 - 2*b*c + c^2)/(a^2*c^2 - 2*a*b*c + b^2))) := congrArg₂ (fun a b : ℂ => a*b) rat18 rat23
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2*c^2 - 2*a*b*c + b^2) = (1:ℂ)*(a*c - b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (a^2*c^2 - 2*a*b*c + b^2) = (1:ℂ)*(a*c - b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat25 : (((b)/(c))-(c^2)) = ((b - c^3)/(c)) := by
    calc _ = (((b)/(c))-((c^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat15 rat17
         _ = _ := frac_sub (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat26 : ((((b)/(c))-(c^2)))^2 = ((b^2 - 2*b*c^3 + c^6)/(c^2)) := by
    calc _ = (((b - c^3)/(c)))^2 := congrArg (fun v : ℂ => v^2) rat25
         _ = _ := frac_sq (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c^2) = (1:ℂ)*(c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzc))) (by ring)
  have rat27 : (((((-(a))*((b)/(c)))*(c^2))*(((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))))^2)/((((b)/(c))-(c^2)))^2) = ((-a*b^3*c^3 + 2*a*b^2*c^4 - a*b*c^5)/((b - c^3)^2*(a*c - b)^2)) := by
    calc _ = (((-a*b^3*c + 2*a*b^2*c^2 - a*b*c^3)/(a^2*c^2 - 2*a*b*c + b^2))/((b^2 - 2*b*c^3 + c^6)/(c^2))) := congrArg₂ (fun a b : ℂ => a/b) rat24 rat26
         _ = _ := frac_div (by rw [show (a^2*c^2 - 2*a*b*c + b^2) = (1:ℂ)*(a*c - b)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (b^2 - 2*b*c^3 + c^6) = (1:ℂ)*(b - c^3)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor9))) (by rw [show ((b - c^3)^2*(a*c - b)^2) = (1:ℂ)*(b - c^3)^2*(a*c - b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor9)) (pow_ne_zero 2 factor5))) (by ring)
  have rat28 : ((((((-(1 : ℂ))*(-b))*(b))*(((0 : ℂ)-(1 : ℂ)))^2)/(((-b)-(b)))^2)-(((((-(a))*((b)/(c)))*(c^2))*(((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))))^2)/((((b)/(c))-(c^2)))^2)) = ((a*(a*(b*(b*c^2 - 2*c^5) + c^8) + b*(b*(b*c*(4*c^2 - 2) - 4*c^4) + c^5*(4 - 2*c^2))) + b^2*(b*(b - 2*c^3) + c^6))/(4*(b - c^3)^2*(a*c - b)^2)) := by
    calc _ = (((1 : ℂ)/(4 : ℂ))-((-a*b^3*c^3 + 2*a*b^2*c^4 - a*b*c^5)/((b - c^3)^2*(a*c - b)^2))) := congrArg₂ (fun a b : ℂ => a-b) rat12 rat27
         _ = _ := frac_sub (by rw [show (4 : ℂ) = (4:ℂ) by ring]; exact (by norm_num : (4:ℂ) ≠ 0)) (by rw [show ((b - c^3)^2*(a*c - b)^2) = (1:ℂ)*(b - c^3)^2*(a*c - b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor9)) (pow_ne_zero 2 factor5))) (by rw [show (4*(b - c^3)^2*(a*c - b)^2) = (4:ℂ)*(b - c^3)^2*(a*c - b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 2 factor9)) (pow_ne_zero 2 factor5))) (by ring)
  have e5raw : (((((-(1 : ℂ))*(-b))*(b))*(((0 : ℂ)-(1 : ℂ)))^2)/(((-b)-(b)))^2) = (((((-(a))*((b)/(c)))*(c^2))*(((0 : ℂ)-(((1 : ℂ)-((b)/(c)))/((a)-((b)/(c))))))^2)/((((b)/(c))-(c^2)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 1) (c := 4) (i := 0) (j := 2) (k := 3) (t := 2) (u := 3) (by decide +kernel))
  have e5 : (a*(a*(b*(b*c^2 - 2*c^5) + c^8) + b*(b*(b*c*(4*c^2 - 2) - 4*c^4) + c^5*(4 - 2*c^2))) + b^2*(b*(b - 2*c^3) + c^6)) = 0 := by
    rw [e5raw,sub_self] at rat28
    exact (div_eq_zero_iff.mp rat28.symm).resolve_right (by rw [show (4*(b - c^3)^2*(a*c - b)^2) = (4:ℂ)*(b - c^3)^2*(a*c - b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 2 factor9)) (pow_ne_zero 2 factor5)))
  exact LowerFive.reduced_0011021202_1 a b c e0 e1 e2 e3 e4 e5 nza factor10 factor20 factor11 factor3 factor17 factor18 factor8 factor19 factor5 nzb factor6 factor14 factor16 factor7 factor4 factor13 factor9 nzc factor12 factor15
end Erdos831.Laurent
