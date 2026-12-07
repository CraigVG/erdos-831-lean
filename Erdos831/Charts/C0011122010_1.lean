module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0011122010_1 (L : Labelled [0,0,1,1,1,2,2,0,1,0]) (a b c : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (nzc : c ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = (a))
    (t03 : normSlope L.p 0 3 = (-c))
    (t04 : normSlope L.p 0 4 = ((-b)/(c)))
    (t12 : normSlope L.p 1 2 = ((a*c)/(b)))
    (t13 : normSlope L.p 1 3 = (-b))
    (t14 : normSlope L.p 1 4 = (a))
    (t23 : normSlope L.p 2 3 = (b))
    (t24 : normSlope L.p 2 4 = (1 : ℂ))
    (t34 : normSlope L.p 3 4 = (c)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = (a) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = (-c) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = ((-b)/(c)) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = ((a*c)/(b)) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = (-b) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (a) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (b) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (1 : ℂ) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (c) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor3 : (a - 1) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (a - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (a*c - b) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (a*c - b)*(-1 : ℂ)/(b) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : ((a)-((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (b - c) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (b - c)*(a)/(b) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (c + 1) ≠ 0 := by
    intro he; apply nzG3
    calc _ = (c + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG4 : ((1 : ℂ)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (b + 1) ≠ 0 := by
    intro he; apply nzG4
    calc _ = (b + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG5 : ((-c)-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-((-b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (b + c) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (b + c)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG8 : (((-b)/(c))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (a*c + b) ≠ 0 := by
    intro he; apply nzG8
    calc _ = (a*c + b)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG9 : ((a)-(-c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (a + c) ≠ 0 := by
    intro he; apply nzG9
    calc _ = (a + c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG10 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (a - b) ≠ 0 := by
    intro he; apply nzG10
    calc _ = (a - b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG11 : ((-c)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG12 : ((a)-((-b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG13 : ((a)-(1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG14 : (((-b)/(c))-(1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG15 : ((-c)-((-b)/(c))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (b - c^2) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (b - c^2)*(1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : ((-c)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG17 : (((-b)/(c))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (b + c^2) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (b + c^2)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : (((a*c)/(b))-(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (a*c + b^2) ≠ 0 := by
    intro he; apply nzG18
    calc _ = (a*c + b^2)*(1 : ℂ)/(b) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG19 : (((a*c)/(b))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (a*c - b^2) ≠ 0 := by
    intro he; apply nzG19
    calc _ = (a*c - b^2)*(1 : ℂ)/(b) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG20 : ((-b)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG21 : (((a*c)/(b))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG22 : (((a*c)/(b))-(1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG23 : ((a)-(1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG24 : ((-b)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (a + b) ≠ 0 := by
    intro he; apply nzG24
    calc _ = (a + b)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG25 : ((-b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG26 : ((a)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (a - c) ≠ 0 := by
    intro he; apply nzG26
    calc _ = (a - c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG27 : ((b)-(1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor18 : (b - 1) ≠ 0 := by
    intro he; apply nzG27
    calc _ = (b - 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG28 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((1 : ℂ)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor19 : (c - 1) ≠ 0 := by
    intro he; apply nzG29
    calc _ = (c - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG30 : ((a)*(-b)-(-c)*((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG31 : ((a)*(a)-((-b)/(c))*((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor20 : (a + 1) ≠ 0 := by
    intro he; apply nzG31
    calc _ = (a + 1)*(a)/(1 : ℂ) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG32 : ((-c)*(a)-((-b)/(c))*(-b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor21 : (a*c^2 + b^2) ≠ 0 := by
    intro he; apply nzG32
    calc _ = (a*c^2 + b^2)*(-1 : ℂ)/(c) := by field_simp [nza,nzb,nzc] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG33 : ((-c)*(1 : ℂ)-((-b)/(c))*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG34 : ((-b)*(1 : ℂ)-(a)*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have den0 : (-2*b) ≠ 0 := (by rw [show (-2*b) = (-2:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzb)))
  have den1 : (-2*c) ≠ 0 := (by rw [show (-2*c) = (-2:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 nzc)))
  have den2 : (-a - b) ≠ 0 := (by rw [show (-a - b) = (-1:ℂ)*(a + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor16)))
  have den3 : (-a*b + a*c) ≠ 0 := (by rw [show (-a*b + a*c) = (-1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5)))
  have den4 : (-a*b - b) ≠ 0 := (by rw [show (-a*b - b) = (-1:ℂ)*(b)^1*(a + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor20)))
  have den5 : (-a*b^2 + a*c^2) ≠ 0 := (by rw [show (-a*b^2 + a*c^2) = (-1:ℂ)*(a)^1*(b - c)^1*(b + c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5)) (pow_ne_zero 1 factor8)))
  have den6 : (-a*c + b) ≠ 0 := (by rw [show (-a*c + b) = (-1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor4)))
  have den7 : (-a*c - b) ≠ 0 := (by rw [show (-a*c - b) = (-1:ℂ)*(a*c + b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor9)))
  have den8 : (-a*c^2 - b^2) ≠ 0 := (by rw [show (-a*c^2 - b^2) = (-1:ℂ)*(a*c^2 + b^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor21)))
  have den9 : (-b - c) ≠ 0 := (by rw [show (-b - c) = (-1:ℂ)*(b + c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor8)))
  have den10 : (-b - c^2) ≠ 0 := (by rw [show (-b - c^2) = (-1:ℂ)*(b + c^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor13)))
  have den11 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den12 : (1 - a) ≠ 0 := (by rw [show (1 - a) = (-1:ℂ)*(a - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor3)))
  have den13 : (1 - c) ≠ 0 := (by rw [show (1 - c) = (-1:ℂ)*(c - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor19)))
  have den21 : (a^2 + a) ≠ 0 := (by rw [show (a^2 + a) = (1:ℂ)*(a)^1*(a + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor20)))
  have den22 : (a*b - a*c) ≠ 0 := (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5)))
  have den35 : (b^2 - c^2) ≠ 0 := (by rw [show (b^2 - c^2) = (1:ℂ)*(b - c)^1*(b + c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5)) (pow_ne_zero 1 factor8)))
  have e0raw : ((a)-(b))*((1 : ℂ)-((a*c)/(b)))*((-c)-(-b)) = ((-c)-(b))*((1 : ℂ)-(-b))*((a)-((a*c)/(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (-a^2*b*c + a^2*c^2 + a*b^3 + a*b^2*c + 2*a*b^2 - 2*a*b*c^2 - a*b*c - a*c^2 - b^3 + b^2*c) = 0 := by
    calc _ = (((a)-(b))*((1 : ℂ)-((a*c)/(b)))*((-c)-(-b))-(((-c)-(b))*((1 : ℂ)-(-b))*((a)-((a*c)/(b)))))*(b) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,nza,factor20,factor16,factor10,factor3,factor11,factor17,den21,den22,factor9,factor14,factor4,factor15,factor21,nzb,factor7,factor8,factor13,factor18,factor5,factor12,den35,nzc,factor6,factor19,nzG7,nzG1,nzG2,nzG3,nzG4,nzG28,nzG6,nzG8,nzG9,nzG10,nzG25,nzG12,nzG23,nzG14,nzG15,nzG16,nzG17,nzG18,nzG19,nzG20,nzG21,nzG22,nzG24,nzG26,nzG27,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : ((a)-(1 : ℂ))*((1 : ℂ)-((a*c)/(b)))*(((-b)/(c))-(a)) = (((-b)/(c))-(1 : ℂ))*((1 : ℂ)-(a))*((a)-((a*c)/(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : (a^3*c^2 - a^2*b^2 - a*c^2 + b^2) = 0 := by
    calc _ = (((a)-(1 : ℂ))*((1 : ℂ)-((a*c)/(b)))*(((-b)/(c))-(a))-((((-b)/(c))-(1 : ℂ))*((1 : ℂ)-(a))*((a)-((a*c)/(b)))))*(b*c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,nza,factor20,factor16,factor10,factor3,factor11,factor17,den21,den22,factor9,factor14,factor4,factor15,factor21,nzb,factor7,factor8,factor13,factor18,factor5,factor12,den35,nzc,factor6,factor19,nzG7,nzG1,nzG2,nzG3,nzG4,nzG28,nzG6,nzG8,nzG9,nzG10,nzG25,nzG12,nzG23,nzG14,nzG15,nzG16,nzG17,nzG18,nzG19,nzG20,nzG21,nzG22,nzG24,nzG26,nzG27,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : ((-c)-(c))*((1 : ℂ)-(-b))*(((-b)/(c))-(a)) = (((-b)/(c))-(c))*((1 : ℂ)-(a))*((-c)-(-b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (-a*b^2 + a*b*c^2 + a*b*c + a*c^3 + 2*a*c^2 + 2*b^2*c + b^2 + b*c^2 + b*c - c^3) = 0 := by
    calc _ = (((-c)-(c))*((1 : ℂ)-(-b))*(((-b)/(c))-(a))-((((-b)/(c))-(c))*((1 : ℂ)-(a))*((-c)-(-b))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,nza,factor20,factor16,factor10,factor3,factor11,factor17,den21,den22,factor9,factor14,factor4,factor15,factor21,nzb,factor7,factor8,factor13,factor18,factor5,factor12,den35,nzc,factor6,factor19,nzG7,nzG1,nzG2,nzG3,nzG4,nzG28,nzG6,nzG8,nzG9,nzG10,nzG25,nzG12,nzG23,nzG14,nzG15,nzG16,nzG17,nzG18,nzG19,nzG20,nzG21,nzG22,nzG24,nzG26,nzG27,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : ((-c)-(c))*((a)-(b))*(((-b)/(c))-(1 : ℂ)) = (((-b)/(c))-(c))*((a)-(1 : ℂ))*((-c)-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (-a*b^2 - a*b*c^2 + a*b*c - a*c^3 + 2*a*c^2 - 2*b^2*c + b^2 - b*c^2 + b*c + c^3) = 0 := by
    calc _ = (((-c)-(c))*((a)-(b))*(((-b)/(c))-(1 : ℂ))-((((-b)/(c))-(c))*((a)-(1 : ℂ))*((-c)-(b))))*(c) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,nza,factor20,factor16,factor10,factor3,factor11,factor17,den21,den22,factor9,factor14,factor4,factor15,factor21,nzb,factor7,factor8,factor13,factor18,factor5,factor12,den35,nzc,factor6,factor19,nzG7,nzG1,nzG2,nzG3,nzG4,nzG28,nzG6,nzG8,nzG9,nzG10,nzG25,nzG12,nzG23,nzG14,nzG15,nzG16,nzG17,nzG18,nzG19,nzG20,nzG21,nzG22,nzG24,nzG26,nzG27,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have e4raw : ((-b)-(c))*(((a*c)/(b))-(b))*((a)-(1 : ℂ)) = ((a)-(c))*(((a*c)/(b))-(1 : ℂ))*((-b)-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e4 : (a^2*b*c - a^2*c^2 + a*b^3 + a*b^2*c - 2*a*b^2 - 2*a*b*c^2 + a*b*c + a*c^2 - b^3 + b^2*c) = 0 := by
    calc _ = (((-b)-(c))*(((a*c)/(b))-(b))*((a)-(1 : ℂ))-(((a)-(c))*(((a*c)/(b))-(1 : ℂ))*((-b)-(b))))*(b) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,nza,factor20,factor16,factor10,factor3,factor11,factor17,den21,den22,factor9,factor14,factor4,factor15,factor21,nzb,factor7,factor8,factor13,factor18,factor5,factor12,den35,nzc,factor6,factor19,nzG7,nzG1,nzG2,nzG3,nzG4,nzG28,nzG6,nzG8,nzG9,nzG10,nzG25,nzG12,nzG23,nzG14,nzG15,nzG16,nzG17,nzG18,nzG19,nzG20,nzG21,nzG22,nzG24,nzG26,nzG27,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e4raw,sub_self,zero_mul]
  have z2 : zx L.p 2 = ((1-((a*c)/(b)))/((a)-((a*c)/(b)))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z3 : zx L.p 3 = ((1-(-b))/((-c)-(-b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z4 : zx L.p 4 = ((1-(a))/(((-b)/(c))-(a))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have rat0 : (-c) = ((-c)/(1 : ℂ)) := by
    simp
  have rat1 : (-(-c)) = ((c)/(1 : ℂ)) := by
    calc _ = (-((-c)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat0
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat2 : ((-b)/(c)) = ((-b)/(c)) := by
    simp
  have rat3 : ((-(-c))*((-b)/(c))) = ((-b)/(1 : ℂ)) := by
    calc _ = (((c)/(1 : ℂ))*((-b)/(c))) := congrArg₂ (fun a b : ℂ => a*b) rat1 rat2
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat4 : (c) = ((c)/(1 : ℂ)) := by
    simp
  have rat5 : (((-(-c))*((-b)/(c)))*(c)) = ((-b*c)/(1 : ℂ)) := by
    calc _ = (((-b)/(1 : ℂ))*((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat3 rat4
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat6 : (0 : ℂ) = ((0 : ℂ)/(1 : ℂ)) := by
    simp
  have rat7 : (1 : ℂ) = ((1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat8 : (-b) = ((-b)/(1 : ℂ)) := by
    simp
  have rat9 : ((1 : ℂ)-(-b)) = ((b + 1)/(1 : ℂ)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((-b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat10 : ((-c)-(-b)) = ((b - c)/(1 : ℂ)) := by
    calc _ = (((-c)/(1 : ℂ))-((-b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat11 : (((1 : ℂ)-(-b))/((-c)-(-b))) = ((b + 1)/(b - c)) := by
    calc _ = (((b + 1)/(1 : ℂ))/((b - c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat9 rat10
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b - c) = (1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (b - c) = (1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat12 : ((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))) = ((-b - 1)/(b - c)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((b + 1)/(b - c))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat11
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b - c) = (1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (b - c) = (1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by ring)
  have rat13 : (((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))))^2 = ((b^2 + 2*b + 1)/(b^2 - 2*b*c + c^2)) := by
    calc _ = (((-b - 1)/(b - c)))^2 := congrArg (fun v : ℂ => v^2) rat12
         _ = _ := frac_sq (by rw [show (b - c) = (1:ℂ)*(b - c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor5))) (by rw [show (b^2 - 2*b*c + c^2) = (1:ℂ)*(b - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat14 : ((((-(-c))*((-b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))))^2) = ((-b^3*c - 2*b^2*c - b*c)/(b^2 - 2*b*c + c^2)) := by
    calc _ = (((-b*c)/(1 : ℂ))*((b^2 + 2*b + 1)/(b^2 - 2*b*c + c^2))) := congrArg₂ (fun a b : ℂ => a*b) rat5 rat13
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b^2 - 2*b*c + c^2) = (1:ℂ)*(b - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (b^2 - 2*b*c + c^2) = (1:ℂ)*(b - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by ring)
  have rat15 : (((-b)/(c))-(c)) = ((-b - c^2)/(c)) := by
    calc _ = (((-b)/(c))-((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat4
         _ = _ := frac_sub (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by ring)
  have rat16 : ((((-b)/(c))-(c)))^2 = ((b^2 + 2*b*c^2 + c^4)/(c^2)) := by
    calc _ = (((-b - c^2)/(c)))^2 := congrArg (fun v : ℂ => v^2) rat15
         _ = _ := frac_sq (by rw [show (c) = (1:ℂ)*(c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzc))) (by rw [show (c^2) = (1:ℂ)*(c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzc))) (by ring)
  have rat17 : (((((-(-c))*((-b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))))^2)/((((-b)/(c))-(c)))^2) = ((-b^3*c^3 - 2*b^2*c^3 - b*c^3)/(b^4 + 2*b^3*c^2 - 2*b^3*c + b^2*c^4 - 4*b^2*c^3 + b^2*c^2 - 2*b*c^5 + 2*b*c^4 + c^6)) := by
    calc _ = (((-b^3*c - 2*b^2*c - b*c)/(b^2 - 2*b*c + c^2))/((b^2 + 2*b*c^2 + c^4)/(c^2))) := congrArg₂ (fun a b : ℂ => a/b) rat14 rat16
         _ = _ := frac_div (by rw [show (b^2 - 2*b*c + c^2) = (1:ℂ)*(b - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5))) (by rw [show (b^2 + 2*b*c^2 + c^4) = (1:ℂ)*(b + c^2)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor13))) (by rw [show (b^4 + 2*b^3*c^2 - 2*b^3*c + b^2*c^4 - 4*b^2*c^3 + b^2*c^2 - 2*b*c^5 + 2*b*c^4 + c^6) = (1:ℂ)*(b - c)^2*(b + c^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5)) (pow_ne_zero 2 factor13))) (by ring)
  have rat18 : ((a*c)/(b)) = ((a*c)/(b)) := by
    simp
  have rat19 : (-((a*c)/(b))) = ((-a*c)/(b)) := by
    calc _ = (-((a*c)/(b))) := congrArg (fun v : ℂ => -v) rat18
         _ = _ := frac_neg (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by ring)
  have rat20 : ((-((a*c)/(b)))*(-b)) = ((a*c)/(1 : ℂ)) := by
    calc _ = (((-a*c)/(b))*((-b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat19 rat8
         _ = _ := frac_mul (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat21 : (b) = ((b)/(1 : ℂ)) := by
    simp
  have rat22 : (((-((a*c)/(b)))*(-b))*(b)) = ((a*b*c)/(1 : ℂ)) := by
    calc _ = (((a*c)/(1 : ℂ))*((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat20 rat21
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat23 : ((1 : ℂ)-((a*c)/(b))) = ((-a*c + b)/(b)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a*c)/(b))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by ring)
  have rat24 : (a) = ((a)/(1 : ℂ)) := by
    simp
  have rat25 : ((a)-((a*c)/(b))) = ((a*b - a*c)/(b)) := by
    calc _ = (((a)/(1 : ℂ))-((a*c)/(b))) := congrArg₂ (fun a b : ℂ => a-b) rat24 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by ring)
  have rat26 : (((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b)))) = ((-a*c + b)/(a*b - a*c)) := by
    calc _ = (((-a*c + b)/(b))/((a*b - a*c)/(b))) := congrArg₂ (fun a b : ℂ => a/b) rat23 rat25
         _ = _ := frac_div (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5))) (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5))) (by ring)
  have rat27 : ((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))) = ((a*b - b)/(a*b - a*c)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((-a*c + b)/(a*b - a*c))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat26
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5))) (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5))) (by ring)
  have rat28 : (((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))))^2 = ((a^2*b^2 - 2*a*b^2 + b^2)/(a^2*b^2 - 2*a^2*b*c + a^2*c^2)) := by
    calc _ = (((a*b - b)/(a*b - a*c)))^2 := congrArg (fun v : ℂ => v^2) rat27
         _ = _ := frac_sq (by rw [show (a*b - a*c) = (1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor5))) (by rw [show (a^2*b^2 - 2*a^2*b*c + a^2*c^2) = (1:ℂ)*(a)^2*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor5))) (by ring)
  have rat29 : ((((-((a*c)/(b)))*(-b))*(b))*(((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))))^2) = ((a^2*b^3*c - 2*a*b^3*c + b^3*c)/(a*b^2 - 2*a*b*c + a*c^2)) := by
    calc _ = (((a*b*c)/(1 : ℂ))*((a^2*b^2 - 2*a*b^2 + b^2)/(a^2*b^2 - 2*a^2*b*c + a^2*c^2))) := congrArg₂ (fun a b : ℂ => a*b) rat22 rat28
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2*b^2 - 2*a^2*b*c + a^2*c^2) = (1:ℂ)*(a)^2*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor5))) (by rw [show (a*b^2 - 2*a*b*c + a*c^2) = (1:ℂ)*(a)^1*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5))) (by ring)
  have rat30 : ((-b)-(b)) = ((-2*b)/(1 : ℂ)) := by
    calc _ = (((-b)/(1 : ℂ))-((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat8 rat21
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat31 : (((-b)-(b)))^2 = ((4*b^2)/(1 : ℂ)) := by
    calc _ = (((-2*b)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat30
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat32 : (((((-((a*c)/(b)))*(-b))*(b))*(((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))))^2)/(((-b)-(b)))^2) = ((a^2*b*c - 2*a*b*c + b*c)/(4*a*b^2 - 8*a*b*c + 4*a*c^2)) := by
    calc _ = (((a^2*b^3*c - 2*a*b^3*c + b^3*c)/(a*b^2 - 2*a*b*c + a*c^2))/((4*b^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat29 rat31
         _ = _ := frac_div (by rw [show (a*b^2 - 2*a*b*c + a*c^2) = (1:ℂ)*(a)^1*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5))) (by rw [show (4*b^2) = (4:ℂ)*(b)^2 by ring]; exact (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 2 nzb))) (by rw [show (4*a*b^2 - 8*a*b*c + 4*a*c^2) = (4:ℂ)*(a)^1*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5))) (by ring)
  have rat33 : ((((((-(-c))*((-b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))))^2)/((((-b)/(c))-(c)))^2)-(((((-((a*c)/(b)))*(-b))*(b))*(((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))))^2)/(((-b)-(b)))^2)) = ((a*(a*b*(b*(-b*c - 2*c^3) - c^5) + b*(b*(b*c*(2 - 4*c^2) - 4*c^3) + c^3*(2*c^2 - 4))) + b*(b*(-b*c - 2*c^3) - c^5))/(4*a*(b - c)^2*(b + c^2)^2)) := by
    calc _ = (((-b^3*c^3 - 2*b^2*c^3 - b*c^3)/(b^4 + 2*b^3*c^2 - 2*b^3*c + b^2*c^4 - 4*b^2*c^3 + b^2*c^2 - 2*b*c^5 + 2*b*c^4 + c^6))-((a^2*b*c - 2*a*b*c + b*c)/(4*a*b^2 - 8*a*b*c + 4*a*c^2))) := congrArg₂ (fun a b : ℂ => a-b) rat17 rat32
         _ = _ := frac_sub (by rw [show (b^4 + 2*b^3*c^2 - 2*b^3*c + b^2*c^4 - 4*b^2*c^3 + b^2*c^2 - 2*b*c^5 + 2*b*c^4 + c^6) = (1:ℂ)*(b - c)^2*(b + c^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor5)) (pow_ne_zero 2 factor13))) (by rw [show (4*a*b^2 - 8*a*b*c + 4*a*c^2) = (4:ℂ)*(a)^1*(b - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5))) (by rw [show (4*a*(b - c)^2*(b + c^2)^2) = (4:ℂ)*(a)^1*(b - c)^2*(b + c^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5)) (pow_ne_zero 2 factor13))) (by ring)
  have e5raw : (((((-(-c))*((-b)/(c)))*(c))*(((0 : ℂ)-(((1 : ℂ)-(-b))/((-c)-(-b)))))^2)/((((-b)/(c))-(c)))^2) = (((((-((a*c)/(b)))*(-b))*(b))*(((1 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/((a)-((a*c)/(b))))))^2)/(((-b)-(b)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 3) (c := 4) (i := 1) (j := 2) (k := 3) (t := 5) (u := 6) (by decide +kernel))
  have e5 : (a*(a*b*(b*(-b*c - 2*c^3) - c^5) + b*(b*(b*c*(2 - 4*c^2) - 4*c^3) + c^3*(2*c^2 - 4))) + b*(b*(-b*c - 2*c^3) - c^5)) = 0 := by
    rw [e5raw,sub_self] at rat33
    exact (div_eq_zero_iff.mp rat33.symm).resolve_right (by rw [show (4*a*(b - c)^2*(b + c^2)^2) = (4:ℂ)*(a)^1*(b - c)^2*(b + c^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 2 factor5)) (pow_ne_zero 2 factor13)))
  exact LowerFive.reduced_0011122010_1 a b c e0 e1 e2 e3 e4 e5 nza factor20 factor16 factor10 factor3 factor11 factor17 factor9 factor14 factor4 factor15 factor21 nzb factor7 factor8 factor13 factor18 factor5 factor12 nzc factor6 factor19
end Erdos831.Laurent
