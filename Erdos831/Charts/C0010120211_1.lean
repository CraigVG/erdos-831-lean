module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0010120211_1 (L : Labelled [0,0,1,0,1,2,0,2,1,1]) (a b c d : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (nzc : c ≠ 0)
    (nzd : d ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = (b*c))
    (t03 : normSlope L.p 0 3 = (-a))
    (t04 : normSlope L.p 0 4 = ((-b*c)/(d)))
    (t12 : normSlope L.p 1 2 = (a))
    (t13 : normSlope L.p 1 3 = (-b*c))
    (t14 : normSlope L.p 1 4 = (b))
    (t23 : normSlope L.p 2 3 = (-1 : ℂ))
    (t24 : normSlope L.p 2 4 = (c))
    (t34 : normSlope L.p 3 4 = (d)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = (b*c) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = (-a) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = ((-b*c)/(d)) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = (a) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = (-b*c) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (b) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (-1 : ℂ) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (c) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (d) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-(b*c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (b*c - 1) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (b*c - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (a - 1) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (a - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : ((b*c)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (a - b*c) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (a - b*c)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-(-a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (a + 1) ≠ 0 := by
    intro he; apply nzG3
    calc _ = (a + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG4 : ((1 : ℂ)-(-b*c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (b*c + 1) ≠ 0 := by
    intro he; apply nzG4
    calc _ = (b*c + 1)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG5 : ((-a)-(-b*c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-((-b*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (b*c + d) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (b*c + d)*(1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (b - 1) ≠ 0 := by
    intro he; apply nzG7
    calc _ = (b - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG8 : (((-b*c)/(d))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (c + d) ≠ 0 := by
    intro he; apply nzG8
    calc _ = (c + d)*(-b)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG9 : ((b*c)-(-a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (a + b*c) ≠ 0 := by
    intro he; apply nzG9
    calc _ = (a + b*c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG10 : ((b*c)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG11 : ((-a)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG12 : ((b*c)-((-b*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (d + 1) ≠ 0 := by
    intro he; apply nzG12
    calc _ = (d + 1)*(b*c)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG13 : ((b*c)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG14 : (((-b*c)/(d))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (b + d) ≠ 0 := by
    intro he; apply nzG14
    calc _ = (b + d)*(-c)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG15 : ((-a)-((-b*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (a*d - b*c) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (a*d - b*c)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : ((-a)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (a + d) ≠ 0 := by
    intro he; apply nzG16
    calc _ = (a + d)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG17 : (((-b*c)/(d))-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (b*c + d^2) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (b*c + d^2)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : ((a)-(-b*c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG19 : ((a)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG20 : ((-b*c)-(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG21 : ((a)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor18 : (a - b) ≠ 0 := by
    intro he; apply nzG21
    calc _ = (a - b)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG22 : ((a)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor19 : (a - c) ≠ 0 := by
    intro he; apply nzG22
    calc _ = (a - c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG23 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor20 : (b - c) ≠ 0 := by
    intro he; apply nzG23
    calc _ = (b - c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG24 : ((-b*c)-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor21 : (c + 1) ≠ 0 := by
    intro he; apply nzG24
    calc _ = (c + 1)*(-b)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG25 : ((-b*c)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG26 : ((b)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor22 : (b - d) ≠ 0 := by
    intro he; apply nzG26
    calc _ = (b - d)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG27 : ((-1 : ℂ)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG28 : ((-1 : ℂ)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((c)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor23 : (c - d) ≠ 0 := by
    intro he; apply nzG29
    calc _ = (c - d)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG30 : ((b*c)*(-b*c)-(-a)*(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG31 : ((b*c)*(b)-((-b*c)/(d))*(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor24 : (a + b*d) ≠ 0 := by
    intro he; apply nzG31
    calc _ = (a + b*d)*(b*c)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG32 : ((-a)*(b)-((-b*c)/(d))*(-b*c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor25 : (a*d + b*c^2) ≠ 0 := by
    intro he; apply nzG32
    calc _ = (a*d + b*c^2)*(-b)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG33 : ((-a)*(c)-((-b*c)/(d))*(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor26 : (a*d + b) ≠ 0 := by
    intro he; apply nzG33
    calc _ = (a*d + b)*(-c)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG34 : ((-b*c)*(c)-(b)*(-1 : ℂ)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor27 : (c - 1) ≠ 0 := by
    intro he; apply nzG34
    calc _ = (c - 1)*(-b*c - b)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have den0 : (-a + b*c) ≠ 0 := (by rw [show (-a + b*c) = (-1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor6)))
  have den1 : (-a - d) ≠ 0 := (by rw [show (-a - d) = (-1:ℂ)*(a + d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor16)))
  have den2 : (-a*b*d - b^2*c^2) ≠ 0 := (by rw [show (-a*b*d - b^2*c^2) = (-1:ℂ)*(b)^1*(a*d + b*c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor25)))
  have den3 : (-a*c*d - b*c) ≠ 0 := (by rw [show (-a*c*d - b*c) = (-1:ℂ)*(c)^1*(a*d + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor26)))
  have den4 : (-a*d + b*c) ≠ 0 := (by rw [show (-a*d + b*c) = (-1:ℂ)*(a*d - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor15)))
  have den5 : (-b*c + 1) ≠ 0 := (by rw [show (-b*c + 1) = (-1:ℂ)*(b*c - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor4)))
  have den6 : (-b*c - b) ≠ 0 := (by rw [show (-b*c - b) = (-1:ℂ)*(b)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor21)))
  have den7 : (-b*c - b*d) ≠ 0 := (by rw [show (-b*c - b*d) = (-1:ℂ)*(b)^1*(c + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor11)))
  have den8 : (-b*c - c*d) ≠ 0 := (by rw [show (-b*c - c*d) = (-1:ℂ)*(c)^1*(b + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor14)))
  have den9 : (-b*c - d) ≠ 0 := (by rw [show (-b*c - d) = (-1:ℂ)*(b*c + d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor9)))
  have den10 : (-b*c - d^2) ≠ 0 := (by rw [show (-b*c - d^2) = (-1:ℂ)*(b*c + d^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor17)))
  have den11 : (-b*c^2 + b) ≠ 0 := (by rw [show (-b*c^2 + b) = (-1:ℂ)*(c - 1)^1*(b)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor27)) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 factor21)))
  have den12 : (-c - 1) ≠ 0 := (by rw [show (-c - 1) = (-1:ℂ)*(c + 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor21)))
  have den13 : (-d - 1) ≠ 0 := (by rw [show (-d - 1) = (-1:ℂ)*(d + 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor13)))
  have den14 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den15 : (1 - a) ≠ 0 := (by rw [show (1 - a) = (-1:ℂ)*(a - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor5)))
  have den16 : (1 - b) ≠ 0 := (by rw [show (1 - b) = (-1:ℂ)*(b - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor10)))
  have den26 : (a^2 - b^2*c^2) ≠ 0 := (by rw [show (a^2 - b^2*c^2) = (1:ℂ)*(a - b*c)^1*(a + b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6)) (pow_ne_zero 1 factor12)))
  have den27 : (a*b*c + b^2*c*d) ≠ 0 := (by rw [show (a*b*c + b^2*c*d) = (1:ℂ)*(b)^1*(c)^1*(a + b*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor24)))
  have den40 : (b*c - c) ≠ 0 := (by rw [show (b*c - c) = (1:ℂ)*(b - 1)^1*(c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor10)) (pow_ne_zero 1 nzc)))
  have den41 : (b*c*d + b*c) ≠ 0 := (by rw [show (b*c*d + b*c) = (1:ℂ)*(b)^1*(c)^1*(d + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor13)))
  have e0raw : ((b*c)-(c))*((1 : ℂ)-(a))*(((-b*c)/(d))-(b)) = (((-b*c)/(d))-(c))*((1 : ℂ)-(b))*((b*c)-(a)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (c*(b - 1)*(a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d)) = 0 := by
    calc _ = (((b*c)-(c))*((1 : ℂ)-(a))*(((-b*c)/(d))-(b))-((((-b*c)/(d))-(c))*((1 : ℂ)-(b))*((b*c)-(a))))*(d) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,den16,nza,factor7,factor12,factor24,factor16,factor5,factor18,factor6,factor19,den26,den27,factor26,factor25,factor15,nzb,factor14,factor10,factor20,factor22,factor8,factor9,factor17,factor4,den40,den41,nzc,factor21,factor11,factor27,factor23,nzd,factor13,nzG20,nzG11,nzG5,nzG19,nzG10,nzG6,nzG7,nzG8,nzG18,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : ((-a)-(d))*((1 : ℂ)-(-b*c))*(((-b*c)/(d))-(b)) = (((-b*c)/(d))-(d))*((1 : ℂ)-(b))*((-a)-(-b*c)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : ((b*c + d)*(a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d)) = 0 := by
    calc _ = (((-a)-(d))*((1 : ℂ)-(-b*c))*(((-b*c)/(d))-(b))-((((-b*c)/(d))-(d))*((1 : ℂ)-(b))*((-a)-(-b*c))))*(d) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,den16,nza,factor7,factor12,factor24,factor16,factor5,factor18,factor6,factor19,den26,den27,factor26,factor25,factor15,nzb,factor14,factor10,factor20,factor22,factor8,factor9,factor17,factor4,den40,den41,nzc,factor21,factor11,factor27,factor23,nzd,factor13,nzG20,nzG11,nzG5,nzG19,nzG10,nzG6,nzG7,nzG8,nzG18,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : ((-a)-(d))*((b*c)-(-1 : ℂ))*(((-b*c)/(d))-(c)) = (((-b*c)/(d))-(d))*((b*c)-(c))*((-a)-(-1 : ℂ)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (c*(d + 1)*(a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d)) = 0 := by
    calc _ = (((-a)-(d))*((b*c)-(-1 : ℂ))*(((-b*c)/(d))-(c))-((((-b*c)/(d))-(d))*((b*c)-(c))*((-a)-(-1 : ℂ))))*(d) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,den16,nza,factor7,factor12,factor24,factor16,factor5,factor18,factor6,factor19,den26,den27,factor26,factor25,factor15,nzb,factor14,factor10,factor20,factor22,factor8,factor9,factor17,factor4,den40,den41,nzc,factor21,factor11,factor27,factor23,nzd,factor13,nzG20,nzG11,nzG5,nzG19,nzG10,nzG6,nzG7,nzG8,nzG18,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : ((-b*c)-(d))*((a)-(-1 : ℂ))*((b)-(c)) = ((b)-(d))*((a)-(c))*((-b*c)-(-1 : ℂ)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (a*b*c^2 - a*b*c*d - a*b*d - a*b + a*c*d + a*d - b^2*c^2 - b^2*c + b*c^2*d + b*c^2 + b*c - b*d) = 0 := by
    calc _ = (((-b*c)-(d))*((a)-(-1 : ℂ))*((b)-(c))-(((b)-(d))*((a)-(c))*((-b*c)-(-1 : ℂ))))*(1 : ℂ) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,den16,nza,factor7,factor12,factor24,factor16,factor5,factor18,factor6,factor19,den26,den27,factor26,factor25,factor15,nzb,factor14,factor10,factor20,factor22,factor8,factor9,factor17,factor4,den40,den41,nzc,factor21,factor11,factor27,factor23,nzd,factor13,nzG20,nzG11,nzG5,nzG19,nzG10,nzG6,nzG7,nzG8,nzG18,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have z2 : zx L.p 2 = ((1-(a))/((b*c)-(a))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z3 : zx L.p 3 = ((1-(-b*c))/((-a)-(-b*c))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z4 : zx L.p 4 = ((1-(b))/(((-b*c)/(d))-(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have rat0 : (-a) = ((-a)/(1 : ℂ)) := by
    simp
  have rat1 : (-(-a)) = ((a)/(1 : ℂ)) := by
    calc _ = (-((-a)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat0
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat2 : ((-b*c)/(d)) = ((-b*c)/(d)) := by
    simp
  have rat3 : ((-(-a))*((-b*c)/(d))) = ((-a*b*c)/(d)) := by
    calc _ = (((a)/(1 : ℂ))*((-b*c)/(d))) := congrArg₂ (fun a b : ℂ => a*b) rat1 rat2
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat4 : (d) = ((d)/(1 : ℂ)) := by
    simp
  have rat5 : (((-(-a))*((-b*c)/(d)))*(d)) = ((-a*b*c)/(1 : ℂ)) := by
    calc _ = (((-a*b*c)/(d))*((d)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat3 rat4
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat6 : (0 : ℂ) = ((0 : ℂ)/(1 : ℂ)) := by
    simp
  have rat7 : (1 : ℂ) = ((1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat8 : (-b*c) = ((-b*c)/(1 : ℂ)) := by
    simp
  have rat9 : ((1 : ℂ)-(-b*c)) = ((b*c + 1)/(1 : ℂ)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((-b*c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat10 : ((-a)-(-b*c)) = ((-a + b*c)/(1 : ℂ)) := by
    calc _ = (((-a)/(1 : ℂ))-((-b*c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat8
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat11 : (((1 : ℂ)-(-b*c))/((-a)-(-b*c))) = ((-b*c - 1)/(a - b*c)) := by
    calc _ = (((b*c + 1)/(1 : ℂ))/((-a + b*c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat9 rat10
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (-a + b*c) = (-1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by ring)
  have rat12 : ((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))) = ((b*c + 1)/(a - b*c)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((-b*c - 1)/(a - b*c))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat11
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by ring)
  have rat13 : (((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))))^2 = ((b^2*c^2 + 2*b*c + 1)/(a^2 - 2*a*b*c + b^2*c^2)) := by
    calc _ = (((b*c + 1)/(a - b*c)))^2 := congrArg (fun v : ℂ => v^2) rat12
         _ = _ := frac_sq (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat14 : ((((-(-a))*((-b*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))))^2) = ((-a*b^3*c^3 - 2*a*b^2*c^2 - a*b*c)/(a^2 - 2*a*b*c + b^2*c^2)) := by
    calc _ = (((-a*b*c)/(1 : ℂ))*((b^2*c^2 + 2*b*c + 1)/(a^2 - 2*a*b*c + b^2*c^2))) := congrArg₂ (fun a b : ℂ => a*b) rat5 rat13
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat15 : (((-b*c)/(d))-(d)) = ((-b*c - d^2)/(d)) := by
    calc _ = (((-b*c)/(d))-((d)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat4
         _ = _ := frac_sub (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat16 : ((((-b*c)/(d))-(d)))^2 = ((b^2*c^2 + 2*b*c*d^2 + d^4)/(d^2)) := by
    calc _ = (((-b*c - d^2)/(d)))^2 := congrArg (fun v : ℂ => v^2) rat15
         _ = _ := frac_sq (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by ring)
  have rat17 : (((((-(-a))*((-b*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))))^2)/((((-b*c)/(d))-(d)))^2) = ((-a*b^3*c^3*d^2 - 2*a*b^2*c^2*d^2 - a*b*c*d^2)/((a - b*c)^2*(b*c + d^2)^2)) := by
    calc _ = (((-a*b^3*c^3 - 2*a*b^2*c^2 - a*b*c)/(a^2 - 2*a*b*c + b^2*c^2))/((b^2*c^2 + 2*b*c*d^2 + d^4)/(d^2))) := congrArg₂ (fun a b : ℂ => a/b) rat14 rat16
         _ = _ := frac_div (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (b^2*c^2 + 2*b*c*d^2 + d^4) = (1:ℂ)*(b*c + d^2)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor17))) (by rw [show ((a - b*c)^2*(b*c + d^2)^2) = (1:ℂ)*(b*c + d^2)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor17)) (pow_ne_zero 2 factor6))) (by ring)
  have rat18 : (a) = ((a)/(1 : ℂ)) := by
    simp
  have rat19 : (-(a)) = ((-a)/(1 : ℂ)) := by
    calc _ = (-((a)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat18
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat20 : (b) = ((b)/(1 : ℂ)) := by
    simp
  have rat21 : ((-(a))*(b)) = ((-a*b)/(1 : ℂ)) := by
    calc _ = (((-a)/(1 : ℂ))*((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat19 rat20
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat22 : (c) = ((c)/(1 : ℂ)) := by
    simp
  have rat23 : (((-(a))*(b))*(c)) = ((-a*b*c)/(1 : ℂ)) := by
    calc _ = (((-a*b)/(1 : ℂ))*((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat21 rat22
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat24 : ((1 : ℂ)-(a)) = ((1 - a)/(1 : ℂ)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat25 : (b*c) = ((b*c)/(1 : ℂ)) := by
    simp
  have rat26 : ((b*c)-(a)) = ((-a + b*c)/(1 : ℂ)) := by
    calc _ = (((b*c)/(1 : ℂ))-((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat25 rat18
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat27 : (((1 : ℂ)-(a))/((b*c)-(a))) = ((a - 1)/(a - b*c)) := by
    calc _ = (((1 - a)/(1 : ℂ))/((-a + b*c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat24 rat26
         _ = _ := frac_div (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (-a + b*c) = (-1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by ring)
  have rat28 : ((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))) = ((-b*c + 1)/(a - b*c)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a - 1)/(a - b*c))) := congrArg₂ (fun a b : ℂ => a-b) rat7 rat27
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by ring)
  have rat29 : (((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))))^2 = ((b^2*c^2 - 2*b*c + 1)/(a^2 - 2*a*b*c + b^2*c^2)) := by
    calc _ = (((-b*c + 1)/(a - b*c)))^2 := congrArg (fun v : ℂ => v^2) rat28
         _ = _ := frac_sq (by rw [show (a - b*c) = (1:ℂ)*(a - b*c)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 factor6))) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat30 : ((((-(a))*(b))*(c))*(((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))))^2) = ((-a*b^3*c^3 + 2*a*b^2*c^2 - a*b*c)/(a^2 - 2*a*b*c + b^2*c^2)) := by
    calc _ = (((-a*b*c)/(1 : ℂ))*((b^2*c^2 - 2*b*c + 1)/(a^2 - 2*a*b*c + b^2*c^2))) := congrArg₂ (fun a b : ℂ => a*b) rat23 rat29
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat31 : ((b)-(c)) = ((b - c)/(1 : ℂ)) := by
    calc _ = (((b)/(1 : ℂ))-((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat20 rat22
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat32 : (((b)-(c)))^2 = ((b^2 - 2*b*c + c^2)/(1 : ℂ)) := by
    calc _ = (((b - c)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat31
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat33 : (((((-(a))*(b))*(c))*(((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))))^2)/(((b)-(c)))^2) = ((-a*b^3*c^3 + 2*a*b^2*c^2 - a*b*c)/((a - b*c)^2*(b - c)^2)) := by
    calc _ = (((-a*b^3*c^3 + 2*a*b^2*c^2 - a*b*c)/(a^2 - 2*a*b*c + b^2*c^2))/((b^2 - 2*b*c + c^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat30 rat32
         _ = _ := frac_div (by rw [show (a^2 - 2*a*b*c + b^2*c^2) = (1:ℂ)*(a - b*c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (b^2 - 2*b*c + c^2) = (1:ℂ)*(b - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor20))) (by rw [show ((a - b*c)^2*(b - c)^2) = (1:ℂ)*(b - c)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor20)) (pow_ne_zero 2 factor6))) (by ring)
  have rat34 : ((((((-(-a))*((-b*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))))^2)/((((-b*c)/(d))-(d)))^2)-(((((-(a))*(b))*(c))*(((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))))^2)/(((b)-(c)))^2)) = ((a*b*c*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2))/((a - b*c)^2*(b - c)^2*(b*c + d^2)^2)) := by
    calc _ = (((-a*b^3*c^3*d^2 - 2*a*b^2*c^2*d^2 - a*b*c*d^2)/((a - b*c)^2*(b*c + d^2)^2))-((-a*b^3*c^3 + 2*a*b^2*c^2 - a*b*c)/((a - b*c)^2*(b - c)^2))) := congrArg₂ (fun a b : ℂ => a-b) rat17 rat33
         _ = _ := frac_sub (by rw [show ((a - b*c)^2*(b*c + d^2)^2) = (1:ℂ)*(b*c + d^2)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor17)) (pow_ne_zero 2 factor6))) (by rw [show ((a - b*c)^2*(b - c)^2) = (1:ℂ)*(b - c)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor20)) (pow_ne_zero 2 factor6))) (by rw [show ((a - b*c)^2*(b - c)^2*(b*c + d^2)^2) = (1:ℂ)*(b - c)^2*(b*c + d^2)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor20)) (pow_ne_zero 2 factor17)) (pow_ne_zero 2 factor6))) (by ring)
  have e4raw : (((((-(-a))*((-b*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-(-b*c))/((-a)-(-b*c)))))^2)/((((-b*c)/(d))-(d)))^2) = (((((-(a))*(b))*(c))*(((1 : ℂ)-(((1 : ℂ)-(a))/((b*c)-(a)))))^2)/(((b)-(c)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 3) (c := 4) (i := 1) (j := 2) (k := 4) (t := 5) (u := 7) (by decide +kernel))
  have e4 : (a*b*c*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = 0 := by
    rw [e4raw,sub_self] at rat34
    exact (div_eq_zero_iff.mp rat34.symm).resolve_right (by rw [show ((a - b*c)^2*(b - c)^2*(b*c + d^2)^2) = (1:ℂ)*(b - c)^2*(b*c + d^2)^2*(a - b*c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor20)) (pow_ne_zero 2 factor17)) (pow_ne_zero 2 factor6)))
  exact LowerFive.reduced_0010120211_1 a b c d e0 e1 e2 e3 e4 nza factor7 factor12 factor24 factor16 factor5 factor18 factor6 factor19 factor26 factor25 factor15 nzb factor14 factor10 factor20 factor22 factor8 factor9 factor17 factor4 nzc factor21 factor11 factor27 factor23 nzd factor13
end Erdos831.Laurent
