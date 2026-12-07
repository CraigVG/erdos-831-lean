module

public import Erdos831.BranchGeometry
public import Erdos831.ReducedCases

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem chart_0011021200_1 (L : Labelled [0,0,1,1,0,2,1,2,0,0]) (a b c d : ℂ)
    (nza : a ≠ 0)
    (nzb : b ≠ 0)
    (nzc : c ≠ 0)
    (nzd : d ≠ 0)
    (t01 : normSlope L.p 0 1 = (1 : ℂ))
    (t02 : normSlope L.p 0 2 = ((-a*c)/(b)))
    (t03 : normSlope L.p 0 3 = ((a)/(d)))
    (t04 : normSlope L.p 0 4 = ((-a*c)/(d)))
    (t12 : normSlope L.p 1 2 = ((-a)/(d)))
    (t13 : normSlope L.p 1 3 = ((a*c)/(b)))
    (t14 : normSlope L.p 1 4 = (a))
    (t23 : normSlope L.p 2 3 = (b))
    (t24 : normSlope L.p 2 4 = (c))
    (t34 : normSlope L.p 3 4 = (d)) : False := by
  have t10 : normSlope L.p 1 0 = (1 : ℂ) := (normSlope_comm _ _ _).trans t01
  have t20 : normSlope L.p 2 0 = ((-a*c)/(b)) := (normSlope_comm _ _ _).trans t02
  have t30 : normSlope L.p 3 0 = ((a)/(d)) := (normSlope_comm _ _ _).trans t03
  have t40 : normSlope L.p 4 0 = ((-a*c)/(d)) := (normSlope_comm _ _ _).trans t04
  have t21 : normSlope L.p 2 1 = ((-a)/(d)) := (normSlope_comm _ _ _).trans t12
  have t31 : normSlope L.p 3 1 = ((a*c)/(b)) := (normSlope_comm _ _ _).trans t13
  have t41 : normSlope L.p 4 1 = (a) := (normSlope_comm _ _ _).trans t14
  have t32 : normSlope L.p 3 2 = (b) := (normSlope_comm _ _ _).trans t23
  have t42 : normSlope L.p 4 2 = (c) := (normSlope_comm _ _ _).trans t24
  have t43 : normSlope L.p 4 3 = (d) := (normSlope_comm _ _ _).trans t34
  have nzG0 : ((1 : ℂ)-((-a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor4 : (a*c + b) ≠ 0 := by
    intro he; apply nzG0
    calc _ = (a*c + b)*(1 : ℂ)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG1 : ((1 : ℂ)-((-a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor5 : (a + d) ≠ 0 := by
    intro he; apply nzG1
    calc _ = (a + d)*(1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG2 : (((-a*c)/(b))-((-a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor6 : (b - c*d) ≠ 0 := by
    intro he; apply nzG2
    calc _ = (b - c*d)*(a)/(b*d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG3 : ((1 : ℂ)-((a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor7 : (a - d) ≠ 0 := by
    intro he; apply nzG3
    calc _ = (a - d)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG4 : ((1 : ℂ)-((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor8 : (a*c - b) ≠ 0 := by
    intro he; apply nzG4
    calc _ = (a*c - b)*(-1 : ℂ)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG5 : (((a)/(d))-((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG6 : ((1 : ℂ)-((-a*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor9 : (a*c + d) ≠ 0 := by
    intro he; apply nzG6
    calc _ = (a*c + d)*(1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG7 : ((1 : ℂ)-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor10 : (a - 1) ≠ 0 := by
    intro he; apply nzG7
    calc _ = (a - 1)*(-1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG8 : (((-a*c)/(d))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor11 : (c + d) ≠ 0 := by
    intro he; apply nzG8
    calc _ = (c + d)*(-a)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG9 : (((-a*c)/(b))-((a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor12 : (b + c*d) ≠ 0 := by
    intro he; apply nzG9
    calc _ = (b + c*d)*(-a)/(b*d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG10 : (((-a*c)/(b))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor13 : (a*c + b^2) ≠ 0 := by
    intro he; apply nzG10
    calc _ = (a*c + b^2)*(-1 : ℂ)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG11 : (((a)/(d))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor14 : (a - b*d) ≠ 0 := by
    intro he; apply nzG11
    calc _ = (a - b*d)*(1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG12 : (((-a*c)/(b))-((-a*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor15 : (b - d) ≠ 0 := by
    intro he; apply nzG12
    calc _ = (b - d)*(a*c)/(b*d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG13 : (((-a*c)/(b))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor16 : (a + b) ≠ 0 := by
    intro he; apply nzG13
    calc _ = (a + b)*(-c)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG14 : (((-a*c)/(d))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG15 : (((a)/(d))-((-a*c)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 0) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor17 : (c + 1) ≠ 0 := by
    intro he; apply nzG15
    calc _ = (c + 1)*(a)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG16 : (((a)/(d))-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 0) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor18 : (a - d^2) ≠ 0 := by
    intro he; apply nzG16
    calc _ = (a - d^2)*(1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG17 : (((-a*c)/(d))-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 0) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor19 : (a*c + d^2) ≠ 0 := by
    intro he; apply nzG17
    calc _ = (a*c + d^2)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG18 : (((-a)/(d))-((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG19 : (((-a)/(d))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor20 : (a + b*d) ≠ 0 := by
    intro he; apply nzG19
    calc _ = (a + b*d)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG20 : (((a*c)/(b))-(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor21 : (a*c - b^2) ≠ 0 := by
    intro he; apply nzG20
    calc _ = (a*c - b^2)*(1 : ℂ)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG21 : (((-a)/(d))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor22 : (d + 1) ≠ 0 := by
    intro he; apply nzG21
    calc _ = (d + 1)*(-a)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG22 : (((-a)/(d))-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor23 : (a + c*d) ≠ 0 := by
    intro he; apply nzG22
    calc _ = (a + c*d)*(-1 : ℂ)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG23 : ((a)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor24 : (a - c) ≠ 0 := by
    intro he; apply nzG23
    calc _ = (a - c)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG24 : (((a*c)/(b))-(a)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 1) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor25 : (b - c) ≠ 0 := by
    intro he; apply nzG24
    calc _ = (b - c)*(-a)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG25 : (((a*c)/(b))-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 1) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor26 : (a*c - b*d) ≠ 0 := by
    intro he; apply nzG25
    calc _ = (a*c - b*d)*(1 : ℂ)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG26 : ((a)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 1) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG27 : ((b)-(c)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 2) (j := 3) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG28 : ((b)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 3) (j := 2) (k := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG29 : ((c)-(d)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (direction_distinct L (i := 4) (j := 2) (k := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor27 : (c - d) ≠ 0 := by
    intro he; apply nzG29
    calc _ = (c - d)*(1 : ℂ)/(1 : ℂ) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG30 : (((-a*c)/(b))*((a*c)/(b))-((a)/(d))*((-a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have nzG31 : (((-a*c)/(b))*(a)-((-a*c)/(d))*((-a)/(d))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor28 : (b + d^2) ≠ 0 := by
    intro he; apply nzG31
    calc _ = (b + d^2)*(-a^2*c)/(b*d^2) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG32 : (((a)/(d))*(a)-((-a*c)/(d))*((a*c)/(b))) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor29 : (b + c^2) ≠ 0 := by
    intro he; apply nzG32
    calc _ = (b + c^2)*(a^2)/(b*d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG33 : (((a)/(d))*(c)-((-a*c)/(d))*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor30 : (b + 1) ≠ 0 := by
    intro he; apply nzG33
    calc _ = (b + 1)*(a*c)/(d) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have nzG34 : (((a*c)/(b))*(c)-(a)*(b)) ≠ 0 := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (cross_distinct L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have factor31 : (b + c) ≠ 0 := by
    intro he; apply nzG34
    calc _ = (b + c)*(-a*b + a*c)/(b) := by field_simp [nza,nzb,nzc,nzd] <;> ring
         _ = 0 := by rw [he]; ring
  have den0 : (-a + d) ≠ 0 := (by rw [show (-a + d) = (-1:ℂ)*(a - d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor7)))
  have den1 : (-a - b*d) ≠ 0 := (by rw [show (-a - b*d) = (-1:ℂ)*(a + b*d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor20)))
  have den2 : (-a - c*d) ≠ 0 := (by rw [show (-a - c*d) = (-1:ℂ)*(a + c*d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor23)))
  have den3 : (-a^2*b*c - a^2*c*d^2) ≠ 0 := (by rw [show (-a^2*b*c - a^2*c*d^2) = (-1:ℂ)*(c)^1*(a)^2*(b + d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 2 nza)) (pow_ne_zero 1 factor28)))
  have den4 : (-a*b + a*c) ≠ 0 := (by rw [show (-a*b + a*c) = (-1:ℂ)*(a)^1*(b - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor25)))
  have den5 : (-a*b - a*c*d) ≠ 0 := (by rw [show (-a*b - a*c*d) = (-1:ℂ)*(a)^1*(b + c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor12)))
  have den6 : (-a*b^2 + a*c^2) ≠ 0 := (by rw [show (-a*b^2 + a*c^2) = (-1:ℂ)*(a)^1*(b - c)^1*(b + c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor25)) (pow_ne_zero 1 factor31)))
  have den7 : (-a*c + b) ≠ 0 := (by rw [show (-a*c + b) = (-1:ℂ)*(a*c - b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor8)))
  have den8 : (-a*c - a*d) ≠ 0 := (by rw [show (-a*c - a*d) = (-1:ℂ)*(a)^1*(c + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor11)))
  have den9 : (-a*c - b^2) ≠ 0 := (by rw [show (-a*c - b^2) = (-1:ℂ)*(a*c + b^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor13)))
  have den10 : (-a*c - b*c) ≠ 0 := (by rw [show (-a*c - b*c) = (-1:ℂ)*(c)^1*(a + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor16)))
  have den11 : (-a*c - c*d) ≠ 0 := (by rw [show (-a*c - c*d) = (-1:ℂ)*(c)^1*(a + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor5)))
  have den12 : (-a*c - d^2) ≠ 0 := (by rw [show (-a*c - d^2) = (-1:ℂ)*(a*c + d^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor19)))
  have den13 : (-a*d - a) ≠ 0 := (by rw [show (-a*d - a) = (-1:ℂ)*(a)^1*(d + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor22)))
  have den14 : (1 : ℂ) ≠ 0 := (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))
  have den15 : (1 - a) ≠ 0 := (by rw [show (1 - a) = (-1:ℂ)*(a - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 factor10)))
  have den26 : (a^2*b + a^2*c^2) ≠ 0 := (by rw [show (a^2*b + a^2*c^2) = (1:ℂ)*(a)^2*(b + c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 1 factor29)))
  have den27 : (a^2*b^2 - a^2*c^2*d^2) ≠ 0 := (by rw [show (a^2*b^2 - a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^1*(b + c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 1 factor6)) (pow_ne_zero 1 factor12)))
  have den28 : (a*b - a*c*d) ≠ 0 := (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6)))
  have den29 : (a*b*c + a*c) ≠ 0 := (by rw [show (a*b*c + a*c) = (1:ℂ)*(a)^1*(c)^1*(b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor30)))
  have den30 : (a*b*c - a*c*d) ≠ 0 := (by rw [show (a*b*c - a*c*d) = (1:ℂ)*(a)^1*(c)^1*(b - d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 nzc)) (pow_ne_zero 1 factor15)))
  have den31 : (a*c + a) ≠ 0 := (by rw [show (a*c + a) = (1:ℂ)*(a)^1*(c + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor17)))
  have den48 : (b^2*d^2) ≠ 0 := (by rw [show (b^2*d^2) = (1:ℂ)*(b)^2*(d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzb)) (pow_ne_zero 2 nzd)))
  have den49 : (b*d) ≠ 0 := (by rw [show (b*d) = (1:ℂ)*(b)^1*(d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzd)))
  have den50 : (b*d^2) ≠ 0 := (by rw [show (b*d^2) = (1:ℂ)*(b)^1*(d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 2 nzd)))
  have e0raw : (((-a*c)/(b))-(b))*((1 : ℂ)-((-a)/(d)))*(((a)/(d))-((a*c)/(b))) = (((a)/(d))-(b))*((1 : ℂ)-((a*c)/(b)))*(((-a*c)/(b))-((-a)/(d))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e0 : (-a^2*b^3 - a^2*b^2 + a^2*b*c^2*d^2 + a^2*c^2*d^2) = 0 := by
    calc _ = ((((-a*c)/(b))-(b))*((1 : ℂ)-((-a)/(d)))*(((a)/(d))-((a*c)/(b)))-((((a)/(d))-(b))*((1 : ℂ)-((a*c)/(b)))*(((-a*c)/(b))-((-a)/(d)))))*(b^2*d^2) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor16,factor20,factor23,factor5,factor10,factor14,factor24,factor7,factor18,den26,den27,den28,den29,den30,den31,factor4,factor13,factor9,factor19,factor8,factor21,factor26,nzb,factor30,factor31,factor29,factor12,factor28,factor25,factor6,factor15,den48,den49,den50,nzc,factor17,factor11,factor27,nzd,factor22,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG19,nzG20,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e0raw,sub_self,zero_mul]
  have e1raw : (((-a*c)/(b))-(c))*((1 : ℂ)-((-a)/(d)))*(((-a*c)/(d))-(a)) = (((-a*c)/(d))-(c))*((1 : ℂ)-(a))*(((-a*c)/(b))-((-a)/(d))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 2) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e1 : (-a*c*(a + d)*(a*b - a*c*d - a*c - a*d - b*c - b*d - b + c*d)) = 0 := by
    calc _ = ((((-a*c)/(b))-(c))*((1 : ℂ)-((-a)/(d)))*(((-a*c)/(d))-(a))-((((-a*c)/(d))-(c))*((1 : ℂ)-(a))*(((-a*c)/(b))-((-a)/(d)))))*(b*d^2) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor16,factor20,factor23,factor5,factor10,factor14,factor24,factor7,factor18,den26,den27,den28,den29,den30,den31,factor4,factor13,factor9,factor19,factor8,factor21,factor26,nzb,factor30,factor31,factor29,factor12,factor28,factor25,factor6,factor15,den48,den49,den50,nzc,factor17,factor11,factor27,nzd,factor22,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG19,nzG20,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e1raw,sub_self,zero_mul]
  have e2raw : (((a)/(d))-(d))*((1 : ℂ)-((a*c)/(b)))*(((-a*c)/(d))-(a)) = (((-a*c)/(d))-(d))*((1 : ℂ)-(a))*(((a)/(d))-((a*c)/(b))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 1) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e2 : (-a*(a - d)*(a*b*c - a*c^2*d - a*c^2 - a*c*d + b*c*d + b*d^2 + b*d - c*d^2)) = 0 := by
    calc _ = ((((a)/(d))-(d))*((1 : ℂ)-((a*c)/(b)))*(((-a*c)/(d))-(a))-((((-a*c)/(d))-(d))*((1 : ℂ)-(a))*(((a)/(d))-((a*c)/(b)))))*(b*d^2) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor16,factor20,factor23,factor5,factor10,factor14,factor24,factor7,factor18,den26,den27,den28,den29,den30,den31,factor4,factor13,factor9,factor19,factor8,factor21,factor26,nzb,factor30,factor31,factor29,factor12,factor28,factor25,factor6,factor15,den48,den49,den50,nzc,factor17,factor11,factor27,nzd,factor22,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG19,nzG20,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e2raw,sub_self,zero_mul]
  have e3raw : (((a)/(d))-(d))*(((-a*c)/(b))-(b))*(((-a*c)/(d))-(c)) = (((-a*c)/(d))-(d))*(((-a*c)/(b))-(c))*(((a)/(d))-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 0) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e3 : (a*c*(b - d)*(a*b + a*c*d - a*c + a*d + b*c*d - b*d^2 + b*d + c*d^2)) = 0 := by
    calc _ = ((((a)/(d))-(d))*(((-a*c)/(b))-(b))*(((-a*c)/(d))-(c))-((((-a*c)/(d))-(d))*(((-a*c)/(b))-(c))*(((a)/(d))-(b))))*(b*d^2) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor16,factor20,factor23,factor5,factor10,factor14,factor24,factor7,factor18,den26,den27,den28,den29,den30,den31,factor4,factor13,factor9,factor19,factor8,factor21,factor26,nzb,factor30,factor31,factor29,factor12,factor28,factor25,factor6,factor15,den48,den49,den50,nzc,factor17,factor11,factor27,nzd,factor22,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG19,nzG20,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e3raw,sub_self,zero_mul]
  have e4raw : (((a*c)/(b))-(d))*(((-a)/(d))-(b))*((a)-(c)) = ((a)-(d))*(((-a)/(d))-(c))*(((a*c)/(b))-(b)) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (consistency L (i := 1) (j := 2) (k := 3) (l := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have e4 : (-a*(b - c)*(a*b + a*c*d + a*c - a*d + b*c*d - b*d^2 - b*d - c*d^2)) = 0 := by
    calc _ = ((((a*c)/(b))-(d))*(((-a)/(d))-(b))*((a)-(c))-(((a)-(d))*(((-a)/(d))-(c))*(((a*c)/(b))-(b))))*(b*d) := by field_simp [den0,den1,den2,den3,den4,den5,den6,den7,den8,den9,den10,den11,den12,den13,den14,den15,nza,factor16,factor20,factor23,factor5,factor10,factor14,factor24,factor7,factor18,den26,den27,den28,den29,den30,den31,factor4,factor13,factor9,factor19,factor8,factor21,factor26,nzb,factor30,factor31,factor29,factor12,factor28,factor25,factor6,factor15,den48,den49,den50,nzc,factor17,factor11,factor27,nzd,factor22,nzG0,nzG1,nzG5,nzG3,nzG4,nzG6,nzG7,nzG8,nzG18,nzG10,nzG11,nzG12,nzG13,nzG14,nzG15,nzG16,nzG17,nzG19,nzG20,nzG21,nzG22,nzG23,nzG24,nzG25,nzG26,nzG27,nzG28,nzG29,nzG30,nzG31,nzG32,nzG33,nzG34] <;> ring
         _ = 0 := by rw [e4raw,sub_self,zero_mul]
  have z2 : zx L.p 2 = ((1-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d)))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z3 : zx L.p 3 = ((1-((a*c)/(b)))/(((a)/(d))-((a*c)/(b)))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have z4 : zx L.p 4 = ((1-(a))/(((-a*c)/(d))-(a))) := by simpa only [t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (recover_z L (i := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have rat0 : (1 : ℂ) = ((1 : ℂ)/(1 : ℂ)) := by
    simp
  have rat1 : (-(1 : ℂ)) = ((-1 : ℂ)/(1 : ℂ)) := by
    calc _ = (-((1 : ℂ)/(1 : ℂ))) := congrArg (fun v : ℂ => -v) rat0
         _ = _ := frac_neg (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat2 : ((-a*c)/(d)) = ((-a*c)/(d)) := by
    simp
  have rat3 : ((-(1 : ℂ))*((-a*c)/(d))) = ((a*c)/(d)) := by
    calc _ = (((-1 : ℂ)/(1 : ℂ))*((-a*c)/(d))) := congrArg₂ (fun a b : ℂ => a*b) rat1 rat2
         _ = _ := frac_mul (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat4 : (a) = ((a)/(1 : ℂ)) := by
    simp
  have rat5 : (((-(1 : ℂ))*((-a*c)/(d)))*(a)) = ((a^2*c)/(d)) := by
    calc _ = (((a*c)/(d))*((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat3 rat4
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat6 : (0 : ℂ) = ((0 : ℂ)/(1 : ℂ)) := by
    simp
  have rat7 : ((0 : ℂ)-(1 : ℂ)) = ((-1 : ℂ)/(1 : ℂ)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat0
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat8 : (((0 : ℂ)-(1 : ℂ)))^2 = ((1 : ℂ)/(1 : ℂ)) := by
    calc _ = (((-1 : ℂ)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat7
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat9 : ((((-(1 : ℂ))*((-a*c)/(d)))*(a))*(((0 : ℂ)-(1 : ℂ)))^2) = ((a^2*c)/(d)) := by
    calc _ = (((a^2*c)/(d))*((1 : ℂ)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat5 rat8
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat10 : (((-a*c)/(d))-(a)) = ((-a*c - a*d)/(d)) := by
    calc _ = (((-a*c)/(d))-((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat4
         _ = _ := frac_sub (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat11 : ((((-a*c)/(d))-(a)))^2 = ((a^2*c^2 + 2*a^2*c*d + a^2*d^2)/(d^2)) := by
    calc _ = (((-a*c - a*d)/(d)))^2 := congrArg (fun v : ℂ => v^2) rat10
         _ = _ := frac_sq (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by ring)
  have rat12 : (((((-(1 : ℂ))*((-a*c)/(d)))*(a))*(((0 : ℂ)-(1 : ℂ)))^2)/((((-a*c)/(d))-(a)))^2) = ((c*d)/(c^2 + 2*c*d + d^2)) := by
    calc _ = (((a^2*c)/(d))/((a^2*c^2 + 2*a^2*c*d + a^2*d^2)/(d^2))) := congrArg₂ (fun a b : ℂ => a/b) rat9 rat11
         _ = _ := frac_div (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (a^2*c^2 + 2*a^2*c*d + a^2*d^2) = (1:ℂ)*(a)^2*(c + d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor11))) (by rw [show (c^2 + 2*c*d + d^2) = (1:ℂ)*(c + d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor11))) (by ring)
  have rat13 : ((-a*c)/(b)) = ((-a*c)/(b)) := by
    simp
  have rat14 : (-((-a*c)/(b))) = ((a*c)/(b)) := by
    calc _ = (-((-a*c)/(b))) := congrArg (fun v : ℂ => -v) rat13
         _ = _ := frac_neg (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by ring)
  have rat15 : ((a)/(d)) = ((a)/(d)) := by
    simp
  have rat16 : ((-((-a*c)/(b)))*((a)/(d))) = ((a^2*c)/(b*d)) := by
    calc _ = (((a*c)/(b))*((a)/(d))) := congrArg₂ (fun a b : ℂ => a*b) rat14 rat15
         _ = _ := frac_mul (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (b*d) = (1:ℂ)*(b)^1*(d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzd))) (by ring)
  have rat17 : (b) = ((b)/(1 : ℂ)) := by
    simp
  have rat18 : (((-((-a*c)/(b)))*((a)/(d)))*(b)) = ((a^2*c)/(d)) := by
    calc _ = (((a^2*c)/(b*d))*((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat16 rat17
         _ = _ := frac_mul (by rw [show (b*d) = (1:ℂ)*(b)^1*(d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat19 : ((-a)/(d)) = ((-a)/(d)) := by
    simp
  have rat20 : ((1 : ℂ)-((-a)/(d))) = ((a + d)/(d)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((-a)/(d))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat19
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat21 : (((-a*c)/(b))-((-a)/(d))) = ((a*b - a*c*d)/(b*d)) := by
    calc _ = (((-a*c)/(b))-((-a)/(d))) := congrArg₂ (fun a b : ℂ => a-b) rat13 rat19
         _ = _ := frac_sub (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (b*d) = (1:ℂ)*(b)^1*(d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzd))) (by ring)
  have rat22 : (((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d)))) = ((a*b + b*d)/(a*b - a*c*d)) := by
    calc _ = (((a + d)/(d))/((a*b - a*c*d)/(b*d))) := congrArg₂ (fun a b : ℂ => a/b) rat20 rat21
         _ = _ := frac_div (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by ring)
  have rat23 : ((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))) = ((-a*b - b*d)/(a*b - a*c*d)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((a*b + b*d)/(a*b - a*c*d))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat22
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by ring)
  have rat24 : (((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2 = ((a^2*b^2 + 2*a*b^2*d + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2)) := by
    calc _ = (((-a*b - b*d)/(a*b - a*c*d)))^2 := congrArg (fun v : ℂ => v^2) rat23
         _ = _ := frac_sq (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by ring)
  have rat25 : ((((-((-a*c)/(b)))*((a)/(d)))*(b))*(((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2) = ((a^2*b^2*c + 2*a*b^2*c*d + b^2*c*d^2)/(b^2*d - 2*b*c*d^2 + c^2*d^3)) := by
    calc _ = (((a^2*c)/(d))*((a^2*b^2 + 2*a*b^2*d + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2))) := congrArg₂ (fun a b : ℂ => a*b) rat18 rat24
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by rw [show (b^2*d - 2*b*c*d^2 + c^2*d^3) = (1:ℂ)*(d)^1*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd)) (pow_ne_zero 2 factor6))) (by ring)
  have rat26 : (((a)/(d))-(b)) = ((a - b*d)/(d)) := by
    calc _ = (((a)/(d))-((b)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat15 rat17
         _ = _ := frac_sub (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat27 : ((((a)/(d))-(b)))^2 = ((a^2 - 2*a*b*d + b^2*d^2)/(d^2)) := by
    calc _ = (((a - b*d)/(d)))^2 := congrArg (fun v : ℂ => v^2) rat26
         _ = _ := frac_sq (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by ring)
  have rat28 : (((((-((-a*c)/(b)))*((a)/(d)))*(b))*(((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/((((a)/(d))-(b)))^2) = ((a^2*b^2*c*d + 2*a*b^2*c*d^2 + b^2*c*d^3)/((a - b*d)^2*(b - c*d)^2)) := by
    calc _ = (((a^2*b^2*c + 2*a*b^2*c*d + b^2*c*d^2)/(b^2*d - 2*b*c*d^2 + c^2*d^3))/((a^2 - 2*a*b*d + b^2*d^2)/(d^2))) := congrArg₂ (fun a b : ℂ => a/b) rat25 rat27
         _ = _ := frac_div (by rw [show (b^2*d - 2*b*c*d^2 + c^2*d^3) = (1:ℂ)*(d)^1*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd)) (pow_ne_zero 2 factor6))) (by rw [show (a^2 - 2*a*b*d + b^2*d^2) = (1:ℂ)*(a - b*d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor14))) (by rw [show ((a - b*d)^2*(b - c*d)^2) = (1:ℂ)*(b - c*d)^2*(a - b*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor14))) (by ring)
  have rat29 : ((((((-(1 : ℂ))*((-a*c)/(d)))*(a))*(((0 : ℂ)-(1 : ℂ)))^2)/((((-a*c)/(d))-(a)))^2)-(((((-((-a*c)/(b)))*((a)/(d)))*(b))*(((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/((((a)/(d))-(b)))^2)) = ((-c*d*(a*b*c + a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 + b*c*d + b*d^2)*(a*b*c + a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 + b*c*d + b*d^2))/((a - b*d)^2*(b - c*d)^2*(c + d)^2)) := by
    calc _ = (((c*d)/(c^2 + 2*c*d + d^2))-((a^2*b^2*c*d + 2*a*b^2*c*d^2 + b^2*c*d^3)/((a - b*d)^2*(b - c*d)^2))) := congrArg₂ (fun a b : ℂ => a-b) rat12 rat28
         _ = _ := frac_sub (by rw [show (c^2 + 2*c*d + d^2) = (1:ℂ)*(c + d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor11))) (by rw [show ((a - b*d)^2*(b - c*d)^2) = (1:ℂ)*(b - c*d)^2*(a - b*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor14))) (by rw [show ((a - b*d)^2*(b - c*d)^2*(c + d)^2) = (1:ℂ)*(b - c*d)^2*(c + d)^2*(a - b*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor11)) (pow_ne_zero 2 factor14))) (by ring)
  have e5raw : (((((-(1 : ℂ))*((-a*c)/(d)))*(a))*(((0 : ℂ)-(1 : ℂ)))^2)/((((-a*c)/(d))-(a)))^2) = (((((-((-a*c)/(b)))*((a)/(d)))*(b))*(((0 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/((((a)/(d))-(b)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 1) (c := 4) (i := 0) (j := 2) (k := 3) (t := 2) (u := 3) (by decide +kernel))
  have e5 : (-c*d*(a*b*c + a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 + b*c*d + b*d^2)*(a*b*c + a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 + b*c*d + b*d^2)) = 0 := by
    rw [e5raw,sub_self] at rat29
    exact (div_eq_zero_iff.mp rat29.symm).resolve_right (by rw [show ((a - b*d)^2*(b - c*d)^2*(c + d)^2) = (1:ℂ)*(b - c*d)^2*(c + d)^2*(a - b*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor11)) (pow_ne_zero 2 factor14)))
  have rat30 : (-((a)/(d))) = ((-a)/(d)) := by
    calc _ = (-((a)/(d))) := congrArg (fun v : ℂ => -v) rat15
         _ = _ := frac_neg (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat31 : ((-((a)/(d)))*((-a*c)/(d))) = ((a^2*c)/(d^2)) := by
    calc _ = (((-a)/(d))*((-a*c)/(d))) := congrArg₂ (fun a b : ℂ => a*b) rat30 rat2
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by ring)
  have rat32 : (d) = ((d)/(1 : ℂ)) := by
    simp
  have rat33 : (((-((a)/(d)))*((-a*c)/(d)))*(d)) = ((a^2*c)/(d)) := by
    calc _ = (((a^2*c)/(d^2))*((d)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat31 rat32
         _ = _ := frac_mul (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat34 : ((a*c)/(b)) = ((a*c)/(b)) := by
    simp
  have rat35 : ((1 : ℂ)-((a*c)/(b))) = ((-a*c + b)/(b)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a*c)/(b))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat34
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by ring)
  have rat36 : (((a)/(d))-((a*c)/(b))) = ((a*b - a*c*d)/(b*d)) := by
    calc _ = (((a)/(d))-((a*c)/(b))) := congrArg₂ (fun a b : ℂ => a-b) rat15 rat34
         _ = _ := frac_sub (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (b*d) = (1:ℂ)*(b)^1*(d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb)) (pow_ne_zero 1 nzd))) (by ring)
  have rat37 : (((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b)))) = ((-a*c*d + b*d)/(a*b - a*c*d)) := by
    calc _ = (((-a*c + b)/(b))/((a*b - a*c*d)/(b*d))) := congrArg₂ (fun a b : ℂ => a/b) rat35 rat36
         _ = _ := frac_div (by rw [show (b) = (1:ℂ)*(b)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzb))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by ring)
  have rat38 : ((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))) = ((a*c*d - b*d)/(a*b - a*c*d)) := by
    calc _ = (((0 : ℂ)/(1 : ℂ))-((-a*c*d + b*d)/(a*b - a*c*d))) := congrArg₂ (fun a b : ℂ => a-b) rat6 rat37
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by ring)
  have rat39 : (((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))))^2 = ((a^2*c^2*d^2 - 2*a*b*c*d^2 + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2)) := by
    calc _ = (((a*c*d - b*d)/(a*b - a*c*d)))^2 := congrArg (fun v : ℂ => v^2) rat38
         _ = _ := frac_sq (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by ring)
  have rat40 : ((((-((a)/(d)))*((-a*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))))^2) = ((a^2*c^3*d - 2*a*b*c^2*d + b^2*c*d)/(b^2 - 2*b*c*d + c^2*d^2)) := by
    calc _ = (((a^2*c)/(d))*((a^2*c^2*d^2 - 2*a*b*c*d^2 + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2))) := congrArg₂ (fun a b : ℂ => a*b) rat33 rat39
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by rw [show (b^2 - 2*b*c*d + c^2*d^2) = (1:ℂ)*(b - c*d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat41 : (((-a*c)/(d))-(d)) = ((-a*c - d^2)/(d)) := by
    calc _ = (((-a*c)/(d))-((d)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat2 rat32
         _ = _ := frac_sub (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat42 : ((((-a*c)/(d))-(d)))^2 = ((a^2*c^2 + 2*a*c*d^2 + d^4)/(d^2)) := by
    calc _ = (((-a*c - d^2)/(d)))^2 := congrArg (fun v : ℂ => v^2) rat41
         _ = _ := frac_sq (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d^2) = (1:ℂ)*(d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nzd))) (by ring)
  have rat43 : (((((-((a)/(d)))*((-a*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))))^2)/((((-a*c)/(d))-(d)))^2) = ((a^2*c^3*d^3 - 2*a*b*c^2*d^3 + b^2*c*d^3)/((b - c*d)^2*(a*c + d^2)^2)) := by
    calc _ = (((a^2*c^3*d - 2*a*b*c^2*d + b^2*c*d)/(b^2 - 2*b*c*d + c^2*d^2))/((a^2*c^2 + 2*a*c*d^2 + d^4)/(d^2))) := congrArg₂ (fun a b : ℂ => a/b) rat40 rat42
         _ = _ := frac_div (by rw [show (b^2 - 2*b*c*d + c^2*d^2) = (1:ℂ)*(b - c*d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (a^2*c^2 + 2*a*c*d^2 + d^4) = (1:ℂ)*(a*c + d^2)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor19))) (by rw [show ((b - c*d)^2*(a*c + d^2)^2) = (1:ℂ)*(b - c*d)^2*(a*c + d^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor19))) (by ring)
  have rat44 : (-((-a)/(d))) = ((a)/(d)) := by
    calc _ = (-((-a)/(d))) := congrArg (fun v : ℂ => -v) rat19
         _ = _ := frac_neg (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat45 : ((-((-a)/(d)))*(a)) = ((a^2)/(d)) := by
    calc _ = (((a)/(d))*((a)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat44 rat4
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat46 : (c) = ((c)/(1 : ℂ)) := by
    simp
  have rat47 : (((-((-a)/(d)))*(a))*(c)) = ((a^2*c)/(d)) := by
    calc _ = (((a^2)/(d))*((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a*b) rat45 rat46
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by ring)
  have rat48 : ((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))) = ((-a*c*d - b*d)/(a*b - a*c*d)) := by
    calc _ = (((1 : ℂ)/(1 : ℂ))-((a*b + b*d)/(a*b - a*c*d))) := congrArg₂ (fun a b : ℂ => a-b) rat0 rat22
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by ring)
  have rat49 : (((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2 = ((a^2*c^2*d^2 + 2*a*b*c*d^2 + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2)) := by
    calc _ = (((-a*c*d - b*d)/(a*b - a*c*d)))^2 := congrArg (fun v : ℂ => v^2) rat48
         _ = _ := frac_sq (by rw [show (a*b - a*c*d) = (1:ℂ)*(a)^1*(b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nza)) (pow_ne_zero 1 factor6))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by ring)
  have rat50 : ((((-((-a)/(d)))*(a))*(c))*(((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2) = ((a^2*c^3*d + 2*a*b*c^2*d + b^2*c*d)/(b^2 - 2*b*c*d + c^2*d^2)) := by
    calc _ = (((a^2*c)/(d))*((a^2*c^2*d^2 + 2*a*b*c*d^2 + b^2*d^2)/(a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2))) := congrArg₂ (fun a b : ℂ => a*b) rat47 rat49
         _ = _ := frac_mul (by rw [show (d) = (1:ℂ)*(d)^1 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 nzd))) (by rw [show (a^2*b^2 - 2*a^2*b*c*d + a^2*c^2*d^2) = (1:ℂ)*(a)^2*(b - c*d)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 nza)) (pow_ne_zero 2 factor6))) (by rw [show (b^2 - 2*b*c*d + c^2*d^2) = (1:ℂ)*(b - c*d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by ring)
  have rat51 : ((a)-(c)) = ((a - c)/(1 : ℂ)) := by
    calc _ = (((a)/(1 : ℂ))-((c)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a-b) rat4 rat46
         _ = _ := frac_sub (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat52 : (((a)-(c)))^2 = ((a^2 - 2*a*c + c^2)/(1 : ℂ)) := by
    calc _ = (((a - c)/(1 : ℂ)))^2 := congrArg (fun v : ℂ => v^2) rat51
         _ = _ := frac_sq (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0)) (by ring)
  have rat53 : (((((-((-a)/(d)))*(a))*(c))*(((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/(((a)-(c)))^2) = ((a^2*c^3*d + 2*a*b*c^2*d + b^2*c*d)/((a - c)^2*(b - c*d)^2)) := by
    calc _ = (((a^2*c^3*d + 2*a*b*c^2*d + b^2*c*d)/(b^2 - 2*b*c*d + c^2*d^2))/((a^2 - 2*a*c + c^2)/(1 : ℂ))) := congrArg₂ (fun a b : ℂ => a/b) rat50 rat52
         _ = _ := frac_div (by rw [show (b^2 - 2*b*c*d + c^2*d^2) = (1:ℂ)*(b - c*d)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6))) (by rw [show (a^2 - 2*a*c + c^2) = (1:ℂ)*(a - c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor24))) (by rw [show ((a - c)^2*(b - c*d)^2) = (1:ℂ)*(b - c*d)^2*(a - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor24))) (by ring)
  have rat54 : ((((((-((a)/(d)))*((-a*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))))^2)/((((-a*c)/(d))-(d)))^2)-(((((-((-a)/(d)))*(a))*(c))*(((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/(((a)-(c)))^2)) = ((-c*d*(a^2*c^2 - a^2*c*d + a*b*c + a*b*d + a*c^2*d + a*c*d^2 - b*c*d + b*d^2)*(a^2*c^2 + a^2*c*d + a*b*c - a*b*d - a*c^2*d + a*c*d^2 + b*c*d + b*d^2))/((a - c)^2*(b - c*d)^2*(a*c + d^2)^2)) := by
    calc _ = (((a^2*c^3*d^3 - 2*a*b*c^2*d^3 + b^2*c*d^3)/((b - c*d)^2*(a*c + d^2)^2))-((a^2*c^3*d + 2*a*b*c^2*d + b^2*c*d)/((a - c)^2*(b - c*d)^2))) := congrArg₂ (fun a b : ℂ => a-b) rat43 rat53
         _ = _ := frac_sub (by rw [show ((b - c*d)^2*(a*c + d^2)^2) = (1:ℂ)*(b - c*d)^2*(a*c + d^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor19))) (by rw [show ((a - c)^2*(b - c*d)^2) = (1:ℂ)*(b - c*d)^2*(a - c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor24))) (by rw [show ((a - c)^2*(b - c*d)^2*(a*c + d^2)^2) = (1:ℂ)*(b - c*d)^2*(a - c)^2*(a*c + d^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor24)) (pow_ne_zero 2 factor19))) (by ring)
  have e6raw : (((((-((a)/(d)))*((-a*c)/(d)))*(d))*(((0 : ℂ)-(((1 : ℂ)-((a*c)/(b)))/(((a)/(d))-((a*c)/(b))))))^2)/((((-a*c)/(d))-(d)))^2) = (((((-((-a)/(d)))*(a))*(c))*(((1 : ℂ)-(((1 : ℂ)-((-a)/(d)))/(((-a*c)/(b))-((-a)/(d))))))^2)/(((a)-(c)))^2) := by simpa only [radiusForm,zx_zero,zx_one L,z2,z3,z4,t01,t02,t03,t04,t12,t13,t14,t23,t24,t34,t10,t20,t30,t40,t21,t31,t41,t32,t42,t43] using (radius_join L (a := 0) (b := 3) (c := 4) (i := 1) (j := 2) (k := 4) (t := 5) (u := 7) (by decide +kernel))
  have e6 : (-c*d*(a^2*c^2 - a^2*c*d + a*b*c + a*b*d + a*c^2*d + a*c*d^2 - b*c*d + b*d^2)*(a^2*c^2 + a^2*c*d + a*b*c - a*b*d - a*c^2*d + a*c*d^2 + b*c*d + b*d^2)) = 0 := by
    rw [e6raw,sub_self] at rat54
    exact (div_eq_zero_iff.mp rat54.symm).resolve_right (by rw [show ((a - c)^2*(b - c*d)^2*(a*c + d^2)^2) = (1:ℂ)*(b - c*d)^2*(a - c)^2*(a*c + d^2)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 factor6)) (pow_ne_zero 2 factor24)) (pow_ne_zero 2 factor19)))
  exact LowerFive.reduced_0011021200_1 a b c d e0 e1 e2 e3 e4 e5 e6 nza factor16 factor20 factor23 factor5 factor10 factor14 factor24 factor7 factor18 factor4 factor13 factor9 factor19 factor8 factor21 factor26 nzb factor30 factor31 factor29 factor12 factor28 factor25 factor6 factor15 nzc factor17 factor11 factor27 nzd factor22
end Erdos831.Laurent
