module

public import Erdos831.Determinants

@[expose] public section

open EuclideanGeometry
namespace Erdos831.Direction
noncomputable section

def z (a b : ℝ²) : ℂ := ⟨b 0-a 0,b 1-a 1⟩
def w (a b : ℝ²) : ℂ := ⟨b 0-a 0,-(b 1-a 1)⟩
def slope (a b : ℝ²) := w a b / z a b

theorem z_ne {a b : ℝ²} (h : a ≠ b) : z a b ≠ 0 := by
  intro e
  have x := congrArg Complex.re e
  have y := congrArg Complex.im e
  apply h.symm
  ext i
  fin_cases i
  · exact sub_eq_zero.mp x
  · exact sub_eq_zero.mp y

theorem w_ne {a b : ℝ²} (h : a ≠ b) : w a b ≠ 0 := by
  intro e
  have x := congrArg Complex.re e
  have y := congrArg Complex.im e
  apply h.symm
  ext i
  fin_cases i
  · exact sub_eq_zero.mp x
  · exact sub_eq_zero.mp (neg_eq_zero.mp y)

theorem slope_ne {a b : ℝ²} (h : a ≠ b) : slope a b ≠ 0 := div_ne_zero (w_ne h) (z_ne h)

theorem slope_comm (a b : ℝ²) : slope a b = slope b a := by
  have hz : z a b = -z b a := by apply Complex.ext <;> simp [z]
  have hw : w a b = -w b a := by apply Complex.ext <;> simp [w]
  unfold slope; rw [hz,hw,neg_div_neg_eq]

theorem zw (a b : ℝ²) : z a b * w a b = (edgeSq a b : ℂ) := by
  apply Complex.ext <;> simp [z,w,Complex.mul_re,Complex.mul_im]
  all_goals try simp only [edgeSq]
  all_goals ring

theorem diff_num (a b c : ℝ²) :
    w a c*z b c-w b c*z a c = 2*Complex.I*(det a b c : ℂ) := by
  apply Complex.ext <;> simp [z,w,det,Complex.mul_re,Complex.mul_im] <;> ring

theorem diff {a b c : ℝ²} (ac : a ≠ c) (bc : b ≠ c) :
    slope a c - slope b c = 2*Complex.I*(det a b c : ℂ)/(z a c*z b c) := by
  rw [← diff_num]
  unfold slope
  field_simp [z_ne ac,z_ne bc]

theorem slope_guard {a b c : ℝ²} (ab : a ≠ b) (ac : a ≠ c)
    (hd : det a b c ≠ 0) : slope a b ≠ slope a c := by
  have e := diff (a:=b) (b:=c) (c:=a) ab.symm ac.symm
  rw [slope_comm b a,slope_comm c a] at e
  have hd' : det b c a = det a b c := by unfold det; ring
  intro h
  rw [h,sub_self,hd'] at e
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hd)) (mul_ne_zero (z_ne ab.symm) (z_ne ac.symm))) e.symm

theorem circle_num (a b c d : ℝ²) :
    w a c*w b d*z a d*z b c-w a d*w b c*z a c*z b d = 2*Complex.I*(incircle a b c d : ℂ) := by
  apply Complex.ext <;> simp [z,w,Complex.mul_re,Complex.mul_im]
  all_goals try simp only [incircle,det,edgeSq]
  all_goals ring

theorem circle_guard {a b c d : ℝ²} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hn : incircle a b c d ≠ 0) : slope a c*slope b d ≠ slope a d*slope b c := by
  intro h
  unfold slope at h
  have e : w a c*w b d*z a d*z b c-w a d*w b c*z a c*z b d = 0 := by
    field_simp [z_ne ac,z_ne ad,z_ne bc,z_ne bd] at h
    linear_combination h
  rw [circle_num] at e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hn)) e

theorem slope_radius {a b c : ℝ²} {s : Sphere ℝ²}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    (s.radius:ℂ)^2 * (slope a c-slope b c)^2 =
      -slope a b*slope a c*slope b c*(z a b)^2 := by
  have H : 4*(det a b c : ℂ)^2*(s.radius : ℂ)^2 =
      (edgeSq a b : ℂ)*(edgeSq a c : ℂ)*(edgeSq b c : ℂ) := by
    exact_mod_cast radius_identity (mem_sphere.mp ha) (mem_sphere.mp hb) (mem_sphere.mp hc)
  rw [diff ac bc,div_pow]
  calc
    _ = -(4*(det a b c : ℂ)^2*(s.radius : ℂ)^2)/(z a c*z b c)^2 := by
      rw [mul_pow,mul_pow,Complex.I_sq]; ring
    _ = _ := by
      rw [H,← zw,← zw,← zw]
      unfold slope
      field_simp [z_ne ab,z_ne ac,z_ne bc]

/-- Equal radii on a common chord force the reflected-angle relation when
the four points are nonconcyclic. -/
theorem reflection {a b c d : ℝ²} {s t : Sphere ℝ²} (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ha' : a ∈ t) (hb' : b ∈ t) (hd : d ∈ t)
    (hr : s.radius = t.radius) (hn : incircle a b c d ≠ 0) :
    slope a c*slope a d = slope b c*slope b d := by
  have H := slope_radius ab ac bc ha hb hc
  have G := slope_radius ab ad bd ha' hb' hd
  rw [hr] at H
  have F : (slope a b * (z a b)^2) *
      ((slope a c*slope b d-slope a d*slope b c) *
      (slope a c*slope a d-slope b c*slope b d)) = 0 := by
    linear_combination (slope a c-slope b c)^2*G - (slope a d-slope b d)^2*H
  have z₁ := (mul_eq_zero.mp F).resolve_left (mul_ne_zero (slope_ne ab) (pow_ne_zero _ (z_ne ab)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp z₁).resolve_left (sub_ne_zero.mpr (circle_guard ac ad bc bd hn)))

end
end Erdos831.Direction
