module

public import Erdos831.Coordinates
public import Erdos831.CenterIdentities
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open EuclideanGeometry ComplexConjugate
namespace Erdos831.Centers
open Direction Laurent
noncomputable section

theorem zw_conj (o p : ℝ²) : conj (z o p) = w o p := by
  apply Complex.ext <;> simp [z,w]

theorem center_norm {o : ℝ²} {s : Sphere ℝ²} (h : o ∈ s) :
    z o s.center*w o s.center = (s.radius:ℂ)^2 := by
  rw [zw,edgeSq_eq,dist_comm,mem_sphere.mp h]; push_cast; rfl

/-- The common point other than the origin of two equal-radius circles has
complex coordinate equal to the sum of their centre coordinates. -/
theorem second_intersection {o p : ℝ²} {s t : Sphere ℝ²} (op : o ≠ p)
    (os : o ∈ s) (ot : o ∈ t) (ps : p ∈ s) (pt : p ∈ t) (st : s ≠ t) (rr : s.radius = t.radius) :
    z o p = z o s.center + z o t.center := by
  let Z := z o p
  let W := w o p
  let u := z o s.center
  let v := z o t.center
  have eqn (f : Sphere ℝ²) (ho : o ∈ f) (hp : p ∈ f) :
      Z*W*z o f.center = Z*(f.radius:ℂ)^2 + W*(z o f.center)^2 := by
    have O := center_norm ho
    have P := center_norm hp
    rw [← z_diff o p f.center,← w_diff o p f.center] at P
    dsimp [Z,W]
    linear_combination (z o p - z o f.center)*O + z o f.center*P
  have S := eqn s os ps
  have T := eqn t ot pt
  rw [rr] at S
  have h : (u-v)*W*(Z-u-v)=0 := by dsimp [u,v]; linear_combination S-T
  have distinct : u-v ≠ 0 := by
    change z o s.center-z o t.center ≠ 0
    rw [z_diff]
    exact z_ne ((Sphere.center_ne_iff_ne_of_mem os ot).mpr st).symm
  have q := (mul_eq_zero.mp h).resolve_left (mul_ne_zero distinct (w_ne op))
  change Z = u+v
  linear_combination q

def scaled (o p : ℝ²) (r : ℝ) : ℂ := z o p/(r:ℂ)

theorem square_root_unit {v : ℂ} (h : v*conj v = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ a^2 = v ∧ conj a = a⁻¹ := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 2)
  have hN : Complex.normSq v = 1 := by exact_mod_cast (Complex.mul_conj v).symm.trans h
  have hA : Complex.normSq a = 1 := by
    rw [← ha,map_pow] at hN
    nlinarith [Complex.normSq_nonneg a]
  have hne : a ≠ 0 := by intro e; simp [e] at hA
  refine ⟨a,hne,ha,?_⟩
  apply (mul_left_cancel₀ hne)
  simp [Complex.mul_conj,hA,hne]

theorem scaled_center_unit {o : ℝ²} {s : Sphere ℝ²} {r : ℝ} (ho : o ∈ s) (hr : s.radius = r)
    (nz : r ≠ 0) : scaled o s.center r * conj (scaled o s.center r) = 1 := by
  have h := center_norm ho
  rw [hr] at h
  simp only [scaled,map_div₀,Complex.conj_ofReal,zw_conj,div_mul_div_comm,h,pow_two]
  exact div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr nz) (Complex.ofReal_ne_zero.mpr nz))

theorem real_halfCos {v : ℂ} (hv : conj v = v⁻¹) : ((v.re:ℝ):ℂ) = halfCos v := by
  rw [Complex.re_eq_add_conj,hv,halfCos]

theorem location_edge (o : ℝ²) (p : Fin 5 → ℝ²) (R : ℝ) (i j : Fin 5) :
    edge (fun i => scaled o (p i) R) (fun i => conj (scaled o (p i) R)) i j =
      ((edgeSq (p i) (p j)/R^2:ℝ):ℂ) := by
  simp only [edge,scaled,map_div₀,Complex.conj_ofReal,zw_conj,← sub_div,z_diff,w_diff,
    div_mul_div_comm,zw,Complex.ofReal_div,Complex.ofReal_pow,pow_two,Complex.ofReal_mul]

theorem location_area (o : ℝ²) (p : Fin 5 → ℝ²) (R : ℝ) (i j k : Fin 5) :
    -(delta (fun i => scaled o (p i) R) (fun i => conj (scaled o (p i) R)) i j k)^2 =
      ((4*det (p i) (p j) (p k)^2 / R^4:ℝ):ℂ) := by
  simp only [delta,scaled,map_div₀,Complex.conj_ofReal,zw_conj,← sub_div,z_diff,w_diff,
    div_mul_div_comm,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have H : z (p i) (p j)*w (p i) (p k)-w (p i) (p j)*z (p i) (p k) =
      -2*Complex.I*(det (p i) (p j) (p k):ℂ) := by
    apply Complex.ext <;> simp [z,w,det,Complex.mul_re,Complex.mul_im] <;> ring
  rw [H,div_pow,mul_pow,mul_pow,Complex.I_sq]
  ring
end
end Erdos831.Centers
