module

public import Erdos831.Witness

@[expose] public section

open EuclideanGeometry
namespace Erdos831

theorem det_ne_of_not_collinear {a b c : ℝ²} (nc : ¬ Collinear ℝ {a,b,c}) : det a b c ≠ 0 := by
  intro hd
  apply nc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases h : b = a
  · subst b
    refine ⟨a,c-a,?_⟩
    intro z hz
    rcases (show z = a ∨ z = a ∨ z = c by simpa using hz) with rfl | rfl | rfl
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
  refine ⟨a,b-a,?_⟩
  intro z hz
  rcases (show z = a ∨ z = b ∨ z = c by simpa using hz) with e | e | e
  · subst z; exact ⟨0,by simp⟩
  · subst z; exact ⟨1,by simp⟩
  subst z
  unfold det at hd
  by_cases hx : b 0-a 0 = 0
  · have hy : b 1-a 1 ≠ 0 := by
      intro e
      apply h
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp e
    have hc : c 0-a 0 = 0 := by
      rw [hx,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hd
      exact hd.resolve_left hy
    use (c 1-a 1)/(b 1-a 1)
    ext i
    change c i = _ * (b i-a i)+a i
    fin_cases i
    · simpa only [Fin.zero_eta,Fin.isValue,hx,mul_zero,zero_add] using sub_eq_zero.mp hc
    · change c 1 = _ * (b 1-a 1)+a 1
      field_simp; ring
  · use (c 0-a 0)/(b 0-a 0)
    ext i
    change c i = _ * (b i-a i)+a i
    fin_cases i
    · change c 0 = _ * (b 0-a 0)+a 0
      field_simp; ring
    · change c 1 = _ * (b 1-a 1)+a 1
      field_simp
      linear_combination hd

def incircle (a b c d : ℝ²) :=
  edgeSq a b * det a c d - edgeSq a c * det a b d + edgeSq a d * det a b c

theorem incircle_ne {a b c d : ℝ²} (nc : ¬ Collinear ℝ {a,b,c}) (hs : ¬ Cospherical {a,b,c,d}) :
    incircle a b c d ≠ 0 := by
  intro hz
  let T : Affine.Triangle ℝ ℝ² := ⟨![a,b,c],affineIndependent_iff_not_collinear_set.mpr nc⟩
  let o := T.circumsphere.center
  let r := T.circumsphere.radius
  have ha : dist a o = r := T.mem_circumsphere 0
  have hb : dist b o = r := T.mem_circumsphere 1
  have hc : dist c o = r := T.mem_circumsphere 2
  have E (p : ℝ²) (hp : dist p o = r) : edgeSq o p = r^2 := by rw [edgeSq_eq,hp]
  have A := E _ ha
  have B := E _ hb
  have C := E _ hc
  have HD := det_ne_of_not_collinear nc
  have id : det a b c * (edgeSq o d-r^2) = 0 := by
    unfold incircle at hz
    unfold edgeSq det at *
    linear_combination hz + ((c 0-a 0)*(d 1-a 1)-(c 1-a 1)*(d 0-a 0)) * (A-B) +
      ((b 0-a 0)*(d 1-a 1)-(b 1-a 1)*(d 0-a 0)) * (C-A) +
      ((b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)) * A
  have e := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left HD)
  rw [edgeSq_eq] at e
  have he : dist d o = r := by
    rw [← ha] at e ⊢
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e
  apply hs
  exact ⟨o,r,by simp [ha,hb,hc,he]⟩

end Erdos831
