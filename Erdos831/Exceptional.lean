module

public import Erdos831.Geometry

@[expose] public section

namespace Erdos831.LowerFive

/-- The real elimination step for word 0011221220, after introducing the three
half-angle cosines. The two hypotheses are the equal-radius equations. -/
theorem exceptional_obstruction (A B C : ℝ) (ha : A^2 < 1) (hb : B^2 < 1) (hab : A ≠ B)
    (e₁ : (1-A*B+C*(B-A))*(1-C^2) = (1-A*B-C*(B-A))*(1-A^2))
    (e₂ : (1-A*B-C*(B-A))*(1-C^2) = (1-A*B+C*(B-A))*(1-B^2)) : False := by
  let H := 1-A*B
  let a := -2*H
  let b := (B-A)*(B^2-A^2)
  let c := H*(A^2+B^2)
  let d : ℝ := -2
  let f := 4-A^2-B^2
  let g := -H*(A+B)
  have hf : a*C^2+b*C+c = 0 := by
    dsimp [a,b,c,H]; linear_combination e₁+e₂
  have hg : d*C^3+f*C+g = 0 := by
    apply mul_left_cancel₀ (a := B-A) (sub_ne_zero.mpr hab.symm)
    dsimp [d,f,g,H]; linear_combination e₁-e₂
  let L := a^2*f-a*d*c+b^2*d
  let M := a^2*g+b*d*c
  have hr : L*C+M = 0 := by
    dsimp [L,M]; linear_combination a^2*hg - (a*d*C-b*d)*hf
  have res : a*M^2-b*M*L+c*L^2 = 0 := by
    linear_combination L^2*hf + (a*(M-L*C)-b*L)*hr
  let p := (A-B)^2
  let q := (A+B)^2
  let u := 4-q
  let W := 64*p+3*q*u^2+4*p^3+11*p^2*q+32*p^2+2*p*q*u
  have ident : 2*(a*M^2-b*M*L+c*L^2) =
      -a^2*(A^2-1)*(B^2-1)*(A*B-1)*W := by
    dsimp [L,M,W,p,q,u,a,b,c,d,f,g,H]; ring
  have hH : 0 < H := by dsimp [H]; nlinarith [sq_nonneg (A-B)]
  have hp : 0 < p := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hq : 0 ≤ q := sq_nonneg _
  have hu : 0 ≤ u := by dsimp [u,q]; nlinarith [sq_nonneg (A-B)]
  have hw : 0 < W := by unfold W; positivity
  have hn : -a^2*(A^2-1)*(B^2-1)*(A*B-1)*W ≠ 0 := by
    have ha' : a ≠ 0 := by dsimp [a]; linarith
    have hab' : A*B-1 ≠ 0 := by dsimp [H] at hH; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha'))
      (sub_ne_zero.mpr ha.ne)) (sub_ne_zero.mpr hb.ne)) hab') hw.ne'
  exact hn (by rw [← ident,res,mul_zero])

#print axioms exceptional_obstruction
end Erdos831.LowerFive
