module

public import Erdos831.RankedPlane
public import Erdos831.CenterGeometry

@[expose] public section

open EuclideanGeometry
namespace Erdos831.EqualRadiusPatterns

theorem distinct {a b c d : ℝ²} {s t : Sphere ℝ²} (hs : ¬ Cospherical {a,b,c,d})
    (a₁ : a ∈ s) (b₁ : b ∈ s) (c₁ : c ∈ s) (d₂ : d ∈ t) : s ≠ t := by
  rintro rfl
  apply hs
  exact ⟨s.center,s.radius,by simp [a₁,b₁,c₁,d₂]⟩

theorem center_sum {p q : ℝ²} {s t : Sphere ℝ²} (pq : p ≠ q)
    (ps : p ∈ s) (pt : p ∈ t) (qs : q ∈ s) (qt : q ∈ t) (st : s ≠ t) (r : s.radius = t.radius) :
    s.center + t.center = p + q := by
  have h := Centers.second_intersection pq ps pt qs qt st r
  have X := congrArg Complex.re h
  have Y := congrArg Complex.im h
  simp only [Direction.z,Complex.add_re,Complex.add_im] at X Y
  ext i
  fin_cases i
  · change s.center 0 + t.center 0 = p 0 + q 0
    linarith
  · change s.center 1 + t.center 1 = p 1 + q 1
    linarith

private theorem reflected_mem {x x' v : ℝ²} {s : Sphere ℝ²} (pair : x+x'=v) (h : x ∈ s) :
    x' ∈ (⟨v-s.center,s.radius⟩ : Sphere ℝ²) := by
  rw [← pair]
  change dist x' (x+x'-s.center) = s.radius
  rw [dist_eq_norm,show x'-(x+x'-s.center) = -(x-s.center) by abel,norm_neg,← dist_eq_norm]
  exact h

/-- Three equal radii on a four-set force the missing radius. -/
theorem fourth {a b c d : ℝ²} {s t u : Sphere ℝ²}
    (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (hs : ¬ Cospherical {a,b,c,d})
    (as_ : a ∈ s) (bs : b ∈ s) (cs : c ∈ s)
    (at_ : a ∈ t) (bt : b ∈ t) (dt : d ∈ t)
    (au : a ∈ u) (cu : c ∈ u) (du : d ∈ u)
    (r : s.radius=t.radius) (r' : s.radius=u.radius) :
    ∃ v : Sphere ℝ², b ∈ v ∧ c ∈ v ∧ d ∈ v ∧ v.radius=s.radius := by
  have st := distinct hs as_ bs cs dt
  have su := distinct hs as_ bs cs du
  have ht : ¬ Cospherical {a,b,d,c} := by simpa only [Set.pair_comm d c] using hs
  have tu := distinct ht at_ bt dt cu
  have K := center_sum ab as_ at_ bs bt st r
  have L := center_sum ac as_ au cs cu su r'
  have M := center_sum ad at_ au dt du tu (r.symm.trans r')
  have coord (i : Fin 2) : (d - (b+c-s.center)) i = (a-s.center) i := by
    have k := congrArg (fun v : ℝ² => v i) K
    have l := congrArg (fun v : ℝ² => v i) L
    have m := congrArg (fun v : ℝ² => v i) M
    change s.center i + t.center i = a i+b i at k
    change s.center i + u.center i = a i+c i at l
    change t.center i + u.center i = a i+d i at m
    change d i-(b i+c i-s.center i)=a i-s.center i
    linarith
  refine ⟨⟨b+c-s.center,s.radius⟩,reflected_mem (add_comm c b) cs,reflected_mem rfl bs,?_,rfl⟩
  change dist d (b+c-s.center) = s.radius
  rw [dist_eq_norm,show d-(b+c-s.center) = a-s.center by ext i; exact coord i,← dist_eq_norm]
  exact as_

/-- Central inversion on a parallelogram sends either half at a diagonal
to the opposite half, preserving its circumradius. -/
theorem parallelogram {a b c d : ℝ²} (eq : a+c=b+d) {s : Sphere ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s) :
    ∃ t : Sphere ℝ², c ∈ t ∧ b ∈ t ∧ d ∈ t ∧ t.radius=s.radius := by
  exact ⟨⟨b+d-s.center,s.radius⟩,reflected_mem eq ha,reflected_mem (add_comm d b) hd,reflected_mem rfl hb,rfl⟩

/-- The shared-chord identities on an odd cycle force each centre to be
the middle vertex of its triple. Positive radius rules this out. -/
theorem pentagon {a b c d e : ℝ²} {s t u v w : Sphere ℝ²}
    (st : s.center+t.center=b+c) (tu : t.center+u.center=c+d)
    (uv : u.center+v.center=d+e) (vw : v.center+w.center=e+a)
    (ws : w.center+s.center=a+b) (hb : b ∈ s) (hr : 0<s.radius) : False := by
  have H : s.center=b := by
    ext i
    have S := congrArg (fun p : ℝ² => p i) st
    have T := congrArg (fun p : ℝ² => p i) tu
    have U := congrArg (fun p : ℝ² => p i) uv
    have V := congrArg (fun p : ℝ² => p i) vw
    have W := congrArg (fun p : ℝ² => p i) ws
    change s.center i+t.center i=b i+c i at S
    change t.center i+u.center i=c i+d i at T
    change u.center i+v.center i=d i+e i at U
    change v.center i+w.center i=e i+a i at V
    change w.center i+s.center i=a i+b i at W
    linarith
  have hz := mem_sphere.mp hb
  rw [H,dist_self] at hz
  linarith

#print axioms fourth
#print axioms pentagon
end Erdos831.EqualRadiusPatterns
