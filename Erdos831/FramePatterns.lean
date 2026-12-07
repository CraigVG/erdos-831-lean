module

public import Erdos831.EqualRadiusPatterns

@[expose] public section
open EuclideanGeometry
namespace Erdos831.RankedPlane.Frame
open EqualRadiusPatterns

theorem rank_unique (F : Frame) {a b c : Fin 5} {x y : Fin 4} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (X : F.Hits a b c x) (Y : F.Hits a b c y) : x=y := by
  obtain ⟨s,A,B,C,S⟩ := X
  obtain ⟨t,A',B',C',T⟩ := Y
  have E : s=t := by
    by_contra ne
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp : Module.finrank ℝ ℝ²=2)
      ne (F.p.injective.ne ab) A B C A' B' C' with H|H
    · exact F.p.injective.ne ac.symm H
    · exact F.p.injective.ne bc.symm H
  exact F.R.injective (S.symm.trans ((congrArg Sphere.radius E).trans T))

/-- Every colour labelling below describes a numbered configuration of five
distinct vertices. Permuting the numbering preserves its radius names. -/
def reindex (F : Frame) (v : Equiv.Perm (Fin 5)) : Frame where
  p := v.toEmbedding.trans F.p
  R := F.R
  pos := F.pos
  general := by
    change InGeneralPosition (Set.range (F.p ∘ v))
    rw [EquivLike.range_comp]; exact F.general
  radius_mem := by
    change circleRadii (Set.range (F.p ∘ v)) ⊆ Set.range F.R
    rw [EquivLike.range_comp]; exact F.radius_mem

theorem chord_forbidden (F : Frame) {x : Fin 4}
    (X : F.Hits 0 1 2 x) (Y : F.Hits 0 1 3 x) (Z : F.Hits 0 1 4 x) : False := by
  obtain ⟨s,A,B,C,S⟩ := X
  obtain ⟨t,D,E,G,T⟩ := Y
  obtain ⟨u,H,I,J,U⟩ := Z
  have st := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) A B C G
  have su := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) A B C J
  have tu := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) D E G J
  exact LowerFive.chord_rule (F.p.injective.ne (by decide)) A B D E H I st su tu (S.trans T.symm) (S.trans U.symm)

theorem quad_forbidden (F : Frame) {x y : Fin 4} (xy : x≠y)
    (X : F.Hits 0 1 2 x) (Y : F.Hits 0 1 3 x) (Z : F.Hits 0 2 3 x)
    (W : F.Hits 1 2 3 y) : False := by
  obtain ⟨s,A,B,C,S⟩ := X
  obtain ⟨t,D,E,G,T⟩ := Y
  obtain ⟨u,H,I,J,U⟩ := Z
  obtain ⟨q,qb,qc,qd,qr⟩ := fourth (F.p.injective.ne (by decide)) (F.p.injective.ne (by decide))
    (F.p.injective.ne (by decide))
    (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    A B C D E G H I J (S.trans T.symm) (S.trans U.symm)
  apply xy
  exact F.rank_unique (by decide) (by decide) (by decide) ⟨q,qb,qc,qd,qr.trans S⟩ W

theorem cycle_forbidden (F : Frame) {x y z : Fin 4} (yz : y≠z)
    (X : F.Hits 4 0 1 x) (Y : F.Hits 4 1 2 x) (Z : F.Hits 4 2 3 x) (W : F.Hits 4 3 0 x)
    (L : F.Hits 0 1 3 y) (M : F.Hits 2 1 3 z) : False := by
  obtain ⟨s,A,B,C,S⟩ := X
  obtain ⟨t,D,E,G,T⟩ := Y
  obtain ⟨u,H,I,J,U⟩ := Z
  obtain ⟨v,K,N,O,V⟩ := W
  have st := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) A B C G
  have tu := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) D E G J
  have uv := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) H I J O
  have vs := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) K N O C
  have l₁ := center_sum (F.p.injective.ne (by decide)) A D C E st (S.trans T.symm)
  have l₂ := center_sum (F.p.injective.ne (by decide)) D H G I tu (T.trans U.symm)
  have l₃ := center_sum (F.p.injective.ne (by decide)) H K J N uv (U.trans V.symm)
  have l₄ := center_sum (F.p.injective.ne (by decide)) K A O B vs (V.trans S.symm)
  have eq : F.p 0+F.p 2=F.p 1+F.p 3 := by
    ext i
    have a := congrArg (fun p : ℝ² => p i) l₁
    have b := congrArg (fun p : ℝ² => p i) l₂
    have c := congrArg (fun p : ℝ² => p i) l₃
    have d := congrArg (fun p : ℝ² => p i) l₄
    change s.center i+t.center i=F.p 4 i+F.p 1 i at a
    change t.center i+u.center i=F.p 4 i+F.p 2 i at b
    change u.center i+v.center i=F.p 4 i+F.p 3 i at c
    change v.center i+s.center i=F.p 4 i+F.p 0 i at d
    change F.p 0 i+F.p 2 i=F.p 1 i+F.p 3 i
    linarith
  obtain ⟨s',ha,hb,hd,hr⟩ := L
  obtain ⟨q,qc,qb,qd,qr⟩ := parallelogram eq ha hb hd
  exact yz (F.rank_unique (by decide) (by decide) (by decide) ⟨q,qc,qb,qd,qr.trans hr⟩ M)

theorem pentagon_forbidden (F : Frame) {x : Fin 4}
    (X : F.Hits 0 1 2 x) (Y : F.Hits 1 2 3 x) (Z : F.Hits 2 3 4 x) (W : F.Hits 3 4 0 x)
    (P : F.Hits 4 0 1 x) : False := by
  obtain ⟨s,A,B,C,S⟩ := X
  obtain ⟨t,D,E,G,T⟩ := Y
  obtain ⟨u,H,I,J,U⟩ := Z
  obtain ⟨v,K,N,O,V⟩ := W
  obtain ⟨w,L,M,Q,R⟩ := P
  have st := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) A B C G
  have tu := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) D E G J
  have uv := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) H I J O
  have vw := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) K N O Q
  have ws := distinct (F.noncyc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) L M Q C
  exact pentagon
    (center_sum (F.p.injective.ne (by decide)) B D C E st (S.trans T.symm))
    (center_sum (F.p.injective.ne (by decide)) E H G I tu (T.trans U.symm))
    (center_sum (F.p.injective.ne (by decide)) I K J N uv (U.trans V.symm))
    (center_sum (F.p.injective.ne (by decide)) N L O M vw (V.trans R.symm))
    (center_sum (F.p.injective.ne (by decide)) M A Q B ws (R.trans S.symm))
    B (S ▸ F.pos x)

#print axioms cycle_forbidden
#print axioms pentagon_forbidden
end Erdos831.RankedPlane.Frame
