module

public import Erdos831.Charts.C0010120211_0
public import Erdos831.Charts.C0010120211_1

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem geometric_0010120211 (L : Labelled [0,0,1,0,1,2,0,2,1,1]) : False := by
  let x := baseSlopes L.p
  have nz : ∀ i, x i ≠ 0 := base_ne L
  let rs := wordRows [0,0,1,0,1,2,0,2,1,1]
  have valid : ∀ r ∈ rs, Holds (mon x) r := relations_valid L
  rcases split_square (mon_evaluation x nz) ![0,0,0,0,0,0,-1,0,0] (derives_sound (mon_evaluation x nz) (rs := rs) (cs := [0,1,0,0,1,0,0,0,0,0]) (r := ((2:ℤ) • ![0,0,0,0,0,0,-1,0,0],false)) (by decide +kernel) valid) with split0 | split0
  ·
    let rs0 : List Rel := (![0,0,0,0,0,0,-1,0,0],false)::rs
    have valid0 : ∀ r ∈ rs0, Holds (mon x) r := by
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact split0
      · exact valid _ hr
    apply chart_0010120211_0 L (x 3) (x 5) (x 7) (x 8) (nz 3) (nz 5) (nz 7) (nz 8)
    · rw [← mon_edge L (by decide : 0<5) (by decide : 1<5) (by decide : 0≠1)]
      have h := chart_entry nz valid0 (a := edge 0 1) (v := ![0,0,0,0,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 2<5) (by decide : 0≠2)]
      have h := chart_entry nz valid0 (a := edge 0 2) (v := ![0,0,0,0,0,1,0,1,0]) (b := false) [0,0,0,0,0,0,1,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 3<5) (by decide : 0≠3)]
      have h := chart_entry nz valid0 (a := edge 0 3) (v := ![0,0,0,1,0,0,0,0,0]) (b := false) [-1,0,1,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (1 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 4<5) (by decide : 0≠4)]
      have h := chart_entry nz valid0 (a := edge 0 4) (v := ![0,0,0,0,0,1,0,1,-1]) (b := false) [-1,-1,1,0,0,0,1,-1,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (-1 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 2<5) (by decide : 1≠2)]
      have h := chart_entry nz valid0 (a := edge 1 2) (v := ![0,0,0,1,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (1 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 3<5) (by decide : 1≠3)]
      have h := chart_entry nz valid0 (a := edge 1 3) (v := ![0,0,0,0,0,1,0,1,0]) (b := false) [-1,-1,1,0,0,0,1,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 4<5) (by decide : 1≠4)]
      have h := chart_entry nz valid0 (a := edge 1 4) (v := ![0,0,0,0,0,1,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 2<5) (by decide : 3<5) (by decide : 2≠3)]
      have h := chart_entry nz valid0 (a := edge 2 3) (v := ![0,0,0,0,0,0,0,0,0]) (b := false) [-1,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 2<5) (by decide : 4<5) (by decide : 2≠4)]
      have h := chart_entry nz valid0 (a := edge 2 4) (v := ![0,0,0,0,0,0,0,1,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 3<5) (by decide : 4<5) (by decide : 3≠4)]
      have h := chart_entry nz valid0 (a := edge 3 4) (v := ![0,0,0,0,0,0,0,0,1]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
  ·
    let rs0 : List Rel := (![0,0,0,0,0,0,-1,0,0],true)::rs
    have valid0 : ∀ r ∈ rs0, Holds (mon x) r := by
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact split0
      · exact valid _ hr
    apply chart_0010120211_1 L (x 3) (x 5) (x 7) (x 8) (nz 3) (nz 5) (nz 7) (nz 8)
    · rw [← mon_edge L (by decide : 0<5) (by decide : 1<5) (by decide : 0≠1)]
      have h := chart_entry nz valid0 (a := edge 0 1) (v := ![0,0,0,0,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 2<5) (by decide : 0≠2)]
      have h := chart_entry nz valid0 (a := edge 0 2) (v := ![0,0,0,0,0,1,0,1,0]) (b := false) [0,0,0,0,0,0,1,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 3<5) (by decide : 0≠3)]
      have h := chart_entry nz valid0 (a := edge 0 3) (v := ![0,0,0,1,0,0,0,0,0]) (b := true) [1,0,0,0,0,-1,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (1 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 0<5) (by decide : 4<5) (by decide : 0≠4)]
      have h := chart_entry nz valid0 (a := edge 0 4) (v := ![0,0,0,0,0,1,0,1,-1]) (b := true) [1,-1,0,0,0,-1,1,-1,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (-1 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 2<5) (by decide : 1≠2)]
      have h := chart_entry nz valid0 (a := edge 1 2) (v := ![0,0,0,1,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (1 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 3<5) (by decide : 1≠3)]
      have h := chart_entry nz valid0 (a := edge 1 3) (v := ![0,0,0,0,0,1,0,1,0]) (b := true) [1,-1,0,0,0,-1,1,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 1<5) (by decide : 4<5) (by decide : 1≠4)]
      have h := chart_entry nz valid0 (a := edge 1 4) (v := ![0,0,0,0,0,1,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (1 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 2<5) (by decide : 3<5) (by decide : 2≠3)]
      have h := chart_entry nz valid0 (a := edge 2 3) (v := ![0,0,0,0,0,0,0,0,0]) (b := true) [1,0,-1,0,0,-1,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 2<5) (by decide : 4<5) (by decide : 2≠4)]
      have h := chart_entry nz valid0 (a := edge 2 4) (v := ![0,0,0,0,0,0,0,1,0]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
    · rw [← mon_edge L (by decide : 3<5) (by decide : 4<5) (by decide : 3≠4)]
      have h := chart_entry nz valid0 (a := edge 3 4) (v := ![0,0,0,0,0,0,0,0,1]) (b := false) [0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)
      change mon x _ = _
      rw [h,mon_nine]
      change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
      norm_num
      all_goals try field_simp [nz]
      all_goals ring
#print axioms geometric_0010120211
end Erdos831.Laurent
