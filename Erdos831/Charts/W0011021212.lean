module

public import Erdos831.Charts.C0011021212_1
public import Erdos831.Charts.C0011021212_3

@[expose] public section
namespace Erdos831.Laurent
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem geometric_0011021212 (L : Labelled [0,0,1,1,0,2,1,2,1,2]) : False := by
  let x := baseSlopes L.p
  have nz : ∀ i, x i ≠ 0 := base_ne L
  let rs := wordRows [0,0,1,1,0,2,1,2,1,2]
  have valid : ∀ r ∈ rs, Holds (mon x) r := relations_valid L
  rcases split_square (mon_evaluation x nz) ![0,0,0,0,0,0,1,-2,0] (derives_sound (mon_evaluation x nz) (rs := rs) (cs := [-1,2,0,1,2,0,0]) (r := ((2:ℤ) • ![0,0,0,0,0,0,1,-2,0],false)) (by decide +kernel) valid) with split0 | split0
  ·
    let rs0 : List Rel := (![0,0,0,0,0,0,1,-2,0],false)::rs
    have valid0 : ∀ r ∈ rs0, Holds (mon x) r := by
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact split0
      · exact valid _ hr
    rcases split_square (mon_evaluation x nz) ![0,0,0,0,0,-1,0,2,0] (derives_sound (mon_evaluation x nz) (rs := rs0) (cs := [-2,0,0,0,0,0,-1,1]) (r := ((2:ℤ) • ![0,0,0,0,0,-1,0,2,0],false)) (by decide +kernel) valid0) with split1 | split1
    ·
      let rs1 : List Rel := (![0,0,0,0,0,-1,0,2,0],false)::rs0
      have valid1 : ∀ r ∈ rs1, Holds (mon x) r := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | hr
        · exact split1
        · exact valid0 _ hr
      exact check_sound (mon_evaluation x nz) guardRows (fun _ => guard_valid L) rs1 (.guard 16 [1,0,0,1,0,0,1,1,0]) (by decide +kernel) valid1
    ·
      let rs1 : List Rel := (![0,0,0,0,0,-1,0,2,0],true)::rs0
      have valid1 : ∀ r ∈ rs1, Holds (mon x) r := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | hr
        · exact split1
        · exact valid0 _ hr
      apply chart_0011021212_1 L (x 7) (x 8) (nz 7) (nz 8)
      · rw [← mon_edge L (by decide : 0<5) (by decide : 1<5) (by decide : 0≠1)]
        have h := chart_entry nz valid1 (a := edge 0 1) (v := ![0,0,0,0,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 2<5) (by decide : 0≠2)]
        have h := chart_entry nz valid1 (a := edge 0 2) (v := ![0,0,0,0,0,0,0,1,2]) (b := true) [1,2,1,0,1,0,-1,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (2 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 3<5) (by decide : 0≠3)]
        have h := chart_entry nz valid1 (a := edge 0 3) (v := ![0,0,0,0,0,0,0,0,1]) (b := true) [1,0,0,1,0,0,1,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 4<5) (by decide : 0≠4)]
        have h := chart_entry nz valid1 (a := edge 0 4) (v := ![0,0,0,0,0,0,0,1,1]) (b := true) [1,1,0,1,0,0,0,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 2<5) (by decide : 1≠2)]
        have h := chart_entry nz valid1 (a := edge 1 2) (v := ![0,0,0,0,0,0,0,0,1]) (b := true) [1,1,0,0,0,0,0,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 3<5) (by decide : 1≠3)]
        have h := chart_entry nz valid1 (a := edge 1 3) (v := ![0,0,0,0,0,0,0,1,2]) (b := true) [1,1,0,1,1,0,0,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (2 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 4<5) (by decide : 1≠4)]
        have h := chart_entry nz valid1 (a := edge 1 4) (v := ![0,0,0,0,0,0,0,2,0]) (b := true) [1,2,0,0,0,0,0,1,-1] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (2 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 2<5) (by decide : 3<5) (by decide : 2≠3)]
        have h := chart_entry nz valid1 (a := edge 2 3) (v := ![0,0,0,0,0,0,0,2,0]) (b := false) [0,1,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (2 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 2<5) (by decide : 4<5) (by decide : 2≠4)]
        have h := chart_entry nz valid1 (a := edge 2 4) (v := ![0,0,0,0,0,0,0,1,0]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 3<5) (by decide : 4<5) (by decide : 3≠4)]
        have h := chart_entry nz valid1 (a := edge 3 4) (v := ![0,0,0,0,0,0,0,0,1]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
  ·
    let rs0 : List Rel := (![0,0,0,0,0,0,1,-2,0],true)::rs
    have valid0 : ∀ r ∈ rs0, Holds (mon x) r := by
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact split0
      · exact valid _ hr
    rcases split_square (mon_evaluation x nz) ![0,0,0,0,0,-1,0,2,0] (derives_sound (mon_evaluation x nz) (rs := rs0) (cs := [0,1,-2,0,-1,-2,-1,1]) (r := ((2:ℤ) • ![0,0,0,0,0,-1,0,2,0],false)) (by decide +kernel) valid0) with split1 | split1
    ·
      let rs1 : List Rel := (![0,0,0,0,0,-1,0,2,0],false)::rs0
      have valid1 : ∀ r ∈ rs1, Holds (mon x) r := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | hr
        · exact split1
        · exact valid0 _ hr
      exact check_sound (mon_evaluation x nz) guardRows (fun _ => guard_valid L) rs1 (.guard 16 [1,0,0,1,0,0,1,1,0]) (by decide +kernel) valid1
    ·
      let rs1 : List Rel := (![0,0,0,0,0,-1,0,2,0],true)::rs0
      have valid1 : ∀ r ∈ rs1, Holds (mon x) r := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | hr
        · exact split1
        · exact valid0 _ hr
      apply chart_0011021212_3 L (x 7) (x 8) (nz 7) (nz 8)
      · rw [← mon_edge L (by decide : 0<5) (by decide : 1<5) (by decide : 0≠1)]
        have h := chart_entry nz valid1 (a := edge 0 1) (v := ![0,0,0,0,0,0,0,0,0]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 2<5) (by decide : 0≠2)]
        have h := chart_entry nz valid1 (a := edge 0 2) (v := ![0,0,0,0,0,0,0,1,2]) (b := true) [1,0,0,2,1,1,1,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (2 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 3<5) (by decide : 0≠3)]
        have h := chart_entry nz valid1 (a := edge 0 3) (v := ![0,0,0,0,0,0,0,0,1]) (b := true) [1,0,0,1,0,0,1,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 0<5) (by decide : 4<5) (by decide : 0≠4)]
        have h := chart_entry nz valid1 (a := edge 0 4) (v := ![0,0,0,0,0,0,0,1,1]) (b := false) [1,-1,-1,3,0,1,2,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 2<5) (by decide : 1≠2)]
        have h := chart_entry nz valid1 (a := edge 1 2) (v := ![0,0,0,0,0,0,0,0,1]) (b := false) [1,-1,-1,2,0,1,2,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 3<5) (by decide : 1≠3)]
        have h := chart_entry nz valid1 (a := edge 1 3) (v := ![0,0,0,0,0,0,0,1,2]) (b := false) [1,-1,-1,3,1,1,2,1,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (2 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 1<5) (by decide : 4<5) (by decide : 1≠4)]
        have h := chart_entry nz valid1 (a := edge 1 4) (v := ![0,0,0,0,0,0,0,2,0]) (b := true) [-1,2,1,-2,0,-1,-2,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (2 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 2<5) (by decide : 3<5) (by decide : 2≠3)]
        have h := chart_entry nz valid1 (a := edge 2 3) (v := ![0,0,0,0,0,0,0,2,0]) (b := true) [0,1,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (-1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (2 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 2<5) (by decide : 4<5) (by decide : 2≠4)]
        have h := chart_entry nz valid1 (a := edge 2 4) (v := ![0,0,0,0,0,0,0,1,0]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (1 : ℤ) * (x 8 ^ (0 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
      · rw [← mon_edge L (by decide : 3<5) (by decide : 4<5) (by decide : 3≠4)]
        have h := chart_entry nz valid1 (a := edge 3 4) (v := ![0,0,0,0,0,0,0,0,1]) (b := false) [0,0,0,0,0,0,0,0,0] (by decide +kernel)
        change mon x _ = _
        rw [h,mon_nine]
        change (1:ℂ) * (x 0 ^ (0 : ℤ) * (x 1 ^ (0 : ℤ) * (x 2 ^ (0 : ℤ) * (x 3 ^ (0 : ℤ) * (x 4 ^ (0 : ℤ) * (x 5 ^ (0 : ℤ) * (x 6 ^ (0 : ℤ) * (x 7 ^ (0 : ℤ) * (x 8 ^ (1 : ℤ) * (1)))))))))) = _
        norm_num
        all_goals try field_simp [nz]
        all_goals ring
#print axioms geometric_0011021212
end Erdos831.Laurent
