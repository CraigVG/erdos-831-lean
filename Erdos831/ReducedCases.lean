module

public import Erdos831.Geometry

@[expose] public section
namespace Erdos831.LowerFive
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem reduced_0010120211_0 (a b c d : ℂ)
    (h1 : (-2*a^2*b*c + 2*a^2 + 2*a*b^2*c^2 - 2*a - 2*b^2*c^2 + 2*b*c) = 0)
    (h2 : (-c*(b - 1)*(a*b*c - a*b*d + a*b - a*d - b^2*c + b*c*d - b*c + b*d)) = 0)
    (h3 : (-(b*c - d)*(a*b*c - a*b*d - a*b + a*d + b^2*c - b*c*d - b*c + b*d)) = 0)
    (h4 : (-c*(d - 1)*(a*b*c - a*b*d - a*b + a*d + b^2*c - b*c*d - b*c + b*d)) = 0)
    (h5 : (-a*b*c^2 + a*b*c*d - a*b*d + a*b + a*c*d - a*d + b^2*c^2 - b^2*c - b*c^2*d + b*c^2 - b*c + b*d) = 0)
    (h6 : (a*b*c*(b - d)*(b + d)*(c - d)*(c + d)*(b*c - 1)^2) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + b*c) ≠ 0)
    (h9 : (a - 1) ≠ 0)
    (h10 : (a - b) ≠ 0)
    (h11 : (a - b*c) ≠ 0)
    (h12 : (a - b*d) ≠ 0)
    (h13 : (a - c) ≠ 0)
    (h14 : (a - d) ≠ 0)
    (h15 : (a*d - b) ≠ 0)
    (h16 : (a*d - b*c) ≠ 0)
    (h17 : (a*d - b*c^2) ≠ 0)
    (h18 : (b) ≠ 0)
    (h19 : (b - 1) ≠ 0)
    (h20 : (b - c) ≠ 0)
    (h21 : (b - d) ≠ 0)
    (h22 : (b*c - 1) ≠ 0)
    (h23 : (b*c - d) ≠ 0)
    (h24 : (b*c - d^2) ≠ 0)
    (h25 : (c) ≠ 0)
    (h26 : (c + 1) ≠ 0)
    (h27 : (c - 1) ≠ 0)
    (h28 : (c - d) ≠ 0)
    (h29 : (d) ≠ 0)
    (h30 : (d - 1) ≠ 0) : False := by
  exact (show (-2*a^2*b*c + 2*a^2 + 2*a*b^2*c^2 - 2*a - 2*b^2*c^2 + 2*b*c) ≠ 0 from (by rw [show (-2*a^2*b*c + 2*a^2 + 2*a*b^2*c^2 - 2*a - 2*b^2*c^2 + 2*b*c) = (-2:ℂ)*(b*c - 1)^1*(a - 1)^1*(a - b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 h22)) (pow_ne_zero 1 h9)) (pow_ne_zero 1 h11)))) h1
#print axioms reduced_0010120211_0
theorem reduced_0010120211_1 (a b c d : ℂ)
    (h1 : (c*(b - 1)*(a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d)) = 0)
    (h2 : ((b*c + d)*(a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d)) = 0)
    (h3 : (c*(d + 1)*(a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d)) = 0)
    (h4 : (a*b*c^2 - a*b*c*d - a*b*d - a*b + a*c*d + a*d - b^2*c^2 - b^2*c + b*c^2*d + b*c^2 + b*c - b*d) = 0)
    (h5 : (a*b*c*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = 0)
    (h6 : (a) ≠ 0)
    (h7 : (a + 1) ≠ 0)
    (h8 : (a + b*c) ≠ 0)
    (h9 : (a + b*d) ≠ 0)
    (h10 : (a + d) ≠ 0)
    (h11 : (a - 1) ≠ 0)
    (h12 : (a - b) ≠ 0)
    (h13 : (a - b*c) ≠ 0)
    (h14 : (a - c) ≠ 0)
    (h15 : (a*d + b) ≠ 0)
    (h16 : (a*d + b*c^2) ≠ 0)
    (h17 : (a*d - b*c) ≠ 0)
    (h18 : (b) ≠ 0)
    (h19 : (b + d) ≠ 0)
    (h20 : (b - 1) ≠ 0)
    (h21 : (b - c) ≠ 0)
    (h22 : (b - d) ≠ 0)
    (h23 : (b*c + 1) ≠ 0)
    (h24 : (b*c + d) ≠ 0)
    (h25 : (b*c + d^2) ≠ 0)
    (h26 : (b*c - 1) ≠ 0)
    (h27 : (c) ≠ 0)
    (h28 : (c + 1) ≠ 0)
    (h29 : (c + d) ≠ 0)
    (h30 : (c - 1) ≠ 0)
    (h31 : (c - d) ≠ 0)
    (h32 : (d) ≠ 0)
    (h33 : (d + 1) ≠ 0) : False := by
  have h34 : (a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d) = 0 := by
    by_contra hn
    exact (show (c*(b - 1)*(a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d)) ≠ 0 from (by rw [show (c*(b - 1)*(a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d)) = (1:ℂ)*(b - 1)^1*(c)^1*(a*b*c + a*b*d + a*b + a*d - b^2*c - b*c*d - b*c - b*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h20)) (pow_ne_zero 1 h27)) (pow_ne_zero 1 hn)))) h1
  have h35 : (a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d) = 0 := by
    by_contra hn
    exact (show ((b*c + d)*(a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d)) ≠ 0 from (by rw [show ((b*c + d)*(a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d)) = (1:ℂ)*(b*c + d)^1*(a*b*c + a*b*d + a*b - a*d - b^2*c + b*c*d + b*c + b*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h24)) (pow_ne_zero 1 hn)))) h2
  have h36 : (a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d) = 0 := by
    by_contra hn
    exact (show (c*(d + 1)*(a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d)) ≠ 0 from (by rw [show (c*(d + 1)*(a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d)) = (1:ℂ)*(d + 1)^1*(c)^1*(a*b*c - a*b*d + a*b + a*d + b^2*c + b*c*d - b*c + b*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h33)) (pow_ne_zero 1 h27)) (pow_ne_zero 1 hn)))) h3
  have h37 : (a*b*c - a*b*d - a*b + a*d - b^2*c + b*c*d + b*c - b*d) = 0 := by
    by_contra hn
    exact (show (a*b*c^2 - a*b*c*d - a*b*d - a*b + a*c*d + a*d - b^2*c^2 - b^2*c + b*c^2*d + b*c^2 + b*c - b*d) ≠ 0 from (by rw [show (a*b*c^2 - a*b*c*d - a*b*d - a*b + a*c*d + a*d - b^2*c^2 - b^2*c + b*c^2*d + b*c^2 + b*c - b*d) = (1:ℂ)*(c + 1)^1*(a*b*c - a*b*d - a*b + a*d - b^2*c + b*c*d + b*c - b*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h28)) (pow_ne_zero 1 hn)))) h4
  have h38 : ((b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = 0 := by
    by_contra hn
    have h39 : (b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2) ≠ 0 := by
      intro hx; apply hn
      linear_combination (b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2) * hx
    have h40 : (b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2) ≠ 0 := by
      intro hx; apply hn
      linear_combination (b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2) * hx
    exact (show (a*b*c*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) ≠ 0 from (by rw [show (a*b*c*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = (1:ℂ)*(a)^1*(b)^1*(c)^1*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)^1*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h6)) (pow_ne_zero 1 h18)) (pow_ne_zero 1 h27)) (pow_ne_zero 1 h39)) (pow_ne_zero 1 h40)))) h5
  by_cases h41 : (a*b - b^2 - b*d - b) = 0
  ·
    have h42 : (a*b*d + a*b + a*d - b*d) = 0 := by linear_combination h34-c*h41
    have h43 : (a - b - d - 1) = 0 := by
      by_contra hn
      exact (show (a*b - b^2 - b*d - b) ≠ 0 from (by rw [show (a*b - b^2 - b*d - b) = (1:ℂ)*(b)^1*(a - b - d - 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h18)) (pow_ne_zero 1 hn)))) h41
    by_cases h44 : (1 : ℂ) = 0
    ·
      have h45 : (-b - d - 1) = 0 := by linear_combination h43-a*h44
      exact (show (1 : ℂ) ≠ 0 from (by rw [show (1 : ℂ) = (1:ℂ) by ring]; exact (by norm_num : (1:ℂ) ≠ 0))) h44
    ·
      have h46 : (b^2*d + b^2 + 2*b*c*d + 2*b*c + b*d^2 + 2*b*d + b - d^2 - d) = 0 := by
        linear_combination (1 : ℂ)^1*h35-(b*c + b*d + b - d)*h43
      have h47 : (2*b^2*c - b^2*d + b^2 + 2*b*c*d - b*d^2 + 2*b*d + b + d^2 + d) = 0 := by
        linear_combination (1 : ℂ)^1*h36-(b*c - b*d + b + d)*h43
      have h48 : (-b^2*d - b^2 + 2*b*c*d + 2*b*c - b*d^2 - 2*b*d - b + d^2 + d) = 0 := by
        linear_combination (1 : ℂ)^1*h37-(b*c - b*d - b + d)*h43
      have h49 : ((b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = 0 := by
        linear_combination (1 : ℂ)^0*h38-(0 : ℂ)*h43
      have h50 : (b^2*d + b^2 + b*d^2 + 2*b*d + b + d^2 + d) = 0 := by
        linear_combination (1 : ℂ)^1*h42-(b*d + b + d)*h43
      have h51 : (b + d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h6
        linear_combination (1 : ℂ)*h43+he
      have h52 : (b + d + 2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h7
        linear_combination (1 : ℂ)*h43+he
      have h53 : (b*c + b + d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h8
        linear_combination (1 : ℂ)*h43+he
      have h54 : (b*d + b + d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h9
        linear_combination (1 : ℂ)*h43+he
      have h55 : (b + 2*d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h10
        linear_combination (1 : ℂ)*h43+he
      have h56 : (b + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h11
        linear_combination (1 : ℂ)*h43+he
      have h57 : (d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h12
        linear_combination (1 : ℂ)*h43+he
      have h58 : (-b*c + b + d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h13
        linear_combination (1 : ℂ)*h43+he
      have h59 : (b - c + d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h14
        linear_combination (1 : ℂ)*h43+he
      have h60 : (b*d + b + d^2 + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h15
        linear_combination (d)*h43+he
      have h61 : (b*c^2 + b*d + d^2 + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h16
        linear_combination (d)*h43+he
      have h62 : (-b*c + b*d + d^2 + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h44) h17
        linear_combination (d)*h43+he
      have h63 : (b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h18
        linear_combination (0 : ℂ)*h43+he
      have h64 : (b + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h19
        linear_combination (0 : ℂ)*h43+he
      have h65 : (b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h20
        linear_combination (0 : ℂ)*h43+he
      have h66 : (b - c) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h21
        linear_combination (0 : ℂ)*h43+he
      have h67 : (b - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h22
        linear_combination (0 : ℂ)*h43+he
      have h68 : (b*c + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h23
        linear_combination (0 : ℂ)*h43+he
      have h69 : (b*c + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h24
        linear_combination (0 : ℂ)*h43+he
      have h70 : (b*c + d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h25
        linear_combination (0 : ℂ)*h43+he
      have h71 : (b*c - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h26
        linear_combination (0 : ℂ)*h43+he
      have h72 : (c) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h27
        linear_combination (0 : ℂ)*h43+he
      have h73 : (c + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h28
        linear_combination (0 : ℂ)*h43+he
      have h74 : (c + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h29
        linear_combination (0 : ℂ)*h43+he
      have h75 : (c - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h30
        linear_combination (0 : ℂ)*h43+he
      have h76 : (c - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h31
        linear_combination (0 : ℂ)*h43+he
      have h77 : (d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h32
        linear_combination (0 : ℂ)*h43+he
      have h78 : (d + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h44) h33
        linear_combination (0 : ℂ)*h43+he
      have h79 : (d + 1) ≠ 0 := by
        intro hx; apply h54
        linear_combination (b + 1) * hx
      have h80 : (b + 1) ≠ 0 := by
        intro hx; apply h54
        linear_combination (d + 1) * hx
      have h81 : (b*c - b - d - 1) ≠ 0 := by
        intro hx; apply h58
        linear_combination (-1 : ℂ) * hx
      have h82 : (b*c - b*d - d^2 - d) ≠ 0 := by
        intro hx; apply h62
        linear_combination (-1 : ℂ) * hx
      have h83 : (b^2 + 2*b*c + b*d + b - d) = 0 := by
        by_contra hn
        exact (show (b^2*d + b^2 + 2*b*c*d + 2*b*c + b*d^2 + 2*b*d + b - d^2 - d) ≠ 0 from (by rw [show (b^2*d + b^2 + 2*b*c*d + 2*b*c + b*d^2 + 2*b*d + b - d^2 - d) = (1:ℂ)*(d + 1)^1*(b^2 + 2*b*c + b*d + b - d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h79)) (pow_ne_zero 1 hn)))) h46
      have h84 : (2*b*c - b*d + b + d + 1) = 0 := by
        by_contra hn
        exact (show (2*b^2*c - b^2*d + b^2 + 2*b*c*d - b*d^2 + 2*b*d + b + d^2 + d) ≠ 0 from (by rw [show (2*b^2*c - b^2*d + b^2 + 2*b*c*d - b*d^2 + 2*b*d + b + d^2 + d) = (1:ℂ)*(b + d)^1*(2*b*c - b*d + b + d + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h56)) (pow_ne_zero 1 hn)))) h47
      have h85 : (b^2 - 2*b*c + b*d + b - d) = 0 := by
        by_contra hn
        exact (show (-b^2*d - b^2 + 2*b*c*d + 2*b*c - b*d^2 - 2*b*d - b + d^2 + d) ≠ 0 from (by rw [show (-b^2*d - b^2 + 2*b*c*d + 2*b*c - b*d^2 - 2*b*d - b + d^2 + d) = (-1:ℂ)*(d + 1)^1*(b^2 - 2*b*c + b*d + b - d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h79)) (pow_ne_zero 1 hn)))) h48
      have h86 : ((b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = 0 := by
        by_contra hn
        have h87 : (b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2) ≠ 0 := by
          intro hx; apply hn
          linear_combination (b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2) * hx
        have h88 : (b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2) ≠ 0 := by
          intro hx; apply hn
          linear_combination (b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2) * hx
        exact (show ((b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) ≠ 0 from (by rw [show ((b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)) = (1:ℂ)*(b^2*c^2 - b^2*c*d + b*c^2*d + b*c*d^2 - b*c - b*d + c*d - d^2)^1*(b^2*c^2 + b^2*c*d - b*c^2*d + b*c*d^2 - b*c + b*d - c*d - d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h87)) (pow_ne_zero 1 h88)))) h49
      exact (show (b^2*d + b^2 + b*d^2 + 2*b*d + b + d^2 + d) ≠ 0 from (by rw [show (b^2*d + b^2 + b*d^2 + 2*b*d + b + d^2 + d) = (1:ℂ)*(d + 1)^1*(b + 1)^1*(b + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h79)) (pow_ne_zero 1 h80)) (pow_ne_zero 1 h56)))) h50
  ·
    have h89 : (-2*a^2*b*d - 2*a*b^2*d^2 - 2*a*b^2 - 2*b^3*d) = 0 := by
      linear_combination (a*b - b^2 - b*d - b)^1*h35-(a*b - b^2 + b*d + b)*h34
    have h90 : (-2*a^2*b^2*d - 2*a*b^3 - 2*a*b*d^2 - 2*b^2*d) = 0 := by
      linear_combination (a*b - b^2 - b*d - b)^1*h36-(a*b + b^2 + b*d - b)*h34
    have h91 : (-2*a^2*b^2*d - 2*a^2*b^2 + 2*a*b^3*d + 2*a*b^3 - 2*a*b*d^2 - 2*a*b*d + 2*b^2*d^2 + 2*b^2*d) = 0 := by
      linear_combination (a*b - b^2 - b*d - b)^1*h37-(a*b - b^2 + b*d + b)*h34
    have h92 : (b^2*(b + 1)^2*(2*a^2*b^2*d^2 + 3*a^2*b^2*d + a^2*b^2 + 2*a^2*b*d^2 + a^2*d^3 - a^2*d^2 - a*b^3*d^2 - a*b^3*d - 4*a*b^2*d^2 - a*b^2*d - a*b^2 + a*b*d^4 + a*b*d^3 + 4*a*b*d^2 + a*d^3 + a*d^2 + b^3*d^2 - b^3*d - 2*b^2*d^2 - b*d^4 - 3*b*d^3 - 2*b*d^2)*(a^2*b^2*d + a^2*b^2 - 2*a^2*b*d^3 - 2*a^2*b*d^2 + 2*a^2*b*d - a^2*d^3 + a^2*d^2 + a*b^3*d^2 + a*b^3*d + 2*a*b^2*d^3 + 2*a*b^2*d^2 - 5*a*b^2*d - a*b^2 + a*b*d^4 + 5*a*b*d^3 - 2*a*b*d^2 - 2*a*b*d - a*d^3 - a*d^2 - b^3*d^2 + b^3*d - 2*b^2*d^3 + 2*b^2*d^2 + 2*b^2*d - b*d^4 - b*d^3)) = 0 := by
      linear_combination (a*b - b^2 - b*d - b)^4*h38-(a*(a*(a*b^2*(b*(b*(b*(b*(b*(c*(c*(c - d - 1) + 2*d + 1) + d*(-2*d - 3) - 1) + c*(c*(d*(4*d - 1) - 2) + d*(d*(-4*d - 2) + 4) + 2) + d*(d*(d*(4*d + 6) - 6) - 7) - 2) + c*(c*(-c*d^2 + d^2*(d + 1)) + d*(2 - 6*d^2) + 1) + d*(d*(d*(10*d + 8) - 6) - 5) - 1) + c*(c*d^2*(d - 2) + d^2*(2 - 2*d^2)) + d*(d^2*(d*(2*d + 6) - 2) - 1)) + c*d^2*(d*(2 - d) - 1) + d^2*(d*(d*(3*d - 1) - 3) + 1)) + d^3*(d*(d - 2) + 1)) + b^2*(b*(b*(b*(b*(b*(b*(c*(c*(-3*c + 2*d + 2) + d*(2*d - 2) - 1) + d^2*(-2*d - 2)) + c*(c*(c*(-3*d - 3) + d*(7 - 10*d) + 8) + d*(d*(10*d + 4) - 11) - 5) + d*(d*(d*(-6*d - 12) + 8) + 7) + 2) + c*(c*(3*c*d^2 + d*(d*(-14*d - 12) + 8) + 6) + d*(d*(d*(6*d + 28) - 2) - 16) - 7) + d*(d*(d*(d*(-2*d - 28) - 16) + 22) + 16) + 4) + c*(c*(c*d^2*(3*d + 3) + d^2*(d*(-2*d - 7) + 4)) + d*(d*(d*(d*(12 - 2*d) + 10) - 8) - 7) - 3) + d*(d*(d^2*(d*(2*d - 4) - 24) + 6) + 11) + 2) + c*(c*d^2*(d*(4 - 2*d) + 6) + d^2*(d*(d*(2*d + 3) - 12) - 1)) + d*(d*(d*(d*(2*d^2 + 10) + 2) - 8) + 2)) + c*d^2*(d*(d*(d - 3) - 1) + 3) + d^2*(d*(d*(d + 12) - 3) - 2)) + d^3*(2*d^2 - 2))) + b^2*(b*(b*(b*(b*(b*(b*(b*(c*(c*(3*c - d - 1) - 3*d^2) + d^2*(d + 1)) + c*(c*(c*(6*d + 6) + d*(10*d - 7) - 8) + d*(d*(-10*d - 8) + 4) + 2) + d^2*(d*(2*d + 7) - 4)) + c*(c*(c*(6*d + 3) + d*(d*(24*d + 18) - 19) - 13) + d*(d^2*(-8*d - 32) + 16) + 7) + d*(d*(14*d^2 - 18) - 5) - 1) + c*(c*(c*d^2*(-6*d - 6) + d*(d^2*(14*d + 30) - 13) - 6) + d*(d*(d*(d*(2*d - 24) - 24) + 14) + 20) + 8) + d*(d*(d*(d*(d*(2 - 2*d) + 16) - 10) - 10) - 11) - 2) + c*(c*(c*d^2*(d*(-3*d - 6) - 3) + d^2*(d*(d*(d + 7) - 5) - 11)) + d*(d*(d*(d*(3*d^2 - 8) + 10) + 8) + 8) + 3) + d*(d*(d*(d*(d*(d*(-d - 7) - 8) - 6) + 16) + 14) - 7) - 1) + c*(c*d^2*(d*(d*(d - 4) - 11) - 6) + d^2*(d*(12*d + 8) - 4)) + d*(d*(d*(d*(d*(d*(-d - 8) - 14) - 6) + 26) + 12) - 1)) + c*d^2*(d*(d*(2*d + 1) - 4) - 3) + d^2*(d*(d*(3 - 3*d) + 7) + 1)) + d^3*(d*(d + 2) + 1))) + b^3*(b*(b*(b*(b*(b*(b*(b*c*(-c^2 + d^2) + c*(c*(c*(-3*d - 3) + d*(1 - 4*d) + 2) + d^2*(3*d + 3)) + d^2*(2 - d)) + c*(c*(c*(d*(-2*d - 6) - 3) + d*(d*(-12*d - 10) + 8) + 6) + d*(d*(d*(2*d + 10) + 2) - 2) - 1) + d^2*(d*(4 - 2*d) + 6)) + c*(c*(c*(d*(2*d^2 - 3) - 1) + d*(d*(d*(-12*d - 24) - 2) + 13) + 6) + d*(d*(d*(d*(8 - 2*d) + 10) - 4) - 7) - 3) + d*(d*(d*(2*d + 12) + 4) + 1)) + c*(c*(c*d^2*(d*(3*d + 6) + 3) + d*(d*(d*(d*(-4*d - 14) - 6) + 8) + 6) + 2) + d*(d*(d^2*(d*(-3*d - 2) + 6) - 6) - 8) - 3) + d*(d*(d*(d*(d*(2*d + 6) + 8) - 4) - 6) + 2)) + c*(c*(c*d^2*(d*(d*(d + 3) + 3) + 1) + d^2*(d*(d*(4 - d) + 11) + 6)) + d*(d^2*(d*(d*(d*(-d - 3) - 2) - 4) - 2) - 3) - 1) + d*(d*(d*(d*(d*(d*(d + 8) + 12) - 4) - 24) - 10) + 1)) + c*(c*d^2*(d*(d*(2*d + 6) + 6) + 2) + d^2*(d*(d*(-2*d - 1) + 4) + 3)) + d^2*(d*(d*(d*(d*(2*d + 6) + 4) - 10) - 14) - 4)) + c*d^2*(d*(d*(d + 3) + 3) + 1) + d^3*(d*(-d - 2) - 1)))*h34
    have h93 : (a) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h6
      linear_combination (0 : ℂ)*h34+he
    have h94 : (a + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h7
      linear_combination (0 : ℂ)*h34+he
    have h95 : (a^2*b - a*b^2*d - 2*a*b^2 - 2*a*b*d - a*b + b^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h8
      linear_combination (b)*h34+he
    have h96 : (a + b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h9
      linear_combination (0 : ℂ)*h34+he
    have h97 : (a + d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h10
      linear_combination (0 : ℂ)*h34+he
    have h98 : (a - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h11
      linear_combination (0 : ℂ)*h34+he
    have h99 : (a - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h12
      linear_combination (0 : ℂ)*h34+he
    have h100 : (a^2*b + a*b^2*d - a*b - b^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h13
      linear_combination (-b)*h34+he
    have h101 : (a^2*b - a*b^2 + a*d - b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h14
      linear_combination (-1 : ℂ)*h34+he
    have h102 : (a*d + b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h15
      linear_combination (0 : ℂ)*h34+he
    have h103 : (b*(a + b*d)*(a*b + d)*(a*d + b)) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 2 h41) h16
      linear_combination (a*b^2*c - a*b^2*d - a*b^2 - a*b*d - b^3*c - b^2*c*d - b^2*c + b^2*d)*h34+he
    have h104 : (a^2*b*d + a*b^2 - a*b*d^2 - b^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h17
      linear_combination (-b)*h34+he
    have h105 : (b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h18
      linear_combination (0 : ℂ)*h34+he
    have h106 : (b + d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h19
      linear_combination (0 : ℂ)*h34+he
    have h107 : (b - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h20
      linear_combination (0 : ℂ)*h34+he
    have h108 : (a*b^2 + a*b*d + a*b + a*d - b^3 - b^2*d - b^2 - b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h21
      linear_combination (-1 : ℂ)*h34+he
    have h109 : (b - d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h22
      linear_combination (0 : ℂ)*h34+he
    have h110 : (-a*b^2*d - a*b^2 - a*b*d + a*b + b^2*d - b^2 - b*d - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h23
      linear_combination (b)*h34+he
    have h111 : (-a*b^2*d - a*b^2 - b*d^2 - b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h24
      linear_combination (b)*h34+he
    have h112 : (-a*b^2*d - a*b^2 + a*b*d^2 - a*b*d - b^2*d^2 + b^2*d - b*d^3 - b*d^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h25
      linear_combination (b)*h34+he
    have h113 : (-a*b^2*d - a*b^2 - a*b*d - a*b + b^2*d + b^2 + b*d + b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h26
      linear_combination (b)*h34+he
    have h114 : (-a*b*d - a*b - a*d + b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h27
      linear_combination (1 : ℂ)*h34+he
    have h115 : (-a*b*d - a*d - b^2 - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h28
      linear_combination (1 : ℂ)*h34+he
    have h116 : (-a*b - a*d - b^2*d - b*d^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h29
      linear_combination (1 : ℂ)*h34+he
    have h117 : (-a*b*d - 2*a*b - a*d + b^2 + 2*b*d + b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h30
      linear_combination (1 : ℂ)*h34+he
    have h118 : (-2*a*b*d - a*b - a*d + b^2*d + b*d^2 + 2*b*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h41) h31
      linear_combination (1 : ℂ)*h34+he
    have h119 : (d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h32
      linear_combination (0 : ℂ)*h34+he
    have h120 : (d + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h41) h33
      linear_combination (0 : ℂ)*h34+he
    have h121 : (b) ≠ 0 := by
      intro hx; apply h95
      linear_combination (a^2 - a*b*d - 2*a*b - 2*a*d - a + b*d) * hx
    have h122 : (a^2 - a*b*d - 2*a*b - 2*a*d - a + b*d) ≠ 0 := by
      intro hx; apply h95
      linear_combination (b) * hx
    have h123 : (a*b + d) ≠ 0 := by
      intro hx; apply h101
      linear_combination (a - b) * hx
    have h124 : (a - d) ≠ 0 := by
      intro hx; apply h104
      linear_combination (a*b*d + b^2) * hx
    have h125 : (b + 1) ≠ 0 := by
      intro hx; apply h108
      linear_combination (a*b + a*d - b^2 - b*d) * hx
    have h126 : (a*b*d + a*b + a*d - a - b*d + b + d + 1) ≠ 0 := by
      intro hx; apply h110
      linear_combination (-b) * hx
    have h127 : (d + 1) ≠ 0 := by
      intro hx; apply h111
      linear_combination (-a*b^2 - b*d) * hx
    have h128 : (a*b*d + a*b - a*d^2 + a*d + b*d^2 - b*d + d^3 + d^2) ≠ 0 := by
      intro hx; apply h112
      linear_combination (-b) * hx
    have h129 : (a*b*d + a*b + a*d - b*d) ≠ 0 := by
      intro hx; apply h114
      linear_combination (-1 : ℂ) * hx
    have h130 : (a*b*d + 2*a*b + a*d - b^2 - 2*b*d - b) ≠ 0 := by
      intro hx; apply h117
      linear_combination (-1 : ℂ) * hx
    have h131 : (2*a*b*d + a*b + a*d - b^2*d - b*d^2 - 2*b*d) ≠ 0 := by
      intro hx; apply h118
      linear_combination (-1 : ℂ) * hx
    have h132 : (a - b - d - 1) ≠ 0 := by
      intro hx; apply h41
      linear_combination (b) * hx
    exact (show (-2*a^2*b*d - 2*a*b^2*d^2 - 2*a*b^2 - 2*b^3*d) ≠ 0 from (by rw [show (-2*a^2*b*d - 2*a*b^2*d^2 - 2*a*b^2 - 2*b^3*d) = (-2:ℂ)*(b)^1*(a + b*d)^1*(a*d + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) (pow_ne_zero 1 h121)) (pow_ne_zero 1 h96)) (pow_ne_zero 1 h102)))) h89
#print axioms reduced_0010120211_1
theorem reduced_0010122211_1 (a b c : ℂ)
    (h1 : (2*a^2*b + 2*a^2 + 2*a*b^2 - 2*a - 2*b^2 - 2*b) = 0)
    (h2 : (-2*a*b^2 - 2*a*b - 2*b^2*c - 2*b*c) = 0)
    (h3 : (-a*b^2 + a*b*c + a*b + 2*a*c^2 + a*c + b^2*c + 2*b^2 + b*c^2 + b*c - c^2) = 0)
    (h4 : (a*b^2*c - a*b^2 - 2*a*b*c^2 + a*b*c + a*b - b^2*c^2 - b^2*c + 2*b^2 + b*c^2 - b*c) = 0)
    (h5 : (a*b^2 - a + b^2*c - c) = 0)
    (h6 : (a*b^3*c^2 - a*b^3 - a*b*c^4 + a*b*c^2) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + 1) ≠ 0)
    (h9 : (a + b) ≠ 0)
    (h10 : (a + c) ≠ 0)
    (h11 : (a - 1) ≠ 0)
    (h12 : (a - b) ≠ 0)
    (h13 : (a - c) ≠ 0)
    (h14 : (a*c + 1) ≠ 0)
    (h15 : (a*c + b) ≠ 0)
    (h16 : (a*c + b^2) ≠ 0)
    (h17 : (b) ≠ 0)
    (h18 : (b + 1) ≠ 0)
    (h19 : (b + c) ≠ 0)
    (h20 : (b + c^2) ≠ 0)
    (h21 : (b - 1) ≠ 0)
    (h22 : (b - c) ≠ 0)
    (h23 : (c) ≠ 0)
    (h24 : (c + 1) ≠ 0)
    (h25 : (c - 1) ≠ 0) : False := by
  exact (show (2*a^2*b + 2*a^2 + 2*a*b^2 - 2*a - 2*b^2 - 2*b) ≠ 0 from (by rw [show (2*a^2*b + 2*a^2 + 2*a*b^2 - 2*a - 2*b^2 - 2*b) = (2:ℂ)*(b + 1)^1*(a - 1)^1*(a + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 1 h18)) (pow_ne_zero 1 h11)) (pow_ne_zero 1 h9)))) h1
#print axioms reduced_0010122211_1
theorem reduced_0010122211_3 (a b c : ℂ)
    (h1 : (2*a*b^2 + 2*a*b - 2*b^2*c - 2*b*c) = 0)
    (h2 : (a*b^2 + a*b*c + a*b - 2*a*c^2 - a*c + b^2*c + 2*b^2 - b*c^2 - b*c - c^2) = 0)
    (h3 : (-a*b^2*c - a*b^2 + 2*a*b*c^2 + a*b*c - a*b - b^2*c^2 + b^2*c + 2*b^2 - b*c^2 - b*c) = 0)
    (h4 : (-a*b^2 + 2*a*b*c + 2*a*c + a - b^2*c - 2*b^2 - 2*b + c) = 0)
    (h5 : (a*b^3*c^2 - a*b^3 - a*b*c^4 + a*b*c^2) = 0)
    (h6 : (a) ≠ 0)
    (h7 : (a + 1) ≠ 0)
    (h8 : (a + b) ≠ 0)
    (h9 : (a + c) ≠ 0)
    (h10 : (a - 1) ≠ 0)
    (h11 : (a - b) ≠ 0)
    (h12 : (a - c) ≠ 0)
    (h13 : (a*c + b) ≠ 0)
    (h14 : (a*c - 1) ≠ 0)
    (h15 : (a*c - b^2) ≠ 0)
    (h16 : (b) ≠ 0)
    (h17 : (b + 1) ≠ 0)
    (h18 : (b + c) ≠ 0)
    (h19 : (b - 1) ≠ 0)
    (h20 : (b - c) ≠ 0)
    (h21 : (b - c^2) ≠ 0)
    (h22 : (c) ≠ 0)
    (h23 : (c + 1) ≠ 0)
    (h24 : (c - 1) ≠ 0) : False := by
  exact (show (2*a*b^2 + 2*a*b - 2*b^2*c - 2*b*c) ≠ 0 from (by rw [show (2*a*b^2 + 2*a*b - 2*b^2*c - 2*b*c) = (2:ℂ)*(b + 1)^1*(b)^1*(a - c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 1 h17)) (pow_ne_zero 1 h16)) (pow_ne_zero 1 h12)))) h1
#print axioms reduced_0010122211_3
theorem reduced_0011021200_0 (a b c d : ℂ)
    (h1 : (-a*(b - c*d)*(2*a^2*c - a*b^2 - a*b*c*d - a*b - a*c*d + 2*b^2*d)) = 0)
    (h2 : (-a*c*(a - d)*(a*b - a*c*d + a*c - a*d - b*c + b*d - b + c*d)) = 0)
    (h3 : (a*(a - d)*(a*b*c - a*c^2*d - a*c^2 + a*c*d + b*c*d - b*d^2 - b*d + c*d^2)) = 0)
    (h4 : (-a*c*(b - d)*(a*b - a*c*d - a*c + a*d + b*c*d - b*d^2 - b*d + c*d^2)) = 0)
    (h5 : (a*(b - c)*(a*b - a*c*d + a*c - a*d - b*c*d + b*d^2 - b*d + c*d^2)) = 0)
    (h6 : (c*d*(a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2)*(a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2)) = 0)
    (h7 : (c*d*(a - d)*(a + d)*(c - d)*(c + d)*(a*c - b)^2) = 0)
    (h8 : (a) ≠ 0)
    (h9 : (a - 1) ≠ 0)
    (h10 : (a - b) ≠ 0)
    (h11 : (a - b*d) ≠ 0)
    (h12 : (a - c) ≠ 0)
    (h13 : (a - c*d) ≠ 0)
    (h14 : (a - d) ≠ 0)
    (h15 : (a - d^2) ≠ 0)
    (h16 : (a*c - b) ≠ 0)
    (h17 : (a*c - b^2) ≠ 0)
    (h18 : (a*c - b*d) ≠ 0)
    (h19 : (a*c - d) ≠ 0)
    (h20 : (a*c - d^2) ≠ 0)
    (h21 : (b) ≠ 0)
    (h22 : (b + c) ≠ 0)
    (h23 : (b + c*d) ≠ 0)
    (h24 : (b - 1) ≠ 0)
    (h25 : (b - c) ≠ 0)
    (h26 : (b - c^2) ≠ 0)
    (h27 : (b - c*d) ≠ 0)
    (h28 : (b - d) ≠ 0)
    (h29 : (b - d^2) ≠ 0)
    (h30 : (c) ≠ 0)
    (h31 : (c - 1) ≠ 0)
    (h32 : (c - d) ≠ 0)
    (h33 : (d) ≠ 0)
    (h34 : (d - 1) ≠ 0) : False := by
  have h35 : (2*a^2*c - a*b^2 - a*b*c*d - a*b - a*c*d + 2*b^2*d) = 0 := by
    by_contra hn
    exact (show (-a*(b - c*d)*(2*a^2*c - a*b^2 - a*b*c*d - a*b - a*c*d + 2*b^2*d)) ≠ 0 from (by rw [show (-a*(b - c*d)*(2*a^2*c - a*b^2 - a*b*c*d - a*b - a*c*d + 2*b^2*d)) = (-1:ℂ)*(b - c*d)^1*(a)^1*(2*a^2*c - a*b^2 - a*b*c*d - a*b - a*c*d + 2*b^2*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h27)) (pow_ne_zero 1 h8)) (pow_ne_zero 1 hn)))) h1
  have h36 : (a*b - a*c*d + a*c - a*d - b*c + b*d - b + c*d) = 0 := by
    by_contra hn
    exact (show (-a*c*(a - d)*(a*b - a*c*d + a*c - a*d - b*c + b*d - b + c*d)) ≠ 0 from (by rw [show (-a*c*(a - d)*(a*b - a*c*d + a*c - a*d - b*c + b*d - b + c*d)) = (-1:ℂ)*(a)^1*(c)^1*(a - d)^1*(a*b - a*c*d + a*c - a*d - b*c + b*d - b + c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h8)) (pow_ne_zero 1 h30)) (pow_ne_zero 1 h14)) (pow_ne_zero 1 hn)))) h2
  have h37 : (a*b*c - a*c^2*d - a*c^2 + a*c*d + b*c*d - b*d^2 - b*d + c*d^2) = 0 := by
    by_contra hn
    exact (show (a*(a - d)*(a*b*c - a*c^2*d - a*c^2 + a*c*d + b*c*d - b*d^2 - b*d + c*d^2)) ≠ 0 from (by rw [show (a*(a - d)*(a*b*c - a*c^2*d - a*c^2 + a*c*d + b*c*d - b*d^2 - b*d + c*d^2)) = (1:ℂ)*(a)^1*(a - d)^1*(a*b*c - a*c^2*d - a*c^2 + a*c*d + b*c*d - b*d^2 - b*d + c*d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h8)) (pow_ne_zero 1 h14)) (pow_ne_zero 1 hn)))) h3
  have h38 : (a*b - a*c*d - a*c + a*d + b*c*d - b*d^2 - b*d + c*d^2) = 0 := by
    by_contra hn
    exact (show (-a*c*(b - d)*(a*b - a*c*d - a*c + a*d + b*c*d - b*d^2 - b*d + c*d^2)) ≠ 0 from (by rw [show (-a*c*(b - d)*(a*b - a*c*d - a*c + a*d + b*c*d - b*d^2 - b*d + c*d^2)) = (-1:ℂ)*(b - d)^1*(a)^1*(c)^1*(a*b - a*c*d - a*c + a*d + b*c*d - b*d^2 - b*d + c*d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h28)) (pow_ne_zero 1 h8)) (pow_ne_zero 1 h30)) (pow_ne_zero 1 hn)))) h4
  have h39 : (a*b - a*c*d + a*c - a*d - b*c*d + b*d^2 - b*d + c*d^2) = 0 := by
    by_contra hn
    exact (show (a*(b - c)*(a*b - a*c*d + a*c - a*d - b*c*d + b*d^2 - b*d + c*d^2)) ≠ 0 from (by rw [show (a*(b - c)*(a*b - a*c*d + a*c - a*d - b*c*d + b*d^2 - b*d + c*d^2)) = (1:ℂ)*(b - c)^1*(a)^1*(a*b - a*c*d + a*c - a*d - b*c*d + b*d^2 - b*d + c*d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h25)) (pow_ne_zero 1 h8)) (pow_ne_zero 1 hn)))) h5
  have h40 : ((a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2)*(a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2)) = 0 := by
    by_contra hn
    have h41 : (a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2) ≠ 0 := by
      intro hx; apply hn
      linear_combination (a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2) * hx
    have h42 : (a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2) ≠ 0 := by
      intro hx; apply hn
      linear_combination (a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2) * hx
    exact (show (c*d*(a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2)*(a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2)) ≠ 0 from (by rw [show (c*d*(a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2)*(a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2)) = (1:ℂ)*(c)^1*(d)^1*(a*b*c - a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 - b*c*d + b*d^2)^1*(a*b*c - a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 - b*c*d + b*d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h30)) (pow_ne_zero 1 h33)) (pow_ne_zero 1 h41)) (pow_ne_zero 1 h42)))) h6
  have h43 : ((a + d)*(c + d)) = 0 := by
    by_contra hn
    have h44 : (a + d) ≠ 0 := by
      intro hx; apply hn
      linear_combination (c + d) * hx
    have h45 : (c + d) ≠ 0 := by
      intro hx; apply hn
      linear_combination (a + d) * hx
    exact (show (c*d*(a - d)*(a + d)*(c - d)*(c + d)*(a*c - b)^2) ≠ 0 from (by rw [show (c*d*(a - d)*(a + d)*(c - d)*(c + d)*(a*c - b)^2) = (1:ℂ)*(c - d)^1*(c + d)^1*(c)^1*(d)^1*(a - d)^1*(a + d)^1*(a*c - b)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h32)) (pow_ne_zero 1 h45)) (pow_ne_zero 1 h30)) (pow_ne_zero 1 h33)) (pow_ne_zero 1 h14)) (pow_ne_zero 1 h44)) (pow_ne_zero 2 h16)))) h7
  by_cases h46 : (b - c*d + c - d) = 0
  ·
    have h47 : (-b*c + b*d - b + c*d) = 0 := by linear_combination h36-a*h46
    have h48 : (b*c - b*d + b - c*d) = 0 := by
      by_contra hn
      exact (show (-b*c + b*d - b + c*d) ≠ 0 from (by rw [show (-b*c + b*d - b + c*d) = (-1:ℂ)*(b*c - b*d + b - c*d)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h47
    by_cases h49 : (1 - d) = 0
    ·
      have h50 : (b - d) = 0 := by linear_combination h46-c*h49
      exact (show (1 - d) ≠ 0 from (by rw [show (1 - d) = (-1:ℂ)*(d - 1)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h34)))) h49
    ·
      have h51 : (a*(a*(-2*b + 2*d) + b*(b*(2*d - 1) + d*(2 - d) - 1) - d^2) + b^2*d*(2 - 2*d)) = 0 := by
        linear_combination (1 - d)^1*h35-(2*a^2 - a*b*d - a*d)*h46
      have h52 : (-(b - d^2)*(2*a*b - 2*a*d - b*d^2 + b*d - d^2 + d)) = 0 := by
        linear_combination (1 - d)^2*h37-(2*a*b + a*c*d^2 - a*c - 2*a*d^2 - b*d^2 + b*d - d^3 + d^2)*h46
      have h53 : (2*a*b - 2*a*d^2 - b^2*d + b*d^3 - b*d + d^3) = 0 := by
        linear_combination (1 - d)^1*h38-(-a*d - a + b*d + d^2)*h46
      have h54 : (b^2*d - b*d^3 - b*d + d^3) = 0 := by
        linear_combination (1 - d)^1*h39-(-a*d + a - b*d + d^2)*h46
      have h55 : (a*(b - 1)*(b - d^2)^2*(a*b + a - 2*b*d)) = 0 := by
        linear_combination (1 - d)^2*h40-(a*(a*(b*(b*(-b + c*(1 - d) + d*(2*d - 1)) + d*(2 - d)) + c*d^2*(d - 1) - d^3) + b*(b*(2*b*d + c*d*(2*d - 2) + d^2*(-2*d - 2)) + c*d^3*(2 - 2*d) + 2*d^4)) + b^2*(b*d^2*(d*(2 - d) - 1) + c*d^2*(d*(d*(d - 1) - 1) + 1) + d^3*(d*(2 - d) - 1)))*h46
      have h56 : (-a*b - a*d^2 + 2*a*d - b*d - d^3 + 2*d^2) = 0 := by
        linear_combination (1 - d)^1*h43-(a + d)*h46
      have h57 : (-b^2 + b*d^2 + b - d^2) = 0 := by
        linear_combination (1 - d)^1*h48-(b - d)*h46
      have h58 : (a) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h8
        linear_combination (0 : ℂ)*h46+he
      have h59 : (a - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h9
        linear_combination (0 : ℂ)*h46+he
      have h60 : (a - b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h10
        linear_combination (0 : ℂ)*h46+he
      have h61 : (a - b*d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h11
        linear_combination (0 : ℂ)*h46+he
      have h62 : (-a*d + a + b - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h12
        linear_combination (-1 : ℂ)*h46+he
      have h63 : (-a*d + a + b*d - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h13
        linear_combination (-d)*h46+he
      have h64 : (a - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h14
        linear_combination (0 : ℂ)*h46+he
      have h65 : (a - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h15
        linear_combination (0 : ℂ)*h46+he
      have h66 : (-a*b + a*d + b*d - b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h16
        linear_combination (a)*h46+he
      have h67 : (-a*b + a*d + b^2*d - b^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h17
        linear_combination (a)*h46+he
      have h68 : (-a*b + a*d + b*d^2 - b*d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h18
        linear_combination (a)*h46+he
      have h69 : (-a*b + a*d + d^2 - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h19
        linear_combination (a)*h46+he
      have h70 : (-a*b + a*d + d^3 - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h20
        linear_combination (a)*h46+he
      have h71 : (b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h21
        linear_combination (0 : ℂ)*h46+he
      have h72 : (-b*d + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h22
        linear_combination (1 : ℂ)*h46+he
      have h73 : (-2*b*d + b + d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h23
        linear_combination (d)*h46+he
      have h74 : (b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h24
        linear_combination (0 : ℂ)*h46+he
      have h75 : (-b*d + 2*b - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h25
        linear_combination (-1 : ℂ)*h46+he
      have h76 : (-b^2 + b*d^2 + b - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 2 h49) h26
        linear_combination (b + c*d - c - d)*h46+he
      have h77 : (b - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h27
        linear_combination (-d)*h46+he
      have h78 : (b - d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h28
        linear_combination (0 : ℂ)*h46+he
      have h79 : (b - d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h29
        linear_combination (0 : ℂ)*h46+he
      have h80 : (-b + d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h30
        linear_combination (1 : ℂ)*h46+he
      have h81 : (-b + 2*d - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h31
        linear_combination (1 : ℂ)*h46+he
      have h82 : (-b + d^2) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h49) h32
        linear_combination (1 : ℂ)*h46+he
      have h83 : (d) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h33
        linear_combination (0 : ℂ)*h46+he
      have h84 : (d - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h49) h34
        linear_combination (0 : ℂ)*h46+he
      have h85 : (a*d - a - b + d) ≠ 0 := by
        intro hx; apply h62
        linear_combination (-1 : ℂ) * hx
      have h86 : (a*d - a - b*d + d^2) ≠ 0 := by
        intro hx; apply h63
        linear_combination (-1 : ℂ) * hx
      have h87 : (a*b - a*d - b*d + b) ≠ 0 := by
        intro hx; apply h66
        linear_combination (-1 : ℂ) * hx
      have h88 : (a*b - a*d - b^2*d + b^2) ≠ 0 := by
        intro hx; apply h67
        linear_combination (-1 : ℂ) * hx
      have h89 : (a*b - a*d - b*d^2 + b*d) ≠ 0 := by
        intro hx; apply h68
        linear_combination (-1 : ℂ) * hx
      have h90 : (a*b - a*d - d^2 + d) ≠ 0 := by
        intro hx; apply h69
        linear_combination (-1 : ℂ) * hx
      have h91 : (a*b - a*d - d^3 + d^2) ≠ 0 := by
        intro hx; apply h70
        linear_combination (-1 : ℂ) * hx
      have h92 : (b - 1) ≠ 0 := by
        intro hx; apply h72
        linear_combination (-d) * hx
      have h93 : (d) ≠ 0 := by
        intro hx; apply h72
        linear_combination (1 - b) * hx
      have h94 : (2*b*d - b - d^2) ≠ 0 := by
        intro hx; apply h73
        linear_combination (-1 : ℂ) * hx
      have h95 : (b*d - 2*b + d) ≠ 0 := by
        intro hx; apply h75
        linear_combination (-1 : ℂ) * hx
      have h96 : (b - d^2) ≠ 0 := by
        intro hx; apply h76
        linear_combination (1 - b) * hx
      have h97 : (b - 2*d + 1) ≠ 0 := by
        intro hx; apply h81
        linear_combination (-1 : ℂ) * hx
      have h98 : (a*(a*(2*b - 2*d) + b*(b*(1 - 2*d) + d*(d - 2) + 1) + d^2) + b^2*d*(2*d - 2)) = 0 := by
        by_contra hn
        exact (show (a*(a*(-2*b + 2*d) + b*(b*(2*d - 1) + d*(2 - d) - 1) - d^2) + b^2*d*(2 - 2*d)) ≠ 0 from (by rw [show (a*(a*(-2*b + 2*d) + b*(b*(2*d - 1) + d*(2 - d) - 1) - d^2) + b^2*d*(2 - 2*d)) = (-1:ℂ)*(a*(a*(2*b - 2*d) + b*(b*(1 - 2*d) + d*(d - 2) + 1) + d^2) + b^2*d*(2*d - 2))^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h51
      have h99 : (2*a*b - 2*a*d - b*d^2 + b*d - d^2 + d) = 0 := by
        by_contra hn
        exact (show (-(b - d^2)*(2*a*b - 2*a*d - b*d^2 + b*d - d^2 + d)) ≠ 0 from (by rw [show (-(b - d^2)*(2*a*b - 2*a*d - b*d^2 + b*d - d^2 + d)) = (-1:ℂ)*(b - d^2)^1*(2*a*b - 2*a*d - b*d^2 + b*d - d^2 + d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h96)) (pow_ne_zero 1 hn)))) h52
      have h100 : (2*a - b*d - d) = 0 := by
        by_contra hn
        exact (show (2*a*b - 2*a*d^2 - b^2*d + b*d^3 - b*d + d^3) ≠ 0 from (by rw [show (2*a*b - 2*a*d^2 - b^2*d + b*d^3 - b*d + d^3) = (1:ℂ)*(b - d^2)^1*(2*a - b*d - d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h96)) (pow_ne_zero 1 hn)))) h53
      exact (show (b^2*d - b*d^3 - b*d + d^3) ≠ 0 from (by rw [show (b^2*d - b*d^3 - b*d + d^3) = (1:ℂ)*(d)^1*(b - 1)^1*(b - d^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h93)) (pow_ne_zero 1 h92)) (pow_ne_zero 1 h96)))) h54
  ·
    have h101 : (b*(b*(b*(b*(-c + 3*d - 1) + c*(-c + d*(7 - 4*d) - 2) + d*(2 - 5*d) - 1) + c*(c*(c*(d*(d - 1) + 2) + d*(d*(d - 1) - 2) + 3) + d*(d*(3*d - 2) - 1) + 1) + d*(d*(2*d - 1) + 1)) + c*(c*(c*d*(d*(2 - d) - 5) + d*(d*(7 - 2*d) - 4)) - d^3)) + c^2*(c*d^2*(3 - d) - d^3)) = 0 := by
      linear_combination (b - c*d + c - d)^2*h35-(a*(2*b*c + c*(c*(2 - 2*d) - 2*d)) + b*(b*(-b - c + d - 1) + c*(c*(d*(d - 1) + 2) + d*(d - 2) + 1) + d) + c*(c*d*(d - 3) + d^2))*h36
    have h102 : ((c - d)*(b^2*c + b^2*d + b^2 - b*c^2*d - b*c^2 - b*c*d^2 - b*c - b*d^2 - b*d + c^2*d^2 + c^2*d + c*d^2)) = 0 := by
      linear_combination (b - c*d + c - d)^1*h37-(b*c - c^2*d - c^2 + c*d)*h36
    have h103 : (b*(b*(c*(d + 1) + d*(-d - 2) + 1) + c*(c*(-d^2 - 1) + d*(d*(d + 1) - 1) - 1) + d*(d^2 + 1)) + c*(c*d*(d*(2 - d) + 1) + d^2*(-d - 1))) = 0 := by
      linear_combination (b - c*d + c - d)^1*h38-(b - c*d - c + d)*h36
    have h104 : (-(d - 1)*(b - c*d + c - d)*(b*c - b*d + b - c*d)) = 0 := by
      linear_combination (b - c*d + c - d)^1*h39-(b - c*d + c - d)*h36
    have h105 : (-(b^3*d + b^2*c^2 - 2*b^2*c*d^2 - 2*b^2*c*d + b^2*d^2 - b^2 + b*c^2*d^3 - b*c^2*d + 2*b*c*d^2 + 2*b*c*d - b*d^3 - c^2*d^2)*(b^3*d - b^2*c^2 - 2*b^2*c*d^2 + 4*b^2*c*d - 2*b^2*c - 3*b^2*d^2 + 2*b^2*d - b^2 + b*c^2*d^3 - 2*b*c^2*d^2 + 3*b*c^2*d + 2*b*c*d^3 - 4*b*c*d^2 + 2*b*c*d + b*d^3 - c^2*d^2)) = 0 := by
      linear_combination (b - c*d + c - d)^2*h40-(a*(b*(b*(b*(c*(c - 2*d) + d^2 - 1) + c*(c*(c*(1 - d) + d*(2*d - 3)) + d*(d*(3 - d) + 3) - 1) + d*(1 - d^2)) + c*(c*d*(2 - 3*d) - 2*d^2)) + c^2*(c*d^2*(d - 1) + d^3)) + b*(b*(b*(2*b*d + c*(c*(c - 5*d + 1) + d^2 - 1) + d*(d*(-3*d - 1) + 1) - 1) + c*(c*(c*d*(2*d - 3) + d*(d*(2*d + 4) + 2)) + d*(d*(d*(2*d - 3) - 2) + 3)) + 2*d^4) + c^2*(c*d^2*(d*(2 - 2*d) - 1) + d^2*(d*(1 - 2*d) - 3))) + c^3*d^3)*h36
    have h106 : (b*c^2 + b*c*d + b*c + b*d - c^2*d^2 - c*d^3 - c*d^2 - d^3) = 0 := by
      linear_combination (b - c*d + c - d)^1*h43-(c + d)*h36
    have h107 : (b*c - b*d + b - c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h8
      linear_combination (1 : ℂ)*h36+he
    have h108 : (b*c - b*d - c + d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h9
      linear_combination (1 : ℂ)*h36+he
    have h109 : (-b^2 + b*c*d + b - c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h10
      linear_combination (1 : ℂ)*h36+he
    have h110 : (-b^2*d + b*c*d^2 - b*c*d + b*c + b*d^2 - b*d + b - c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h11
      linear_combination (1 : ℂ)*h36+he
    have h111 : (-b*d + b + c^2*d - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h12
      linear_combination (1 : ℂ)*h36+he
    have h112 : (-b*c*d + b*c - b*d + b + c^2*d^2 - c^2*d + c*d^2 - c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h13
      linear_combination (1 : ℂ)*h36+he
    have h113 : (b*c - 2*b*d + b + c*d^2 - 2*c*d + d^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h14
      linear_combination (1 : ℂ)*h36+he
    have h114 : (b*c - b*d^2 - b*d + b + c*d^3 - c*d^2 - c*d + d^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h15
      linear_combination (1 : ℂ)*h36+he
    have h115 : (-b^2 + b*c^2 + b*d - c^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h16
      linear_combination (c)*h36+he
    have h116 : (-b^3 + b^2*c*d - b^2*c + b^2*d + b*c^2 - b*c*d + b*c - c^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h17
      linear_combination (c)*h36+he
    have h117 : (-b^2*d + b*c^2 + b*c*d^2 - 2*b*c*d + b*c + b*d^2 - c^2*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h18
      linear_combination (c)*h36+he
    have h118 : (b*c^2 - b*c*d + b*c - b*d - c^2*d + c*d^2 - c*d + d^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h19
      linear_combination (c)*h36+he
    have h119 : (b*c^2 - b*c*d + b*c - b*d^2 - c^2*d + c*d^3 - c*d^2 + d^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h46) h20
      linear_combination (c)*h36+he
    have h120 : (b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h21
      linear_combination (0 : ℂ)*h36+he
    have h121 : (b + c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h22
      linear_combination (0 : ℂ)*h36+he
    have h122 : (b + c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h23
      linear_combination (0 : ℂ)*h36+he
    have h123 : (b - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h24
      linear_combination (0 : ℂ)*h36+he
    have h124 : (b - c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h25
      linear_combination (0 : ℂ)*h36+he
    have h125 : (b - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h26
      linear_combination (0 : ℂ)*h36+he
    have h126 : (b - c*d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h27
      linear_combination (0 : ℂ)*h36+he
    have h127 : (b - d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h28
      linear_combination (0 : ℂ)*h36+he
    have h128 : (b - d^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h29
      linear_combination (0 : ℂ)*h36+he
    have h129 : (c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h30
      linear_combination (0 : ℂ)*h36+he
    have h130 : (c - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h31
      linear_combination (0 : ℂ)*h36+he
    have h131 : (c - d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h32
      linear_combination (0 : ℂ)*h36+he
    have h132 : (d) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h33
      linear_combination (0 : ℂ)*h36+he
    have h133 : (d - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h46) h34
      linear_combination (0 : ℂ)*h36+he
    have h134 : (c - d) ≠ 0 := by
      intro hx; apply h108
      linear_combination (b - 1) * hx
    have h135 : (b - 1) ≠ 0 := by
      intro hx; apply h108
      linear_combination (c - d) * hx
    have h136 : (b - c*d) ≠ 0 := by
      intro hx; apply h109
      linear_combination (1 - b) * hx
    have h137 : (b^2*d - b*c*d^2 + b*c*d - b*c - b*d^2 + b*d - b + c*d) ≠ 0 := by
      intro hx; apply h110
      linear_combination (-1 : ℂ) * hx
    have h138 : (d - 1) ≠ 0 := by
      intro hx; apply h111
      linear_combination (-b + c^2) * hx
    have h139 : (b - c^2) ≠ 0 := by
      intro hx; apply h111
      linear_combination (1 - d) * hx
    have h140 : (c + 1) ≠ 0 := by
      intro hx; apply h112
      linear_combination (-b*d + b + c*d^2 - c*d) * hx
    have h141 : (b - d) ≠ 0 := by
      intro hx; apply h115
      linear_combination (-b + c^2) * hx
    have h142 : (b^3 - b^2*c*d + b^2*c - b^2*d - b*c^2 + b*c*d - b*c + c^2*d) ≠ 0 := by
      intro hx; apply h116
      linear_combination (-1 : ℂ) * hx
    have h143 : (b^2*d - b*c^2 - b*c*d^2 + 2*b*c*d - b*c - b*d^2 + c^2*d) ≠ 0 := by
      intro hx; apply h117
      linear_combination (-1 : ℂ) * hx
    have h144 : (b*(b*(b*(b*(c - 3*d + 1) + c*(c + d*(4*d - 7) + 2) + d*(5*d - 2) + 1) + c*(c*(c*(d*(1 - d) - 2) + d*(d*(1 - d) + 2) - 3) + d*(d*(2 - 3*d) + 1) - 1) + d*(d*(1 - 2*d) - 1)) + c*(c*(c*d*(d*(d - 2) + 5) + d*(d*(2*d - 7) + 4)) + d^3)) + c^2*(c*d^2*(d - 3) + d^3)) = 0 := by
      by_contra hn
      exact (show (b*(b*(b*(b*(-c + 3*d - 1) + c*(-c + d*(7 - 4*d) - 2) + d*(2 - 5*d) - 1) + c*(c*(c*(d*(d - 1) + 2) + d*(d*(d - 1) - 2) + 3) + d*(d*(3*d - 2) - 1) + 1) + d*(d*(2*d - 1) + 1)) + c*(c*(c*d*(d*(2 - d) - 5) + d*(d*(7 - 2*d) - 4)) - d^3)) + c^2*(c*d^2*(3 - d) - d^3)) ≠ 0 from (by rw [show (b*(b*(b*(b*(-c + 3*d - 1) + c*(-c + d*(7 - 4*d) - 2) + d*(2 - 5*d) - 1) + c*(c*(c*(d*(d - 1) + 2) + d*(d*(d - 1) - 2) + 3) + d*(d*(3*d - 2) - 1) + 1) + d*(d*(2*d - 1) + 1)) + c*(c*(c*d*(d*(2 - d) - 5) + d*(d*(7 - 2*d) - 4)) - d^3)) + c^2*(c*d^2*(3 - d) - d^3)) = (-1:ℂ)*(b*(b*(b*(b*(c - 3*d + 1) + c*(c + d*(4*d - 7) + 2) + d*(5*d - 2) + 1) + c*(c*(c*(d*(1 - d) - 2) + d*(d*(1 - d) + 2) - 3) + d*(d*(2 - 3*d) + 1) - 1) + d*(d*(1 - 2*d) - 1)) + c*(c*(c*d*(d*(d - 2) + 5) + d*(d*(2*d - 7) + 4)) + d^3)) + c^2*(c*d^2*(d - 3) + d^3))^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h101
    have h145 : (b*(b*(c + d + 1) + c*(c*(-d - 1) - d^2 - 1) + d*(-d - 1)) + c*(c*d*(d + 1) + d^2)) = 0 := by
      by_contra hn
      exact (show ((c - d)*(b^2*c + b^2*d + b^2 - b*c^2*d - b*c^2 - b*c*d^2 - b*c - b*d^2 - b*d + c^2*d^2 + c^2*d + c*d^2)) ≠ 0 from (by rw [show ((c - d)*(b^2*c + b^2*d + b^2 - b*c^2*d - b*c^2 - b*c*d^2 - b*c - b*d^2 - b*d + c^2*d^2 + c^2*d + c*d^2)) = (1:ℂ)*(c - d)^1*(b*(b*(c + d + 1) + c*(c*(-d - 1) - d^2 - 1) + d*(-d - 1)) + c*(c*d*(d + 1) + d^2))^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h134)) (pow_ne_zero 1 hn)))) h102
    exact (show (-(d - 1)*(b - c*d + c - d)*(b*c - b*d + b - c*d)) ≠ 0 from (by rw [show (-(d - 1)*(b - c*d + c - d)*(b*c - b*d + b - c*d)) = (-1:ℂ)*(d - 1)^1*(b - c*d + c - d)^1*(b*c - b*d + b - c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h138)) (pow_ne_zero 1 h46)) (pow_ne_zero 1 h107)))) h104
#print axioms reduced_0011021200_0
theorem reduced_0011021200_1 (a b c d : ℂ)
    (h1 : (-a^2*b^3 - a^2*b^2 + a^2*b*c^2*d^2 + a^2*c^2*d^2) = 0)
    (h2 : (-a*c*(a + d)*(a*b - a*c*d - a*c - a*d - b*c - b*d - b + c*d)) = 0)
    (h3 : (-a*(a - d)*(a*b*c - a*c^2*d - a*c^2 - a*c*d + b*c*d + b*d^2 + b*d - c*d^2)) = 0)
    (h4 : (a*c*(b - d)*(a*b + a*c*d - a*c + a*d + b*c*d - b*d^2 + b*d + c*d^2)) = 0)
    (h5 : (-a*(b - c)*(a*b + a*c*d + a*c - a*d + b*c*d - b*d^2 - b*d - c*d^2)) = 0)
    (h6 : (-c*d*(a*b*c + a*b*d - a*b + a*c*d + b^2*d - b*c*d^2 + b*c*d + b*d^2)*(a*b*c + a*b*d + a*b - a*c*d - b^2*d + b*c*d^2 + b*c*d + b*d^2)) = 0)
    (h7 : (-c*d*(a^2*c^2 - a^2*c*d + a*b*c + a*b*d + a*c^2*d + a*c*d^2 - b*c*d + b*d^2)*(a^2*c^2 + a^2*c*d + a*b*c - a*b*d - a*c^2*d + a*c*d^2 + b*c*d + b*d^2)) = 0)
    (h8 : (a) ≠ 0)
    (h9 : (a + b) ≠ 0)
    (h10 : (a + b*d) ≠ 0)
    (h11 : (a + c*d) ≠ 0)
    (h12 : (a + d) ≠ 0)
    (h13 : (a - 1) ≠ 0)
    (h14 : (a - b*d) ≠ 0)
    (h15 : (a - c) ≠ 0)
    (h16 : (a - d) ≠ 0)
    (h17 : (a - d^2) ≠ 0)
    (h18 : (a*c + b) ≠ 0)
    (h19 : (a*c + b^2) ≠ 0)
    (h20 : (a*c + d) ≠ 0)
    (h21 : (a*c + d^2) ≠ 0)
    (h22 : (a*c - b) ≠ 0)
    (h23 : (a*c - b^2) ≠ 0)
    (h24 : (a*c - b*d) ≠ 0)
    (h25 : (b) ≠ 0)
    (h26 : (b + 1) ≠ 0)
    (h27 : (b + c) ≠ 0)
    (h28 : (b + c^2) ≠ 0)
    (h29 : (b + c*d) ≠ 0)
    (h30 : (b + d^2) ≠ 0)
    (h31 : (b - c) ≠ 0)
    (h32 : (b - c*d) ≠ 0)
    (h33 : (b - d) ≠ 0)
    (h34 : (c) ≠ 0)
    (h35 : (c + 1) ≠ 0)
    (h36 : (c + d) ≠ 0)
    (h37 : (c - d) ≠ 0)
    (h38 : (d) ≠ 0)
    (h39 : (d + 1) ≠ 0) : False := by
  exact (show (-a^2*b^3 - a^2*b^2 + a^2*b*c^2*d^2 + a^2*c^2*d^2) ≠ 0 from (by rw [show (-a^2*b^3 - a^2*b^2 + a^2*b*c^2*d^2 + a^2*c^2*d^2) = (-1:ℂ)*(a)^2*(b - c*d)^1*(b + 1)^1*(b + c*d)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 h8)) (pow_ne_zero 1 h32)) (pow_ne_zero 1 h26)) (pow_ne_zero 1 h29)))) h1
#print axioms reduced_0011021200_1
theorem reduced_0011021202_1 (a b c : ℂ)
    (h1 : (2*a^2*b*c - a^2*c^4 - a^2*c^2 - 2*a*b^2 + 2*a*c^4 + b^2*c^2 + b^2 - 2*b*c^3) = 0)
    (h2 : (-a*b^2*c + 2*a*b^2 + a*b*c^2 - a*b*c - a*c^2 + b^3 + b^2*c - b^2 - 2*b*c^2 + b*c) = 0)
    (h3 : (a*b^2*c + 2*a*b^2 - a*b*c^2 - a*b*c - a*c^2 - b^3 - b^2*c - b^2 + 2*b*c^2 + b*c) = 0)
    (h4 : (-a*b*c^2 + a*b*c + 2*a*b - a*c^3 - a*c^2 + b^2*c + b^2 - 2*b*c^3 - b*c^2 + b*c) = 0)
    (h5 : (-a*b*c^2 - a*b*c + 2*a*b - a*c^3 + a*c^2 + b^2*c - b^2 + 2*b*c^3 - b*c^2 - b*c) = 0)
    (h6 : (a*(a*(b*(b*c^2 - 2*c^5) + c^8) + b*(b*(b*c*(4*c^2 - 2) - 4*c^4) + c^5*(4 - 2*c^2))) + b^2*(b*(b - 2*c^3) + c^6)) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + b) ≠ 0)
    (h9 : (a + b*c) ≠ 0)
    (h10 : (a + c) ≠ 0)
    (h11 : (a - 1) ≠ 0)
    (h12 : (a - b) ≠ 0)
    (h13 : (a - c) ≠ 0)
    (h14 : (a - c^2) ≠ 0)
    (h15 : (a*c + b) ≠ 0)
    (h16 : (a*c - b) ≠ 0)
    (h17 : (b) ≠ 0)
    (h18 : (b + 1) ≠ 0)
    (h19 : (b + c) ≠ 0)
    (h20 : (b + c^2) ≠ 0)
    (h21 : (b - 1) ≠ 0)
    (h22 : (b - c) ≠ 0)
    (h23 : (b - c^2) ≠ 0)
    (h24 : (b - c^3) ≠ 0)
    (h25 : (c) ≠ 0)
    (h26 : (c + 1) ≠ 0)
    (h27 : (c - 1) ≠ 0) : False := by
  have h28 : (2*a*b - a*c^3 - a*c - b*c^2 - b + 2*c^3) = 0 := by
    by_contra hn
    exact (show (2*a^2*b*c - a^2*c^4 - a^2*c^2 - 2*a*b^2 + 2*a*c^4 + b^2*c^2 + b^2 - 2*b*c^3) ≠ 0 from (by rw [show (2*a^2*b*c - a^2*c^4 - a^2*c^2 - 2*a*b^2 + 2*a*c^4 + b^2*c^2 + b^2 - 2*b*c^3) = (1:ℂ)*(a*c - b)^1*(2*a*b - a*c^3 - a*c - b*c^2 - b + 2*c^3)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h16)) (pow_ne_zero 1 hn)))) h1
  have h29 : (a*b*c - 2*a*b - a*c - b^2 - 2*b*c + b) = 0 := by
    by_contra hn
    exact (show (-a*b^2*c + 2*a*b^2 + a*b*c^2 - a*b*c - a*c^2 + b^3 + b^2*c - b^2 - 2*b*c^2 + b*c) ≠ 0 from (by rw [show (-a*b^2*c + 2*a*b^2 + a*b*c^2 - a*b*c - a*c^2 + b^3 + b^2*c - b^2 - 2*b*c^2 + b*c) = (-1:ℂ)*(b - c)^1*(a*b*c - 2*a*b - a*c - b^2 - 2*b*c + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h22)) (pow_ne_zero 1 hn)))) h2
  have h30 : (a*b*c + 2*a*b + a*c - b^2 - 2*b*c - b) = 0 := by
    by_contra hn
    exact (show (a*b^2*c + 2*a*b^2 - a*b*c^2 - a*b*c - a*c^2 - b^3 - b^2*c - b^2 + 2*b*c^2 + b*c) ≠ 0 from (by rw [show (a*b^2*c + 2*a*b^2 - a*b*c^2 - a*b*c - a*c^2 - b^3 - b^2*c - b^2 + 2*b*c^2 + b*c) = (1:ℂ)*(b - c)^1*(a*b*c + 2*a*b + a*c - b^2 - 2*b*c - b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h22)) (pow_ne_zero 1 hn)))) h3
  have h31 : (a*b*c - 2*a*b + a*c^2 - b^2 + 2*b*c^2 - b*c) = 0 := by
    by_contra hn
    exact (show (-a*b*c^2 + a*b*c + 2*a*b - a*c^3 - a*c^2 + b^2*c + b^2 - 2*b*c^3 - b*c^2 + b*c) ≠ 0 from (by rw [show (-a*b*c^2 + a*b*c + 2*a*b - a*c^3 - a*c^2 + b^2*c + b^2 - 2*b*c^3 - b*c^2 + b*c) = (-1:ℂ)*(c + 1)^1*(a*b*c - 2*a*b + a*c^2 - b^2 + 2*b*c^2 - b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h26)) (pow_ne_zero 1 hn)))) h4
  have h32 : (a*b*c + 2*a*b + a*c^2 - b^2 - 2*b*c^2 - b*c) = 0 := by
    by_contra hn
    exact (show (-a*b*c^2 - a*b*c + 2*a*b - a*c^3 + a*c^2 + b^2*c - b^2 + 2*b*c^3 - b*c^2 - b*c) ≠ 0 from (by rw [show (-a*b*c^2 - a*b*c + 2*a*b - a*c^3 + a*c^2 + b^2*c - b^2 + 2*b*c^3 - b*c^2 - b*c) = (-1:ℂ)*(c - 1)^1*(a*b*c + 2*a*b + a*c^2 - b^2 - 2*b*c^2 - b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h27)) (pow_ne_zero 1 hn)))) h5
  by_cases h33 : (b*c - 2*b - c) = 0
  ·
    have h34 : (-b^2 - 2*b*c + b) = 0 := by linear_combination h29-a*h33
    have h35 : (b + 2*c - 1) = 0 := by
      by_contra hn
      exact (show (-b^2 - 2*b*c + b) ≠ 0 from (by rw [show (-b^2 - 2*b*c + b) = (-1:ℂ)*(b)^1*(b + 2*c - 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h17)) (pow_ne_zero 1 hn)))) h34
    by_cases h36 : (2 : ℂ) = 0
    ·
      have h37 : (b - 1) = 0 := by linear_combination h35-c*h36
      exact (show (2 : ℂ) ≠ 0 from (by rw [show (2 : ℂ) = (2:ℂ) by ring]; exact (by norm_num : (2:ℂ) ≠ 0))) h36
    ·
      have h38 : (a*b^3 - 3*a*b^2 + 23*a*b - 5*a - 4*b^3 + 10*b^2 - 16*b + 2) = 0 := by
        linear_combination (2 : ℂ)^3*h28-(-a*b^2 + 2*a*b*c + 2*a*b - 4*a*c^2 - 2*a*c - 5*a + 4*b^2 - 8*b*c - 6*b + 8*c^2 + 4*c + 2)*h35
      have h39 : (-a*b^2 + 4*a*b + a - 4*b) = 0 := by
        linear_combination (2 : ℂ)^1*h30-(a*b + a - 2*b)*h35
      have h40 : (-a*b^2 - 8*a*b + a + 2*b^3 - 6*b^2) = 0 := by
        linear_combination (2 : ℂ)^2*h31-(a*b + 2*a*c + a - 2*b^2 + 4*b*c)*h35
      have h41 : (-a*b^2 + 8*a*b + a - 2*b^3 + 2*b^2 - 4*b) = 0 := by
        linear_combination (2 : ℂ)^2*h32-(a*b + 2*a*c + a + 2*b^2 - 4*b*c - 4*b)*h35
      have h42 : (a*(a*(b*(b*(b*(b*(b*(b*(b*(b - 8) + 44) - 136) + 294) - 344) + 172) - 24) + 1) + b*(b*(b*(b*(b*(b*(b*(4*b - 28) - 140) + 660) - 692) + 364) - 196) + 28)) + b^2*(b*(b*(b*(b*(b*(4*b - 24) + 124) - 272) + 508) - 88) + 4)) = 0 := by
        linear_combination (2 : ℂ)^8*h6-(a*(a*(b*(b*(b*(b*(b*(b*(-b + 2*c + 7) + c*(-4*c - 12) - 37) + c*(c*(8*c + 20) + 62) + 99) + c*(c*(c*(-16*c - 32) - 104) - 136) - 195) + c*(c*(c*(c*(32*c + 48) + 176) + 168) + 254) + 149) + c*(c*(c*(c*(c*(-64*c - 64) - 304) - 160) - 84) - 44) - 23) + c*(c*(c*(c*(c*(c*(128*c + 64) + 32) + 16) + 8) + 4) + 2) + 1) + b*(b*(b*(b*(b*(b*(-4*b + 8*c + 24) + c*(-16*c - 40) + 164) + c*(c*(32*c + 64) - 368) - 496) + c*(c*(c*(-64*c - 96) + 800) + 624) + 196) + c*(c*(c*(c*(128*c + 128) - 672) - 448) - 280) - 168) + c*(c*(c*(c*(c*(-256*c - 128) + 448) + 224) + 112) + 56) + 28)) + b^2*(b*(b*(b*(b*(-4*b + 8*c + 20) + c*(-16*c - 32) - 104) + c*(c*(32*c + 48) + 176) + 168) + c*(c*(c*(-64*c - 64) - 304) - 160) - 84) + c*(c*(c*(c*(128*c + 64) + 32) + 16) + 8) + 4))*h35
      have h43 : (-b^2 - 2*b - 1) = 0 := by
        linear_combination (2 : ℂ)^1*h33-(b - 1)*h35
      have h44 : (a) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h7
        linear_combination (0 : ℂ)*h35+he
      have h45 : (a + b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h8
        linear_combination (0 : ℂ)*h35+he
      have h46 : (2*a - b^2 + b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h9
        linear_combination (b)*h35+he
      have h47 : (2*a - b + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h10
        linear_combination (1 : ℂ)*h35+he
      have h48 : (a - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h11
        linear_combination (0 : ℂ)*h35+he
      have h49 : (a - b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h12
        linear_combination (0 : ℂ)*h35+he
      have h50 : (2*a + b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h13
        linear_combination (-1 : ℂ)*h35+he
      have h51 : (4*a - b^2 + 2*b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 2 h36) h14
        linear_combination (b - 2*c - 1)*h35+he
      have h52 : (-a*b + a + 2*b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h15
        linear_combination (a)*h35+he
      have h53 : (-a*b + a - 2*b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h16
        linear_combination (a)*h35+he
      have h54 : (b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h17
        linear_combination (0 : ℂ)*h35+he
      have h55 : (b + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h18
        linear_combination (0 : ℂ)*h35+he
      have h56 : (b + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h19
        linear_combination (1 : ℂ)*h35+he
      have h57 : (b^2 + 2*b + 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 2 h36) h20
        linear_combination (-b + 2*c + 1)*h35+he
      have h58 : (b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 0 h36) h21
        linear_combination (0 : ℂ)*h35+he
      have h59 : (3*b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h22
        linear_combination (-1 : ℂ)*h35+he
      have h60 : (-b^2 + 6*b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 2 h36) h23
        linear_combination (b - 2*c - 1)*h35+he
      have h61 : (b^3 - 3*b^2 + 11*b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 3 h36) h24
        linear_combination (-b^2 + 2*b*c + 2*b - 4*c^2 - 2*c - 1)*h35+he
      have h62 : (1 - b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h25
        linear_combination (1 : ℂ)*h35+he
      have h63 : (3 - b) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h26
        linear_combination (1 : ℂ)*h35+he
      have h64 : (-b - 1) ≠ 0 := by
        intro he
        apply mul_ne_zero (pow_ne_zero 1 h36) h27
        linear_combination (1 : ℂ)*h35+he
      have h65 : (a*b - a - 2*b) ≠ 0 := by
        intro hx; apply h52
        linear_combination (-1 : ℂ) * hx
      have h66 : (a*b - a + 2*b) ≠ 0 := by
        intro hx; apply h53
        linear_combination (-1 : ℂ) * hx
      have h67 : (b^2 - 6*b + 1) ≠ 0 := by
        intro hx; apply h60
        linear_combination (-1 : ℂ) * hx
      have h68 : (b - 3) ≠ 0 := by
        intro hx; apply h63
        linear_combination (-1 : ℂ) * hx
      have h69 : (a*b^2 - 4*a*b - a + 4*b) = 0 := by
        by_contra hn
        exact (show (-a*b^2 + 4*a*b + a - 4*b) ≠ 0 from (by rw [show (-a*b^2 + 4*a*b + a - 4*b) = (-1:ℂ)*(a*b^2 - 4*a*b - a + 4*b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h39
      have h70 : (a*b^2 + 8*a*b - a - 2*b^3 + 6*b^2) = 0 := by
        by_contra hn
        exact (show (-a*b^2 - 8*a*b + a + 2*b^3 - 6*b^2) ≠ 0 from (by rw [show (-a*b^2 - 8*a*b + a + 2*b^3 - 6*b^2) = (-1:ℂ)*(a*b^2 + 8*a*b - a - 2*b^3 + 6*b^2)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h40
      have h71 : (a*b^2 - 8*a*b - a + 2*b^3 - 2*b^2 + 4*b) = 0 := by
        by_contra hn
        exact (show (-a*b^2 + 8*a*b + a - 2*b^3 + 2*b^2 - 4*b) ≠ 0 from (by rw [show (-a*b^2 + 8*a*b + a - 2*b^3 + 2*b^2 - 4*b) = (-1:ℂ)*(a*b^2 - 8*a*b - a + 2*b^3 - 2*b^2 + 4*b)^1 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h41
      exact (show (-b^2 - 2*b - 1) ≠ 0 from (by rw [show (-b^2 - 2*b - 1) = (-1:ℂ)*(b + 1)^2 by ring]; exact (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 h55)))) h43
  ·
    have h72 : (2*b^3 - 2*b^2*c^3 + 2*b^2*c^2 + 2*b^2*c - 2*b*c^3 - 2*b*c^2 + 2*b*c - 2*c^4) = 0 := by
      linear_combination (b*c - 2*b - c)^1*h28-(2*b - c^3 - c)*h29
    have h73 : (4*b^3 + 8*b^2*c + 4*b*c^2) = 0 := by
      linear_combination (b*c - 2*b - c)^1*h30-(b*c + 2*b + c)*h29
    have h74 : (2*b^2*c^3 - 2*b^2*c^2 - 2*b^2*c + 2*b^2) = 0 := by
      linear_combination (b*c - 2*b - c)^1*h31-(b*c - 2*b + c^2)*h29
    have h75 : (4*b^3 - 2*b^2*c^3 + 6*b^2*c^2 + 6*b^2*c - 2*b^2 + 4*b*c^3) = 0 := by
      linear_combination (b*c - 2*b - c)^1*h32-(b*c + 2*b + c^2)*h29
    have h76 : (b^2*(b*(b*(b*(b*(c^3*(4*c - 8) + 4) + c^2*(8 - 8*c^2)) + c^4*(c*(16 - 8*c) - 8)) + c^6*(8*c^2 - 8)) + c^6*(c*(4*c^3 - 8) + 4))) = 0 := by
      linear_combination (b*c - 2*b - c)^2*h6-(a*(b*(b*(b*c^2*(c - 2) + c^3*(c^2*(4 - 2*c) - 1)) + c^6*(c^2*(c - 2) + 2)) - c^9) + b*(b*(b*(b*c*(c*(c*(4*c - 8) - 1) + 4) + c^2*(c*(c*(4 - 6*c) + 2) + 1)) + c^5*(c^2*(4 - c) - 2)) + c^6*(c^2*(2*c + 1) - 4)))*h29
    have h77 : (b^2 + 2*b*c - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h7
      linear_combination (1 : ℂ)*h29+he
    have h78 : (b^2*c - b^2 + b*c - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h8
      linear_combination (1 : ℂ)*h29+he
    have h79 : (b^2*c^2 - 2*b^2*c + b^2 - b*c^2 + 2*b*c - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h9
      linear_combination (1 : ℂ)*h29+he
    have h80 : (b^2 + b*c^2 - b - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h10
      linear_combination (1 : ℂ)*h29+he
    have h81 : (b^2 + b*c + b + c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h11
      linear_combination (1 : ℂ)*h29+he
    have h82 : (-b^2*c + 3*b^2 + 3*b*c - b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h12
      linear_combination (1 : ℂ)*h29+he
    have h83 : (b^2 - b*c^2 + 4*b*c - b + c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h13
      linear_combination (1 : ℂ)*h29+he
    have h84 : (b^2 - b*c^3 + 2*b*c^2 + 2*b*c - b + c^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h14
      linear_combination (1 : ℂ)*h29+he
    have h85 : (2*b^2*c - 2*b^2 + 2*b*c^2 - 2*b*c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h15
      linear_combination (c)*h29+he
    have h86 : (2*b^2 + 2*b*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h33) h16
      linear_combination (c)*h29+he
    have h87 : (b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h17
      linear_combination (0 : ℂ)*h29+he
    have h88 : (b + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h18
      linear_combination (0 : ℂ)*h29+he
    have h89 : (b + c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h19
      linear_combination (0 : ℂ)*h29+he
    have h90 : (b + c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h20
      linear_combination (0 : ℂ)*h29+he
    have h91 : (b - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h21
      linear_combination (0 : ℂ)*h29+he
    have h92 : (b - c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h22
      linear_combination (0 : ℂ)*h29+he
    have h93 : (b - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h23
      linear_combination (0 : ℂ)*h29+he
    have h94 : (b - c^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h24
      linear_combination (0 : ℂ)*h29+he
    have h95 : (c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h25
      linear_combination (0 : ℂ)*h29+he
    have h96 : (c + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h26
      linear_combination (0 : ℂ)*h29+he
    have h97 : (c - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h33) h27
      linear_combination (0 : ℂ)*h29+he
    have h98 : (b) ≠ 0 := by
      intro hx; apply h77
      linear_combination (b + 2*c - 1) * hx
    have h99 : (b + 2*c - 1) ≠ 0 := by
      intro hx; apply h77
      linear_combination (b) * hx
    have h100 : (c - 1) ≠ 0 := by
      intro hx; apply h78
      linear_combination (b^2 + b) * hx
    have h101 : (b + 1) ≠ 0 := by
      intro hx; apply h78
      linear_combination (b*c - b) * hx
    have h102 : (b - 1) ≠ 0 := by
      intro hx; apply h79
      linear_combination (b*c^2 - 2*b*c + b) * hx
    have h103 : (b + c^2) ≠ 0 := by
      intro hx; apply h80
      linear_combination (b - 1) * hx
    have h104 : (b + c) ≠ 0 := by
      intro hx; apply h81
      linear_combination (b + 1) * hx
    have h105 : (b*c - 3*b - 3*c + 1) ≠ 0 := by
      intro hx; apply h82
      linear_combination (-b) * hx
    have h106 : (b^3 - b^2*c^3 + b^2*c^2 + b^2*c - b*c^3 - b*c^2 + b*c - c^4) = 0 := by
      by_contra hn
      exact (show (2*b^3 - 2*b^2*c^3 + 2*b^2*c^2 + 2*b^2*c - 2*b*c^3 - 2*b*c^2 + 2*b*c - 2*c^4) ≠ 0 from (by rw [show (2*b^3 - 2*b^2*c^3 + 2*b^2*c^2 + 2*b^2*c - 2*b*c^3 - 2*b*c^2 + 2*b*c - 2*c^4) = (2:ℂ)*(b^3 - b^2*c^3 + b^2*c^2 + b^2*c - b*c^3 - b*c^2 + b*c - c^4)^1 by ring]; exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 1 hn)))) h72
    exact (show (4*b^3 + 8*b^2*c + 4*b*c^2) ≠ 0 from (by rw [show (4*b^3 + 8*b^2*c + 4*b*c^2) = (4:ℂ)*(b)^1*(b + c)^2 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero 1 h98)) (pow_ne_zero 2 h104)))) h73
#print axioms reduced_0011021202_1
theorem reduced_0011021212_1 (a b : ℂ)
    (h1 : (-a^4*b^4 - 2*a^3*b^2 - 2*a^2*b^5 - a^2*b^4 + a^2*b^2 + 2*a^2*b + 2*a*b^4 + b^2) = 0)
    (h2 : (-a^4*b^3 - a^4*b^2 - a^3*b^3 - a^3 + a^2*b^4 + a^2*b + a*b^2 + a*b) = 0)
    (h3 : (b*(a*b + 1)*(a^3*b - a^2*b - 2*a^2 + 2*a*b^2 + a*b - b)) = 0)
    (h4 : (a*b*(a - 1)*(a^2*b^2 + a^2 + 2*a*b^2 - 2*a*b - b^3 - b)) = 0)
    (h5 : (-a^5*b^2 + a^5 + a*b^4 - a*b^2) = 0)
    (h6 : (a) ≠ 0)
    (h7 : (a + 1) ≠ 0)
    (h8 : (a + b) ≠ 0)
    (h9 : (a + b^2) ≠ 0)
    (h10 : (a - 1) ≠ 0)
    (h11 : (a - b) ≠ 0)
    (h12 : (a - b^2) ≠ 0)
    (h13 : (a^2 + 1) ≠ 0)
    (h14 : (a^2 + b) ≠ 0)
    (h15 : (a^2 - b) ≠ 0)
    (h16 : (a*b + 1) ≠ 0)
    (h17 : (a*b - 1) ≠ 0)
    (h18 : (a*b^2 + 1) ≠ 0)
    (h19 : (b) ≠ 0)
    (h20 : (b + 1) ≠ 0)
    (h21 : (b - 1) ≠ 0)
    (h22 : (b^2 + 1) ≠ 0) : False := by
  have h23 : (a^3*b^2 + a^2*b + 2*a^2 + 2*a*b^3 + a*b^2 + b) = 0 := by
    by_contra hn
    exact (show (-a^4*b^4 - 2*a^3*b^2 - 2*a^2*b^5 - a^2*b^4 + a^2*b^2 + 2*a^2*b + 2*a*b^4 + b^2) ≠ 0 from (by rw [show (-a^4*b^4 - 2*a^3*b^2 - 2*a^2*b^5 - a^2*b^4 + a^2*b^2 + 2*a^2*b + 2*a*b^4 + b^2) = (-1:ℂ)*(b)^1*(a*b - 1)^1*(a^3*b^2 + a^2*b + 2*a^2 + 2*a*b^3 + a*b^2 + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h19)) (pow_ne_zero 1 h17)) (pow_ne_zero 1 hn)))) h1
  have h24 : (a^3*b^2 + a^2*b^2 - a^2*b + a^2 - a*b^3 + a*b^2 - a*b - b) = 0 := by
    by_contra hn
    exact (show (-a^4*b^3 - a^4*b^2 - a^3*b^3 - a^3 + a^2*b^4 + a^2*b + a*b^2 + a*b) ≠ 0 from (by rw [show (-a^4*b^3 - a^4*b^2 - a^3*b^3 - a^3 + a^2*b^4 + a^2*b + a*b^2 + a*b) = (-1:ℂ)*(b + 1)^1*(a)^1*(a^3*b^2 + a^2*b^2 - a^2*b + a^2 - a*b^3 + a*b^2 - a*b - b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h20)) (pow_ne_zero 1 h6)) (pow_ne_zero 1 hn)))) h2
  have h25 : (a^3*b - a^2*b - 2*a^2 + 2*a*b^2 + a*b - b) = 0 := by
    by_contra hn
    exact (show (b*(a*b + 1)*(a^3*b - a^2*b - 2*a^2 + 2*a*b^2 + a*b - b)) ≠ 0 from (by rw [show (b*(a*b + 1)*(a^3*b - a^2*b - 2*a^2 + 2*a*b^2 + a*b - b)) = (1:ℂ)*(b)^1*(a*b + 1)^1*(a^3*b - a^2*b - 2*a^2 + 2*a*b^2 + a*b - b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h19)) (pow_ne_zero 1 h16)) (pow_ne_zero 1 hn)))) h3
  have h26 : (a^2*b^2 + a^2 + 2*a*b^2 - 2*a*b - b^3 - b) = 0 := by
    by_contra hn
    exact (show (a*b*(a - 1)*(a^2*b^2 + a^2 + 2*a*b^2 - 2*a*b - b^3 - b)) ≠ 0 from (by rw [show (a*b*(a - 1)*(a^2*b^2 + a^2 + 2*a*b^2 - 2*a*b - b^3 - b)) = (1:ℂ)*(a)^1*(b)^1*(a - 1)^1*(a^2*b^2 + a^2 + 2*a*b^2 - 2*a*b - b^3 - b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h6)) (pow_ne_zero 1 h19)) (pow_ne_zero 1 h10)) (pow_ne_zero 1 hn)))) h4
  exact (show (-a^5*b^2 + a^5 + a*b^4 - a*b^2) ≠ 0 from (by rw [show (-a^5*b^2 + a^5 + a*b^4 - a*b^2) = (-1:ℂ)*(b - 1)^1*(b + 1)^1*(a)^1*(a^2 - b)^1*(a^2 + b)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h21)) (pow_ne_zero 1 h20)) (pow_ne_zero 1 h6)) (pow_ne_zero 1 h15)) (pow_ne_zero 1 h14)))) h5
#print axioms reduced_0011021212_1
theorem reduced_0011021212_3 (a b : ℂ)
    (h1 : (-a^4*b^4 + a^2*b^4 + a^2*b^2 - b^2) = 0)
    (h2 : (a^4*b^3 - a^4*b^2 + a^3*b^3 - a^3 + a^2*b^4 - a^2*b + a*b^2 - a*b) = 0)
    (h3 : (b*(a*b - 1)*(a^3*b + a^2*b + 2*a^2 + 2*a*b^2 + a*b + b)) = 0)
    (h4 : (a*b*(a + 1)*(a^2*b^2 + a^2 - 2*a*b^2 - 2*a*b + b^3 + b)) = 0)
    (h5 : (-a^5*b^2 - a^5 - 2*a^4*b^2 + 2*a^4*b - 2*a^2*b^3 + 2*a^2*b^2 + a*b^4 + a*b^2) = 0)
    (h6 : (a) ≠ 0)
    (h7 : (a + 1) ≠ 0)
    (h8 : (a + b) ≠ 0)
    (h9 : (a + b^2) ≠ 0)
    (h10 : (a - 1) ≠ 0)
    (h11 : (a - b) ≠ 0)
    (h12 : (a - b^2) ≠ 0)
    (h13 : (a^2 + 1) ≠ 0)
    (h14 : (a^2 + b) ≠ 0)
    (h15 : (a^2 - b) ≠ 0)
    (h16 : (a*b + 1) ≠ 0)
    (h17 : (a*b - 1) ≠ 0)
    (h18 : (a*b^2 + 1) ≠ 0)
    (h19 : (a*b^2 - 1) ≠ 0)
    (h20 : (b) ≠ 0)
    (h21 : (b + 1) ≠ 0)
    (h22 : (b - 1) ≠ 0)
    (h23 : (b^2 + 1) ≠ 0) : False := by
  exact (show (-a^4*b^4 + a^2*b^4 + a^2*b^2 - b^2) ≠ 0 from (by rw [show (-a^4*b^4 + a^2*b^4 + a^2*b^2 - b^2) = (-1:ℂ)*(b)^2*(a - 1)^1*(a + 1)^1*(a*b - 1)^1*(a*b + 1)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 h20)) (pow_ne_zero 1 h10)) (pow_ne_zero 1 h7)) (pow_ne_zero 1 h17)) (pow_ne_zero 1 h16)))) h1
#print axioms reduced_0011021212_3
theorem reduced_0011021220_0 (a b c : ℂ)
    (h1 : (-a^6 + 2*a^5*b*c - a^4*b^2*c^2 + a^2*b^2*c^2 - 2*a*b^3*c^3 + b^4*c^4) = 0)
    (h2 : (-(a - b)*(a - b*c)*(a^2 - b^2*c)*(b + 1)) = 0)
    (h3 : (-a^2*b^2*c + a^2*c + a*b^3*c^2 + a*b^3*c - a*b*c^2 - a*b*c - b^4*c^2 + b^2*c^2) = 0)
    (h4 : (b*c*(a - b)*(a + c)*(a - b*c)*(a^2 - b^2*c)) = 0)
    (h5 : (a^5 - a^4*b*c - a^3*b^2*c - a^3*c^2 + a^2*b^3*c^2 + a^2*b*c^3 + a*b^2*c^3 - b^3*c^4) = 0)
    (h6 : (-a^6*b^3*c + a^6*b*c + a^2*b^7*c^3 - a^2*b^5*c^3) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + b*c) ≠ 0)
    (h9 : (a + c) ≠ 0)
    (h10 : (a - 1) ≠ 0)
    (h11 : (a - b) ≠ 0)
    (h12 : (a - b^2) ≠ 0)
    (h13 : (a - b^2*c) ≠ 0)
    (h14 : (a - b*c) ≠ 0)
    (h15 : (a - c) ≠ 0)
    (h16 : (a^2 + b^2*c) ≠ 0)
    (h17 : (a^2 + b*c) ≠ 0)
    (h18 : (a^2 - b^2*c) ≠ 0)
    (h19 : (a^2 - b^3*c) ≠ 0)
    (h20 : (a^2 - b*c) ≠ 0)
    (h21 : (a^2 - b*c^2) ≠ 0)
    (h22 : (a^3 - b^2*c^2) ≠ 0)
    (h23 : (b) ≠ 0)
    (h24 : (b + 1) ≠ 0)
    (h25 : (b - 1) ≠ 0)
    (h26 : (b - c) ≠ 0)
    (h27 : (c) ≠ 0) : False := by
  exact (show (-a^6 + 2*a^5*b*c - a^4*b^2*c^2 + a^2*b^2*c^2 - 2*a*b^3*c^3 + b^4*c^4) ≠ 0 from (by rw [show (-a^6 + 2*a^5*b*c - a^4*b^2*c^2 + a^2*b^2*c^2 - 2*a*b^3*c^3 + b^4*c^4) = (-1:ℂ)*(a - b*c)^2*(a^2 - b*c)^1*(a^2 + b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 2 h14)) (pow_ne_zero 1 h20)) (pow_ne_zero 1 h17)))) h1
#print axioms reduced_0011021220_0
theorem reduced_0011021220_1 (a b c : ℂ)
    (h1 : (a^6 - a^4*b^2*c^2 - a^2*b^2*c^2 + b^4*c^4) = 0)
    (h2 : (-(a + b)*(a - b*c)*(a^2 + b^2*c)*(b + 1)) = 0)
    (h3 : (a^2*b^2*c - a^2*c + a*b^3*c^2 + a*b^3*c - a*b*c^2 - a*b*c + b^4*c^2 - b^2*c^2) = 0)
    (h4 : (-b*c*(a + b)*(a - c)*(a - b*c)*(a^2 + b^2*c)) = 0)
    (h5 : (-a^5 - a^4*b*c - a^3*b^2*c + a^3*c^2 - a^2*b^3*c^2 + a^2*b*c^3 + a*b^2*c^3 + b^3*c^4) = 0)
    (h6 : (a^6*b^3*c - a^6*b*c - a^2*b^7*c^3 + a^2*b^5*c^3) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + 1) ≠ 0)
    (h9 : (a + b) ≠ 0)
    (h10 : (a + b^2) ≠ 0)
    (h11 : (a + b*c) ≠ 0)
    (h12 : (a + c) ≠ 0)
    (h13 : (a - 1) ≠ 0)
    (h14 : (a - b^2) ≠ 0)
    (h15 : (a - b^2*c) ≠ 0)
    (h16 : (a - b*c) ≠ 0)
    (h17 : (a - c) ≠ 0)
    (h18 : (a^2 + b^2*c) ≠ 0)
    (h19 : (a^2 + b^3*c) ≠ 0)
    (h20 : (a^2 + b*c) ≠ 0)
    (h21 : (a^2 + b*c^2) ≠ 0)
    (h22 : (a^2 - b^2*c) ≠ 0)
    (h23 : (a^2 - b*c) ≠ 0)
    (h24 : (a^3 + b^2*c^2) ≠ 0)
    (h25 : (a^3 - b^2*c^2) ≠ 0)
    (h26 : (b) ≠ 0)
    (h27 : (b + 1) ≠ 0)
    (h28 : (b - 1) ≠ 0)
    (h29 : (b - c) ≠ 0)
    (h30 : (c) ≠ 0) : False := by
  exact (show (a^6 - a^4*b^2*c^2 - a^2*b^2*c^2 + b^4*c^4) ≠ 0 from (by rw [show (a^6 - a^4*b^2*c^2 - a^2*b^2*c^2 + b^4*c^4) = (1:ℂ)*(a - b*c)^1*(a + b*c)^1*(a^2 - b*c)^1*(a^2 + b*c)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h16)) (pow_ne_zero 1 h11)) (pow_ne_zero 1 h23)) (pow_ne_zero 1 h20)))) h1
#print axioms reduced_0011021220_1
theorem reduced_0011122010_1 (a b c : ℂ)
    (h1 : (-a^2*b*c + a^2*c^2 + a*b^3 + a*b^2*c + 2*a*b^2 - 2*a*b*c^2 - a*b*c - a*c^2 - b^3 + b^2*c) = 0)
    (h2 : (a^3*c^2 - a^2*b^2 - a*c^2 + b^2) = 0)
    (h3 : (-a*b^2 + a*b*c^2 + a*b*c + a*c^3 + 2*a*c^2 + 2*b^2*c + b^2 + b*c^2 + b*c - c^3) = 0)
    (h4 : (-a*b^2 - a*b*c^2 + a*b*c - a*c^3 + 2*a*c^2 - 2*b^2*c + b^2 - b*c^2 + b*c + c^3) = 0)
    (h5 : (a^2*b*c - a^2*c^2 + a*b^3 + a*b^2*c - 2*a*b^2 - 2*a*b*c^2 + a*b*c + a*c^2 - b^3 + b^2*c) = 0)
    (h6 : (a*(a*b*(b*(-b*c - 2*c^3) - c^5) + b*(b*(b*c*(2 - 4*c^2) - 4*c^3) + c^3*(2*c^2 - 4))) + b*(b*(-b*c - 2*c^3) - c^5)) = 0)
    (h7 : (a) ≠ 0)
    (h8 : (a + 1) ≠ 0)
    (h9 : (a + b) ≠ 0)
    (h10 : (a + c) ≠ 0)
    (h11 : (a - 1) ≠ 0)
    (h12 : (a - b) ≠ 0)
    (h13 : (a - c) ≠ 0)
    (h14 : (a*c + b) ≠ 0)
    (h15 : (a*c + b^2) ≠ 0)
    (h16 : (a*c - b) ≠ 0)
    (h17 : (a*c - b^2) ≠ 0)
    (h18 : (a*c^2 + b^2) ≠ 0)
    (h19 : (b) ≠ 0)
    (h20 : (b + 1) ≠ 0)
    (h21 : (b + c) ≠ 0)
    (h22 : (b + c^2) ≠ 0)
    (h23 : (b - 1) ≠ 0)
    (h24 : (b - c) ≠ 0)
    (h25 : (b - c^2) ≠ 0)
    (h26 : (c) ≠ 0)
    (h27 : (c + 1) ≠ 0)
    (h28 : (c - 1) ≠ 0) : False := by
  have h29 : (a^2*c - a*b^2 - 2*a*b*c - 2*a*b - a*c + b^2) = 0 := by
    by_contra hn
    exact (show (-a^2*b*c + a^2*c^2 + a*b^3 + a*b^2*c + 2*a*b^2 - 2*a*b*c^2 - a*b*c - a*c^2 - b^3 + b^2*c) ≠ 0 from (by rw [show (-a^2*b*c + a^2*c^2 + a*b^3 + a*b^2*c + 2*a*b^2 - 2*a*b*c^2 - a*b*c - a*c^2 - b^3 + b^2*c) = (-1:ℂ)*(b - c)^1*(a^2*c - a*b^2 - 2*a*b*c - 2*a*b - a*c + b^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h24)) (pow_ne_zero 1 hn)))) h1
  have h30 : (a*c^2 - b^2) = 0 := by
    by_contra hn
    exact (show (a^3*c^2 - a^2*b^2 - a*c^2 + b^2) ≠ 0 from (by rw [show (a^3*c^2 - a^2*b^2 - a*c^2 + b^2) = (1:ℂ)*(a - 1)^1*(a + 1)^1*(a*c^2 - b^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h11)) (pow_ne_zero 1 h8)) (pow_ne_zero 1 hn)))) h2
  have h31 : (a*b - a*c^2 - 2*a*c - 2*b*c - b + c^2) = 0 := by
    by_contra hn
    exact (show (-a*b^2 + a*b*c^2 + a*b*c + a*c^3 + 2*a*c^2 + 2*b^2*c + b^2 + b*c^2 + b*c - c^3) ≠ 0 from (by rw [show (-a*b^2 + a*b*c^2 + a*b*c + a*c^3 + 2*a*c^2 + 2*b^2*c + b^2 + b*c^2 + b*c - c^3) = (-1:ℂ)*(b + c)^1*(a*b - a*c^2 - 2*a*c - 2*b*c - b + c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h21)) (pow_ne_zero 1 hn)))) h3
  have h32 : (a*b + a*c^2 - 2*a*c + 2*b*c - b - c^2) = 0 := by
    by_contra hn
    exact (show (-a*b^2 - a*b*c^2 + a*b*c - a*c^3 + 2*a*c^2 - 2*b^2*c + b^2 - b*c^2 + b*c + c^3) ≠ 0 from (by rw [show (-a*b^2 - a*b*c^2 + a*b*c - a*c^3 + 2*a*c^2 - 2*b^2*c + b^2 - b*c^2 + b*c + c^3) = (-1:ℂ)*(b + c)^1*(a*b + a*c^2 - 2*a*c + 2*b*c - b - c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h21)) (pow_ne_zero 1 hn)))) h4
  have h33 : (a^2*c + a*b^2 + 2*a*b*c - 2*a*b - a*c - b^2) = 0 := by
    by_contra hn
    exact (show (a^2*b*c - a^2*c^2 + a*b^3 + a*b^2*c - 2*a*b^2 - 2*a*b*c^2 + a*b*c + a*c^2 - b^3 + b^2*c) ≠ 0 from (by rw [show (a^2*b*c - a^2*c^2 + a*b^3 + a*b^2*c - 2*a*b^2 - 2*a*b*c^2 + a*b*c + a*c^2 - b^3 + b^2*c) = (1:ℂ)*(b - c)^1*(a^2*c + a*b^2 + 2*a*b*c - 2*a*b - a*c - b^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h24)) (pow_ne_zero 1 hn)))) h5
  have h34 : (a*(a*(b*(b + 2*c^2) + c^4) + b*(b*(4*c^2 - 2) + 4*c^2) + c^2*(4 - 2*c^2)) + b*(b + 2*c^2) + c^4) = 0 := by
    by_contra hn
    exact (show (a*(a*b*(b*(-b*c - 2*c^3) - c^5) + b*(b*(b*c*(2 - 4*c^2) - 4*c^3) + c^3*(2*c^2 - 4))) + b*(b*(-b*c - 2*c^3) - c^5)) ≠ 0 from (by rw [show (a*(a*b*(b*(-b*c - 2*c^3) - c^5) + b*(b*(b*c*(2 - 4*c^2) - 4*c^3) + c^3*(2*c^2 - 4))) + b*(b*(-b*c - 2*c^3) - c^5)) = (-1:ℂ)*(b)^1*(c)^1*(a*(a*(b*(b + 2*c^2) + c^4) + b*(b*(4*c^2 - 2) + 4*c^2) + c^2*(4 - 2*c^2)) + b*(b + 2*c^2) + c^4)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h19)) (pow_ne_zero 1 h26)) (pow_ne_zero 1 hn)))) h6
  by_cases h35 : (c^2) = 0
  ·
    have h36 : (-b^2) = 0 := by linear_combination h30-a*h35
    exact (show (c^2) ≠ 0 from (by rw [show (c^2) = (1:ℂ)*(c)^2 by ring]; exact (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 2 h26)))) h35
  ·
    have h37 : (-b^4*c^2 + b^4*c - 2*b^3*c^3 - 2*b^3*c^2 + b^2*c^4 - b^2*c^3) = 0 := by
      linear_combination (c^2)^2*h29-(a*c^3 - b^2*c^2 + b^2*c - 2*b*c^3 - 2*b*c^2 - c^3)*h30
    have h38 : (b^3 - b^2*c^2 - 2*b^2*c - 2*b*c^3 - b*c^2 + c^4) = 0 := by
      linear_combination (c^2)^1*h31-(b - c^2 - 2*c)*h30
    have h39 : (b^3 + b^2*c^2 - 2*b^2*c + 2*b*c^3 - b*c^2 - c^4) = 0 := by
      linear_combination (c^2)^1*h32-(b + c^2 - 2*c)*h30
    have h40 : (b^4*c^2 + b^4*c + 2*b^3*c^3 - 2*b^3*c^2 - b^2*c^4 - b^2*c^3) = 0 := by
      linear_combination (c^2)^2*h33-(a*c^3 + b^2*c^2 + b^2*c + 2*b*c^3 - 2*b*c^2 - c^3)*h30
    have h41 : (b*(b*(b*(b*(b*(b + 2*c^2) + c^2*(5*c^2 - 2)) + 4*c^4) + c^4*(5 - 2*c^2)) + 2*c^6) + c^8) = 0 := by
      linear_combination (c^2)^2*h34-(a*(b*(b*c^2 + 2*c^4) + c^6) + b*(b*(b*(b + 2*c^2) + c^2*(5*c^2 - 2)) + 4*c^4) + c^4*(4 - 2*c^2))*h30
    have h42 : (b^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h7
      linear_combination (1 : ℂ)*h30+he
    have h43 : (b^2 + c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h8
      linear_combination (1 : ℂ)*h30+he
    have h44 : (b^2 + b*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h9
      linear_combination (1 : ℂ)*h30+he
    have h45 : (b^2 + c^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h10
      linear_combination (1 : ℂ)*h30+he
    have h46 : (b^2 - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h11
      linear_combination (1 : ℂ)*h30+he
    have h47 : (b^2 - b*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h12
      linear_combination (1 : ℂ)*h30+he
    have h48 : (b^2 - c^3) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h13
      linear_combination (1 : ℂ)*h30+he
    have h49 : (b^2*c + b*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h14
      linear_combination (c)*h30+he
    have h50 : (b^2*c^2 + b^2*c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h15
      linear_combination (c)*h30+he
    have h51 : (b^2*c - b*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h16
      linear_combination (c)*h30+he
    have h52 : (-b^2*c^2 + b^2*c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h17
      linear_combination (c)*h30+he
    have h53 : (2*b^2*c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 1 h35) h18
      linear_combination (c^2)*h30+he
    have h54 : (b) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h19
      linear_combination (0 : ℂ)*h30+he
    have h55 : (b + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h20
      linear_combination (0 : ℂ)*h30+he
    have h56 : (b + c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h21
      linear_combination (0 : ℂ)*h30+he
    have h57 : (b + c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h22
      linear_combination (0 : ℂ)*h30+he
    have h58 : (b - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h23
      linear_combination (0 : ℂ)*h30+he
    have h59 : (b - c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h24
      linear_combination (0 : ℂ)*h30+he
    have h60 : (b - c^2) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h25
      linear_combination (0 : ℂ)*h30+he
    have h61 : (c) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h26
      linear_combination (0 : ℂ)*h30+he
    have h62 : (c + 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h27
      linear_combination (0 : ℂ)*h30+he
    have h63 : (c - 1) ≠ 0 := by
      intro he
      apply mul_ne_zero (pow_ne_zero 0 h35) h28
      linear_combination (0 : ℂ)*h30+he
    have h64 : (b) ≠ 0 := by
      intro hx; apply h42
      linear_combination (b) * hx
    have h65 : (b + c^2) ≠ 0 := by
      intro hx; apply h44
      linear_combination (b) * hx
    have h66 : (b - c) ≠ 0 := by
      intro hx; apply h46
      linear_combination (b + c) * hx
    have h67 : (b + c) ≠ 0 := by
      intro hx; apply h46
      linear_combination (b - c) * hx
    have h68 : (b - c^2) ≠ 0 := by
      intro hx; apply h47
      linear_combination (b) * hx
    have h69 : (c) ≠ 0 := by
      intro hx; apply h49
      linear_combination (b^2 + b*c) * hx
    have h70 : (c + 1) ≠ 0 := by
      intro hx; apply h50
      linear_combination (b^2*c) * hx
    have h71 : (c - 1) ≠ 0 := by
      intro hx; apply h52
      linear_combination (-b^2*c) * hx
    have h72 : (b^2*c - b^2 + 2*b*c^2 + 2*b*c - c^3 + c^2) = 0 := by
      by_contra hn
      exact (show (-b^4*c^2 + b^4*c - 2*b^3*c^3 - 2*b^3*c^2 + b^2*c^4 - b^2*c^3) ≠ 0 from (by rw [show (-b^4*c^2 + b^4*c - 2*b^3*c^3 - 2*b^3*c^2 + b^2*c^4 - b^2*c^3) = (-1:ℂ)*(c)^1*(b)^2*(b^2*c - b^2 + 2*b*c^2 + 2*b*c - c^3 + c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1:ℂ) ≠ 0) (pow_ne_zero 1 h69)) (pow_ne_zero 2 h64)) (pow_ne_zero 1 hn)))) h37
    have h73 : (b^2*c + b^2 + 2*b*c^2 - 2*b*c - c^3 - c^2) = 0 := by
      by_contra hn
      exact (show (b^4*c^2 + b^4*c + 2*b^3*c^3 - 2*b^3*c^2 - b^2*c^4 - b^2*c^3) ≠ 0 from (by rw [show (b^4*c^2 + b^4*c + 2*b^3*c^3 - 2*b^3*c^2 - b^2*c^4 - b^2*c^3) = (1:ℂ)*(c)^1*(b)^2*(b^2*c + b^2 + 2*b*c^2 - 2*b*c - c^3 - c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1:ℂ) ≠ 0) (pow_ne_zero 1 h69)) (pow_ne_zero 2 h64)) (pow_ne_zero 1 hn)))) h40
    apply (show (2*b^3 - 2*b^2*c + 2*b*c^2 - 2*c^3) ≠ 0 from (by rw [show (2*b^3 - 2*b^2*c + 2*b*c^2 - 2*c^3) = (2:ℂ)*(b - c)^1*(b^2 + c^2)^1 by ring]; exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 1 h66)) (pow_ne_zero 1 h43))))
    linear_combination (1+(-b))*h72+(1-(-b))*h73
#print axioms reduced_0011122010_1
end Erdos831.LowerFive
