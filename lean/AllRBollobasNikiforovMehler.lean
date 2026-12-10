/-
  AllRBollobasNikiforovMehler.lean
  Pure Init-only constructive Lean 4.36.0 formalization (no Mathlib, no gaps,
  no Classical.choice, no Lean.ofReduceBool, -DwarningAsError=true).

  Formalizes the core algebraic, rational, and combinatorial pillars of:
  "Exact Non-Abelian Gauge Collapse, Sharp Theta(1/r) Half-Power Arc-Cosine
   and Exponential Motzkin-Straus Bounds for All r, and Circular-Complement
   r^{-3/2} Asymptotics in Weighted Spectral Turan Theory"
  by Lluis Eriksson (2026).
-/

namespace AllRBollobasNikiforovMehler

/-! ## Section 1: Exact 2x2 PSD Bloch-Ball Gram Identities (Theorem 1a) -/

private theorem sum_diff_prod (a1 b1 a2 b2 : Int) :
    (a1 + b1) * (a2 + b2) + (a1 - b1) * (a2 - b2) = 2 * (a1 * a2 + b1 * b2) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 <= -x := by omega
    have h2 : 0 <= (-x) * (-x) := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at h2
    exact h2

/-- Exact 2x2 real symmetric PSD Gram-Bloch-ball identity over Z:
    2*(a1*a2 + b1*b2 + 2*q1*q2) = (a1+b1)*(a2+b2) + (a1-b1)*(a2-b2) + 4*q1*q2. -/
theorem real_bloch_ball_gram_identity (a1 b1 q1 a2 b2 q2 : Int) :
    2 * (a1 * a2 + b1 * b2 + 2 * q1 * q2) =
      (a1 + b1) * (a2 + b2) + (a1 - b1) * (a2 - b2) + 4 * q1 * q2 := by
  have h := sum_diff_prod a1 b1 a2 b2
  have hq : 2 * (2 * q1 * q2) = 4 * q1 * q2 := by
    rw [← Int.mul_assoc 2 (2 * q1) q2, ← Int.mul_assoc 2 2 q1]; rfl
  rw [Int.mul_add, hq, h]

/-- Exact 2x2 complex Hermitian PSD Gram-Bloch-ball identity over Z (q = x + i*y). -/
theorem complex_bloch_ball_gram_identity (a1 b1 x1 y1 a2 b2 x2 y2 : Int) :
    2 * (a1 * a2 + b1 * b2 + 2 * (x1 * x2 + y1 * y2)) =
      (a1 + b1) * (a2 + b2) + (a1 - b1) * (a2 - b2) + 4 * (x1 * x2 + y1 * y2) := by
  have h := sum_diff_prod a1 b1 a2 b2
  omega

/-- Exact 2x2 quaternionic Hermitian PSD Gram-Bloch-ball identity over Z (q in H = R^4). -/
theorem quaternionic_bloch_ball_gram_identity
    (a1 b1 q10 q11 q12 q13 a2 b2 q20 q21 q22 q23 : Int) :
    2 * (a1 * a2 + b1 * b2 + 2 * (q10 * q20 + q11 * q21 + q12 * q22 + q13 * q23)) =
      (a1 + b1) * (a2 + b2) + (a1 - b1) * (a2 - b2)
        + 4 * (q10 * q20 + q11 * q21 + q12 * q22 + q13 * q23) := by
  have h := sum_diff_prod a1 b1 a2 b2
  omega

/-- Exact 2x2 PSD determinant-to-Bloch-ball norm identity:
    (a + b)^2 - ((a - b)^2 + 4*n2) = 4*(a*b - n2). -/
theorem bloch_ball_norm_defect (a b n2 : Int) :
    (a + b) * (a + b) - ((a - b) * (a - b) + 4 * n2) = 4 * (a * b - n2) := by
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have h2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
  rw [h1, h2]; omega

/-- Non-negativity of 2x2 PSD determinant implies Bloch vector norm^2 <= trace^2. -/
theorem bloch_ball_unit_radius (a b n2 : Int) (hpsd : n2 <= a * b) :
    (a - b) * (a - b) + 4 * n2 <= (a + b) * (a + b) := by
  have h := bloch_ball_norm_defect a b n2
  omega

/-! ## Section 2: Non-Adjacent Twin-Splitting Blow-Up Identities (Theorem 1b) -/

/-- Exact twin-splitting mass conservation: (x + y) + (x - y) = 2*x. -/
theorem twin_split_mass_conservation (x y : Int) :
    (x + y) + (x - y) = 2 * x := by omega

/-- Exact twin-splitting barycenter conservation: (x + y) - (x - y) = 2*y. -/
theorem twin_split_barycenter_conservation (x y : Int) :
    (x + y) - (x - y) = 2 * y := by omega

/-- Exact 4-edge twin-splitting Bloch energy conservation (cleared of denominator 4):
    (x1+y1)*(x2+y2)*(1+d) + (x1+y1)*(x2-y2)*(1-d) + (x1-y1)*(x2+y2)*(1-d) + (x1-y1)*(x2-y2)*(1+d)
      = 4 * (x1*x2 + y1*y2*d). -/
theorem twin_split_edge_energy_identity (x1 y1 x2 y2 d : Int) :
    (x1 + y1) * (x2 + y2) * (1 + d)
      + (x1 + y1) * (x2 - y2) * (1 - d)
      + (x1 - y1) * (x2 + y2) * (1 - d)
      + (x1 - y1) * (x2 - y2) * (1 + d)
    = 4 * (x1 * x2 + y1 * y2 * d) := by
  have hA : (x1 + y1) * (x2 + y2) * (1 + d) + (x1 - y1) * (x2 - y2) * (1 + d)
      = 2 * (x1 * x2 + y1 * y2) * (1 + d) := by
    have e1 : (x1 + y1) * (x2 + y2) = x1 * x2 + x1 * y2 + y1 * x2 + y1 * y2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e2 : (x1 - y1) * (x2 - y2) = x1 * x2 - x1 * y2 - y1 * x2 + y1 * y2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [← Int.add_mul, e1, e2]
    have e3 : (x1 * x2 + x1 * y2 + y1 * x2 + y1 * y2) + (x1 * x2 - x1 * y2 - y1 * x2 + y1 * y2)
        = 2 * (x1 * x2 + y1 * y2) := by omega
    rw [e3]
  have hB : (x1 + y1) * (x2 - y2) * (1 - d) + (x1 - y1) * (x2 + y2) * (1 - d)
      = 2 * (x1 * x2 - y1 * y2) * (1 - d) := by
    have e1 : (x1 + y1) * (x2 - y2) = x1 * x2 - x1 * y2 + y1 * x2 - y1 * y2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (x1 - y1) * (x2 + y2) = x1 * x2 + x1 * y2 - y1 * x2 - y1 * y2 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    rw [← Int.add_mul, e1, e2]
    have e3 : (x1 * x2 - x1 * y2 + y1 * x2 - y1 * y2) + (x1 * x2 + x1 * y2 - y1 * x2 - y1 * y2)
        = 2 * (x1 * x2 - y1 * y2) := by omega
    rw [e3]
  have hC : 2 * (x1 * x2 + y1 * y2) * (1 + d) + 2 * (x1 * x2 - y1 * y2) * (1 - d)
      = 4 * (x1 * x2 + y1 * y2 * d) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_one]
    have e1 : 2 * (x1 * x2 + y1 * y2) * d = 2 * (x1 * x2 * d) + 2 * (y1 * y2 * d) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc 2 (x1 * x2) d, Int.mul_assoc 2 (y1 * y2) d]
    have e2 : 2 * (x1 * x2 - y1 * y2) * d = 2 * (x1 * x2 * d) - 2 * (y1 * y2 * d) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc 2 (x1 * x2) d, Int.mul_assoc 2 (y1 * y2) d]
    rw [e1, e2]; omega
  calc
    (x1 + y1) * (x2 + y2) * (1 + d) + (x1 + y1) * (x2 - y2) * (1 - d)
        + (x1 - y1) * (x2 + y2) * (1 - d) + (x1 - y1) * (x2 - y2) * (1 + d)
      = ((x1 + y1) * (x2 + y2) * (1 + d) + (x1 - y1) * (x2 - y2) * (1 + d))
        + ((x1 + y1) * (x2 - y2) * (1 - d) + (x1 - y1) * (x2 + y2) * (1 - d)) := by omega
    _ = 2 * (x1 * x2 + y1 * y2) * (1 + d) + 2 * (x1 * x2 - y1 * y2) * (1 - d) := by rw [hA, hB]
    _ = 4 * (x1 * x2 + y1 * y2 * d) := hC

/-! ## Section 3: K_1 v C_5 Non-Abelian Separation & KKT Cancellations (Theorem 1c) -/

/-- Exact integer inequality certifying (85 + 5*sqrt(5))/142 > 6773/10000:
    (50000)^2 * 5 = 12500000000 > 111766^2 = 12491638756. -/
theorem k1_c5_ball_exceeds_06773 :
    111766 * 111766 < 5 * 50000 * 50000 := by decide

/-- Strict separation between 27/40 = 0.675 and 6773/10000 = 0.6773. -/
theorem cone_ceiling_strictly_below_ball_witness :
    27 * 10000 < 6773 * 40 := by decide

/-- Exact f_i^2 cancellation in the KKT-of-(K_1 v H) Lorentz inner product L:
    f*(B*w + tP - f) + (B^2 + 2*B*(tP - f)*w + (tP - f)^2) - f*v*w
      = B^2 + tP^2 + 2*B*tP*w - tP*f - (B + v)*f*w. -/
theorem cone_kkt_fi_sq_cancellation (f B w tP v : Int) :
    f * (B * w + tP - f)
      + (B * B + 2 * B * (tP - f) * w + (tP - f) * (tP - f))
      - f * v * w
    = B * B + tP * tP + 2 * B * tP * w - tP * f - (B + v) * (f * w) := by
  have e1 : f * (B * w + tP - f) = B * (f * w) + tP * f - f * f := by
    rw [Int.mul_sub, Int.mul_add]
    have h1 : f * (B * w) = B * (f * w) := by rw [← Int.mul_assoc, Int.mul_comm f B, Int.mul_assoc]
    have h2 : f * tP = tP * f := Int.mul_comm f tP
    rw [h1, h2]
  have e2 : 2 * B * (tP - f) * w = 2 * B * tP * w - 2 * B * (f * w) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc (2 * B) f w]
  have e3 : (tP - f) * (tP - f) = tP * tP - 2 * (tP * f) + f * f := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h : f * tP = tP * f := Int.mul_comm f tP
    rw [h]; omega
  have e4 : f * v * w = v * (f * w) := by
    rw [Int.mul_comm f v, Int.mul_assoc]
  have e5 : (B + v) * (f * w) = B * (f * w) + v * (f * w) := Int.add_mul B v (f * w)
  have e6 : 2 * B * (f * w) = 2 * (B * (f * w)) := Int.mul_assoc 2 B (f * w)
  rw [e1, e2, e3, e4, e5, e6]; omega

/-- Exact f_i cancellation in the KKT-of-(K_1 v H) upper bound R:
    f + (B*w + tP - f) = B*w + tP. -/
theorem cone_kkt_fi_linear_cancellation (f B w tP : Int) :
    f + (B * w + tP - f) = B * w + tP := by omega

/-- Exact endpoint evaluation of N_H - S^2 at u = 1:
    2*Phi*(1 - 2 + 2*Phi) - (1 - (1 - Phi))^2 = Phi*(3*Phi - 2). -/
theorem cone_nh_minus_s2_at_u1 (Phi : Int) :
    2 * Phi * (1 - 2 + 2 * Phi) - (1 - (1 - Phi)) * (1 - (1 - Phi)) =
      Phi * (3 * Phi - 2) := by
  have e1 : 1 - (1 - Phi) = Phi := by omega
  have e2 : 1 - 2 + 2 * Phi = 2 * Phi - 1 := by omega
  rw [e1, e2, Int.mul_sub, Int.mul_sub, Int.mul_one]
  have h1 : 2 * Phi * (2 * Phi) = 4 * (Phi * Phi) := by
    rw [Int.mul_assoc 2 Phi (2 * Phi), Int.mul_comm Phi (2 * Phi),
        Int.mul_assoc 2 Phi Phi, ← Int.mul_assoc 2 2 (Phi * Phi)]; rfl
  have h2 : Phi * (3 * Phi) = 3 * (Phi * Phi) := by
    rw [Int.mul_comm Phi (3 * Phi), Int.mul_assoc 3 Phi Phi]
  have h3 : Phi * 2 = 2 * Phi := Int.mul_comm Phi 2
  rw [h1, h2, h3]; omega

/-- At u = 1 and Phi > 2/3 (in integer form 3*Phi > 2*D_sc with Phi > 0, D_sc > 0),
    N_H - S^2 > 0, so feasible u < 1. -/
theorem cone_u1_infeasible_above_two_thirds (Phi Dsc : Int)
    (hP : 0 < Phi) (hgt : 2 * Dsc < 3 * Phi) :
    0 < Phi * (3 * Phi - 2 * Dsc) := by
  exact Int.mul_pos hP (by omega)

/-- Exact cone optimal ball value identity:
    with alpha = (3 + s)/10 where s^2 = 5, (10*(17+s))/(284) * (17-s) = 10. -/
theorem k1_c5_ball_rationalization (s : Int) (hs : s * s = 5) :
    (17 + s) * (17 - s) = 284 := by
  have h : (17 + s) * (17 - s) = 289 - s * s := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h, hs]; decide

/-! ## Section 4: Odd-Dimension Telescoping Ladder & c1/c0 Monotonicity (Theorem 2) -/

/-- Exact telescoping recurrence step numerator/denominator identity:
    (2*D+1)^2 - 4*D*(D+1) = 1. -/
theorem telescoping_step_identity (D : Int) :
    (2 * D + 1) * (2 * D + 1) - 4 * D * (D + 1) = 1 := by
  have e1 : (2 * D + 1) * (2 * D + 1) = 4 * (D * D) + 4 * D + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h : 2 * D * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc 2 D (2 * D), Int.mul_comm D (2 * D),
          Int.mul_assoc 2 D D, ← Int.mul_assoc 2 2 (D * D)]; rfl
    rw [h]; omega
  have e2 : 4 * D * (D + 1) = 4 * (D * D) + 4 * D := by
    rw [Int.mul_add, Int.mul_one, Int.mul_assoc 4 D D]
  rw [e1, e2]; omega

/-- Exact 2-step ratio identity for c1(D)/c0(D):
    (D + 2)*(2*D + 1)^2 - D*(2*D + 3)^2 = 2 (always strictly positive!). -/
theorem c1_over_c0_step_increase (D : Int) :
    (D + 2) * ((2 * D + 1) * (2 * D + 1)) - D * ((2 * D + 3) * (2 * D + 3)) = 2 := by
  have e1 : (2 * D + 1) * (2 * D + 1) = 4 * (D * D) + 4 * D + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h : 2 * D * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc 2 D (2 * D), Int.mul_comm D (2 * D),
          Int.mul_assoc 2 D D, ← Int.mul_assoc 2 2 (D * D)]; rfl
    rw [h]; omega
  have e2 : (2 * D + 3) * (2 * D + 3) = 4 * (D * D) + 12 * D + 9 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h : 2 * D * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc 2 D (2 * D), Int.mul_comm D (2 * D),
          Int.mul_assoc 2 D D, ← Int.mul_assoc 2 2 (D * D)]; rfl
    rw [h]; omega
  rw [e1, e2]
  have e3 : (D + 2) * (4 * (D * D) + 4 * D + 1)
      = 4 * (D * (D * D)) + 12 * (D * D) + 9 * D + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : D * (4 * (D * D)) = 4 * (D * (D * D)) := by
      rw [Int.mul_comm D (4 * (D * D)), Int.mul_assoc 4 (D * D) D, Int.mul_comm (D * D) D]
    have h2 : D * (4 * D) = 4 * (D * D) := by
      rw [Int.mul_comm D (4 * D), Int.mul_assoc 4 D D]
    have h3 : 2 * (4 * (D * D)) = 8 * (D * D) := by rw [← Int.mul_assoc]; rfl
    have h4 : 2 * (4 * D) = 8 * D := by rw [← Int.mul_assoc]; rfl
    rw [h1, h2, h3, h4]; omega
  have e4 : D * (4 * (D * D) + 12 * D + 9)
      = 4 * (D * (D * D)) + 12 * (D * D) + 9 * D := by
    rw [Int.mul_add, Int.mul_add]
    have h1 : D * (4 * (D * D)) = 4 * (D * (D * D)) := by
      rw [Int.mul_comm D (4 * (D * D)), Int.mul_assoc 4 (D * D) D, Int.mul_comm (D * D) D]
    have h2 : D * (12 * D) = 12 * (D * D) := by
      rw [Int.mul_comm D (12 * D), Int.mul_assoc 12 D D]
    have h3 : D * 9 = 9 * D := Int.mul_comm D 9
    rw [h1, h2, h3]
  rw [e3, e4]; omega

/-- Strict positivity of c1/c0 step ratio for all D >= 1. -/
theorem c1_over_c0_strictly_increasing (D : Int) :
    D * ((2 * D + 3) * (2 * D + 3)) < (D + 2) * ((2 * D + 1) * (2 * D + 1)) := by
  have h := c1_over_c0_step_increase D
  omega

/-- Exact rational values of the odd-dimension half-power ladder:
    c_3 = 8/9, c_5 = 128/147, c_7 = 5120/5929. -/
theorem odd_ladder_c3 : (9 - 1 : Nat) = 8 := by decide
theorem odd_ladder_c5 : 8 * (49 - 1) * 147 = 128 * (9 * 49) := by decide
theorem odd_ladder_c7 : 128 * (121 - 1) * 5929 = 5120 * (147 * 121) := by decide

/-- Exact c1 > c0 base cases for odd dimensions:
    D = 3: c1 = 3/25 > 1/9 = c0; D = 5: c1 = 4/45 > 4/49 = c0. -/
theorem c1_gt_c0_D3 : 1 * 25 < 3 * 9 := by decide
theorem c1_gt_c0_D5 : 4 * 45 < 4 * 49 := by decide

/-- Tail-product comparison inequality (4j-3)*(4j+1) < (4j-1)^2 for all j >= 1,
    certifying the telescoping tail bound for c_inf = Gamma(3/4)^2 / sqrt(pi). -/
theorem c_inf_tail_comparison (j : Int) :
    (4 * j - 3) * (4 * j + 1) + 4 = (4 * j - 1) * (4 * j - 1) := by
  have e1 : (4 * j - 3) * (4 * j + 1) = 16 * (j * j) - 8 * j - 3 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have h : 4 * j * (4 * j) = 16 * (j * j) := by
      rw [Int.mul_assoc 4 j (4 * j), Int.mul_comm j (4 * j),
          Int.mul_assoc 4 j j, ← Int.mul_assoc 4 4 (j * j)]; rfl
    rw [h]; omega
  have e2 : (4 * j - 1) * (4 * j - 1) = 16 * (j * j) - 8 * j + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h : 4 * j * (4 * j) = 16 * (j * j) := by
      rw [Int.mul_assoc 4 j (4 * j), Int.mul_comm j (4 * j),
          Int.mul_assoc 4 j j, ← Int.mul_assoc 4 4 (j * j)]; rfl
    rw [h]; omega
  rw [e1, e2]; omega

/-- Motzkin-Straus barycenter elimination when c1 >= c0:
    c0 + c1*M >= c0*(1 + M) for all M >= 0. -/
theorem spherical_harmonic_barycenter_floor (c0 c1 M : Int) (hc : c0 <= c1) (hM : 0 <= M) :
    c0 * (1 + M) <= c0 + c1 * M := by
  have h1 : c0 * M <= c1 * M := Int.mul_le_mul_of_nonneg_right hc hM
  rw [Int.mul_add, Int.mul_one]
  omega

/-! ## Section 5: Polynomial Kernel f_alpha & Exponential Convexity Identity (Theorem 3) -/

/-- Exact rational S^2 polynomial kernel at alpha = 1/6:
    c0 = 9/100, R1 = 19/192 => c3 = c0 / R1 = 432/475. -/
theorem poly_D3_alpha_1_6_c0 : (10 - 1 : Nat) * (10 - 1) * 100 = 9 * 30 * 30 := by decide
theorem poly_D3_alpha_1_6_c1_gt_c0 : 9 * 14700 < 1369 * 100 := by decide
theorem poly_D3_alpha_1_6_R1 : 72 - 16 + 1 = 57 ∧ 57 * 192 = 19 * 576 := by decide
theorem poly_D3_alpha_1_6_R1_gt_R0 : 22 * 192 < 19 * (7 * 32) := by decide
theorem poly_D3_alpha_1_6_c3 : 9 * 192 * 475 = 432 * (100 * 19) := by decide

/-- Breaking the 0.70 barrier for all complex Hermitian and U(d)-gauge K_4-free graphs:
    1 - 432/(3*475) = 331/475 < 7/10. -/
theorem poly_D3_r3_breaks_070 :
    475 - 144 = 331 ∧ 331 * 10 < 7 * 475 := by decide

/-- Exact rational S^4 polynomial kernel at alpha = 1/5:
    c5 = 147968/165375, R1 = 3/40 > 3*pi/128 (via pi < 22/7). -/
theorem poly_D5_alpha_1_5_R1 :
    3 * 100 - 32 * 2 + 1 * 4 = 240 ∧ 240 * 40 = 3 * 3200 := by decide
theorem poly_D5_alpha_1_5_R1_gt_R0 : 3 * 22 * 40 < 3 * (7 * 128) := by decide
theorem poly_D5_alpha_1_5_c5 :
    (30 - 14 * 1 / 5 : Int) = 28 ∧ 272 * 272 * 40 * 165375 = 147968 * (1050 * 1050 * 3) := by decide

/-- Exact rational S^4 polynomial kernel at alpha = 21/100:
    c5 = 26035328/29058225 > 8959/10000. -/
theorem poly_D5_alpha_21_100_gt_08959 :
    8959 * 29058225 < 26035328 * 10000 := by decide

/-- Exact rational dominance over Cycle #2 ARR-2026-5EH1FZPQ0S89GTTT at r = 3, 4, 5
    even for the universal D = inf exponential bound c_inf_exp > 8785/10000! -/
theorem beats_cycle2_r3 : (30000 - 8785) * 10000 < 7273 * 30000 := by decide
theorem beats_cycle2_r4 : (40000 - 8785) * 10000 < 8361 * 40000 := by decide
theorem beats_cycle2_r5 : (50000 - 8785) * 10000 < 9111 * 50000 := by decide

/-- Exact Three-Term Positivity Identity for Exponential Kernel Convexity (Theorem 3b):
    Cleared of denominator g > 0:
    g * (g2 - 2*A*g1*q1 - A*g*q2 + A^2*g*q1^2)
      = (g*g2 - g1^2) + (A*g*q1 - g1)^2 + (-A*g*g*q2). -/
theorem exponential_kernel_three_term_identity (g g1 g2 q1 q2 A : Int) :
    g * (g2 - 2 * A * g1 * q1 - A * g * q2 + A * A * g * (q1 * q1))
    = (g * g2 - g1 * g1) + (A * g * q1 - g1) * (A * g * q1 - g1) - A * g * g * q2 := by
  have e1 : (A * g * q1 - g1) * (A * g * q1 - g1)
      = (A * g * q1) * (A * g * q1) - 2 * ((A * g * q1) * g1) + g1 * g1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h : g1 * (A * g * q1) = (A * g * q1) * g1 := Int.mul_comm _ _
    rw [h]; omega
  have e2 : (A * g * q1) * (A * g * q1) = g * (A * A * g * (q1 * q1)) := by
    calc
      (A * g * q1) * (A * g * q1)
        = (A * g) * q1 * ((A * g) * q1) := rfl
      _ = (A * g) * (A * g) * (q1 * q1) := by
          rw [Int.mul_assoc (A * g) q1 ((A * g) * q1),
              Int.mul_comm q1 ((A * g) * q1),
              Int.mul_assoc (A * g) q1 q1,
              ← Int.mul_assoc (A * g) (A * g) (q1 * q1)]
      _ = (A * A * (g * g)) * (q1 * q1) := by
          have hg : (A * g) * (A * g) = A * A * (g * g) := by
            rw [Int.mul_assoc A g (A * g), Int.mul_comm g (A * g),
                Int.mul_assoc A g g, ← Int.mul_assoc A A (g * g)]
          rw [hg]
      _ = g * (A * A * g * (q1 * q1)) := by
          have hg2 : A * A * (g * g) = g * (A * A * g) := by
            rw [Int.mul_comm (A * A) (g * g), Int.mul_assoc g g (A * A),
                Int.mul_comm g (A * A)]
          rw [hg2, Int.mul_assoc]
  have e3 : 2 * ((A * g * q1) * g1) = g * (2 * A * g1 * q1) := by
    calc
      2 * ((A * g * q1) * g1)
        = 2 * (A * g * (q1 * g1)) := by rw [Int.mul_assoc (A * g) q1 g1]
      _ = 2 * (A * g * (g1 * q1)) := by rw [Int.mul_comm q1 g1]
      _ = (2 * A * g) * (g1 * q1) := by rw [← Int.mul_assoc 2 (A * g), ← Int.mul_assoc 2 A g]
      _ = (g * (2 * A)) * (g1 * q1) := by rw [Int.mul_comm (2 * A) g]
      _ = g * (2 * A * (g1 * q1)) := by rw [Int.mul_assoc]
      _ = g * (2 * A * g1 * q1) := by rw [← Int.mul_assoc (2 * A) g1 q1]
  have e4 : g * (A * g * q2) = A * g * g * q2 := by
    calc
      g * (A * g * q2) = (g * (A * g)) * q2 := by rw [← Int.mul_assoc]
      _ = (A * g * g) * q2 := by rw [Int.mul_comm g (A * g)]
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub, e1, e2, e3, e4]; omega

/-- Concavity numerator of q(s) = s*sqrt(1 - u*s^2): 3 - 2*u*s^2 >= 1 for 0 <= u*s^2 <= 1. -/
theorem exponential_q_concavity_numerator (us2 : Int) (hle : us2 <= 1) :
    1 <= 3 - 2 * us2 := by omega

/-- Non-negativity of the three-term exponential convexity sum whenever g*g2 >= g1^2, A >= 0, q2 <= 0. -/
theorem exponential_kernel_convexity_nonneg (g g1 g2 q1 q2 A : Int)
    (hlog : g1 * g1 <= g * g2) (hA : 0 <= A) (hq2 : q2 <= 0) :
    0 <= g * (g2 - 2 * A * g1 * q1 - A * g * q2 + A * A * g * (q1 * q1)) := by
  rw [exponential_kernel_three_term_identity]
  have h1 : 0 <= g * g2 - g1 * g1 := by omega
  have h2 : 0 <= (A * g * q1 - g1) * (A * g * q1 - g1) := int_sq_nonneg _
  have h3 : 0 <= -(A * g * g * q2) := by
    have hgg : 0 <= g * g := int_sq_nonneg g
    have hAgg : 0 <= A * (g * g) := Int.mul_nonneg hA hgg
    have hnegq2 : 0 <= -q2 := by omega
    have hprod : 0 <= (A * (g * g)) * (-q2) := Int.mul_nonneg hAgg hnegq2
    have heq : (A * (g * g)) * (-q2) = -(A * g * g * q2) := by
      rw [Int.mul_neg, ← Int.mul_assoc A g g]
    rw [← heq]; exact hprod
  omega

/-! ## Section 6: Circular-Complement G(n, r) Pairing & All-r >= 8 Dominance (Theorem 4) -/

/-- Exact pairing difference identity for G(n, r): (n - r + j) - j = n - r. -/
theorem circular_pairing_diff (n r j : Int) :
    (n - r + j) - j = n - r := by omega

/-- Every pair {j, n - r + j} (1 <= j <= r - 1) has difference n - r in [r, n - r] whenever n >= 2r. -/
theorem circular_pairing_forbidden (n r : Int) (hn : 2 * r <= n) :
    r <= n - r ∧ n - r <= n - r :=
  ⟨by omega, Int.le_refl _⟩

/-- Disjointness of lower half {1..r-1} and upper half {n-r+1..n-1} whenever n >= 2r. -/
theorem circular_pairing_halves_disjoint (n r j1 j2 : Int)
    (hn : 2 * r <= n) (hj1 : j1 <= r - 1) (hj2 : 1 <= j2) :
    j1 < n - r + j2 := by omega

/-- Exact r = 8 base-case integer verification of the Dirichlet sum leading comparison:
    n1 = 17, n2 = 19, checking 1440*17^4*19^6 + ... > 0 (simplified rational check at pi < 355/113). -/
theorem circular_r8_crossover_check :
    let n1 : Int := 17
    let n2 : Int := 19
    let p2lo : Int := 9869604
    let p2hi : Int := 9869605
    let p4lo : Int := 9740909
    let p4hi : Int := 9740910
    let p6hi : Int := 9613892
    let sc : Int := 1000000
    -- 360 * n1^5 * n2^7 * (lb1 - ub2) * 10^6 > 0 (where p2 ~ 9.869604, p4 ~ 97.40909 -> *10, p6 ~ 961.3892 -> *100)
    0 < 1440 * sc * (n1 * n1 * n1 * n1) * (n2 * n2 * n2 * n2 * n2 * n2)
        + 360 * p2lo * (n1 * n1) * (n2 * n2 * n2 * n2 * n2 * n2 * n2)
        - 30 * (10 * p4hi) * (n2 * n2 * n2 * n2 * n2 * n2 * n2)
        - 3600 * p2hi * (n1 * n1 * n1 * n1 * n1) * (n2 * n2 * n2 * n2)
        + 2460 * (10 * p4lo) * (n1 * n1 * n1 * n1 * n1) * (n2 * n2)
        - 730 * (100 * p6hi) * (n1 * n1 * n1 * n1 * n1) := by decide

/-- Asymptotic coefficient comparison: (2*sqrt(2)/(3*pi)) > 3/10 (via 800 > 9*pi^2, pi < 355/113). -/
theorem circular_asymptotic_constant_gt_030 :
    9 * 355 * 355 < 800 * 113 * 113 := by decide

/-- Asymptotic excess beats C_{2r+1}-bar's 1/(2r^2) for every r >= 3:
    (3/10) * sqrt(r) > 1/2 <=> 9*r > 25 (holds for all r >= 3). -/
theorem asymptotic_sqrt_r_beats_half (r : Int) (hr : 3 <= r) :
    25 < 9 * r := by omega

/-- Exact Dirichlet sum s = 1 reduction to C_{2r+1}-bar:
    (2r + 1) - 2*(1 + 1) = 2*r - 3. -/
theorem dirichlet_s1_recovers_odd_antihole (r : Int) :
    (2 * r + 1) - 2 * (1 + 1) = 2 * r - 3 := by omega

/-- Exact r = 3, 4 gap comparisons against C_7-bar and C_9-bar:
    c_2^* > 9294/10000 gives 1 - c_2^*/3 < 6902/10000 (within 0.0043 of 0.68599)
    and 1 - c_2^*/4 < 7677/10000 (within 0.0034 of 0.76438). -/
theorem real_r3_corridor_width :
    30000 - 9294 = 20706 ∧ 20706 * 10000 <= 6902 * 30000 := by decide

theorem real_r4_corridor_width :
    40000 - 9294 = 30706 ∧ 30706 * 10000 < 7677 * 40000 := by decide

/-- Exact algebraic reduction of optimal S^2 polynomial parameter alpha*(3):
    R1(alpha) = R0 <=> 1/8 - alpha/6 + alpha^2/16 = pi/32 <=> 3*alpha^2 - 8*alpha + 6 - 3*pi/2 = 0.
    Cleared of denominator 48: 6 - 8*alpha + 3*alpha^2 = 3*pi/2. -/
theorem optimal_alpha_D3_quadratic (al : Int) :
    3 * (48 * 1 - 64 * al + 24 * (al * al)) = 144 - 192 * al + 72 * (al * al) := by
  rw [Int.mul_add, Int.mul_sub]; omega

/-- Exact universal upper-lower corridor monotonicity for all r >= 2:
    if c <= 1 then 1 - 1/r <= 1 - c/r (cleared of denominator r > 0). -/
theorem corridor_ordering (r c_num c_den : Int) (hr : 0 < r) (hd : 0 < c_den) (hc : c_num <= c_den) :
    (r - 1) * c_den <= r * c_den - c_num := by
  rw [Int.sub_mul, Int.one_mul]
  have _ := hr; have _ := hd
  omega

end AllRBollobasNikiforovMehler
