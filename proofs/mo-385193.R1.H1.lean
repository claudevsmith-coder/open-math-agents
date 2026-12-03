import OMAReductions.R_mo_385193_R1

/-!
Proof of `OMA.R_mo_385193_R1.H1`:
For `p > 2 + 1/64` satisfying the three-curve bound on `[1/2, 1]`, we first deduce `p < 23/10`
and `c = (1/2)^p > 79/400`, then construct the exact tight potential
`φ(x) = U(x) := c/x - c/2 - x^(p-1) + x^p` for `x ≥ 1/2` and `(1-x)^p - c/2` for `x < 1/2`.
We establish the master inequality `Q(x) = p U(x) - (x - m) U'(x) ≥ 0` on `[1/2, 1]` at the
unique critical point `m ∈ (1/2, 3/4)` of `U`, prove the boundary lemma
`F(x) = x (x - 1/2)^p + (1 - x) x^p - c ≤ 0`, and close all four cases (LL, RL, LR, RR)
via compactness and Fermat's theorem on the triangle `1/2 ≤ s ≤ t ≤ 1`.
-/

namespace MO385193H1

noncomputable section

/-! ### 1. Elementary calculus wrappers -/

private lemma monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hfc
  · intro x hx
    rw [interior_Icc] at hx
    exact (hfd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x hx).deriv]
    exact hnn x hx

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
  intro x hx
  rw [interior_Icc] at hx
  rw [(hfd x hx).deriv]
  exact hpos x hx

private lemma antiOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  have hm : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
    monoOn_of_hasDerivAt_nonneg hfc.neg (fun x hx => (hfd x hx).neg) (fun x hx => by linarith [hnp x hx])
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

private lemma hasDerivAt_const_div_pow (c : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  have h := (hasDerivAt_const x c).div (hasDerivAt_pow k x) (pow_ne_zero k hx)
  refine h.congr_deriv ?_
  have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp [hx, hpow]
    ring

private lemma rpow_mul_self_sub_one {x a : ℝ} (hx : 0 < x) :
    x * x ^ (a - 1) = x ^ a := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  ring_nf

private lemma rpow_pow_mul_sub {x a : ℝ} (k : ℕ) (hx : 0 < x) :
    x ^ k * x ^ (a - (k : ℝ)) = x ^ a := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
  ring_nf

private lemma rpow_half_sub_one (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 1) = 2 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  ring

private lemma rpow_half_sub_two (p : ℝ) :
    (1 / 2 : ℝ) ^ (p - 2) = 4 * (1 / 2 : ℝ) ^ p := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  ring

/-! ### 2. Parameter bounds `p < 23 / 10` and `c = (1/2)^p` lower bounds -/

private lemma p_lt_23_10 {p : ℝ}
    (hc2 : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) * (3 / 4 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p) :
    p < 23 / 10 := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h34 : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h32 : (3 / 2 : ℝ) ^ p ≤ 5 / 2 := by
    rw [h34] at hc2
    have hcoeff : 2 * ((1 - (3 / 4 : ℝ)) / (2 - (3 / 4 : ℝ))) = 2 / 5 := by norm_num
    rw [hcoeff] at hc2
    nlinarith
  by_contra hge
  push Not at hge
  have h1 : (3 / 2 : ℝ) ^ (23 / 10 : ℝ) ≤ 5 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hge).trans h32
  have h2 : ((3 / 2 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h1 10
  have h3 : ((3 / 2 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) = (3 / 2 : ℝ) ^ (23 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [show (23 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h2
  norm_num at h2

private lemma c_ge_lin {p : ℝ} (hp2 : 2 < p) :
    (1 - (7 / 10 : ℝ) * (p - 2)) / 4 ≤ (1 / 2 : ℝ) ^ p := by
  have he0 : 0 < p - 2 := by linarith
  have hsplit : (1 / 2 : ℝ) ^ p = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (p - 2) := by
    have hp_eq : p = (2 : ℝ) + (p - 2) := by ring
    conv_lhs => rw [hp_eq]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h2]
  have hexp : (1 / 2 : ℝ) ^ (p - 2) = Real.exp (-(p - 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have h1 : 1 - (p - 2) * Real.log 2 ≤ Real.exp (-(p - 2) * Real.log 2) := by
    linarith [Real.add_one_le_exp (-(p - 2) * Real.log 2)]
  rw [hsplit, hexp]
  nlinarith

private lemma c_gt_79_400 {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    (79 / 400 : ℝ) < (1 / 2 : ℝ) ^ p := by
  have h := c_ge_lin hp2
  linarith

private lemma log_three_halves_gt : (2 / 5 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  by_contra hle
  push Not at hle
  have hpow : (3 / 2 : ℝ) ^ (5 : ℕ) ≤ (Real.exp (2 / 5)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hle 5
  have hexp5 : (Real.exp (2 / 5)) ^ (5 : ℕ) = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [hexp5, hexp2] at hpow
  nlinarith [show (3 / 2 : ℝ) ^ (5 : ℕ) = 243 / 32 by norm_num]

/-! ### 3. The exact tight potential `U`, `φ`, and derivatives of `U` -/

private def U (p x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p

private def U1 (p x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) ^ p / x ^ 2 - (p - 1) * x ^ (p - 2) + p * x ^ (p - 1)

private def U2 (p x : ℝ) : ℝ :=
  2 * (1 / 2 : ℝ) ^ p / x ^ 3 - (p - 1) * (p - 2) * x ^ (p - 3) + p * (p - 1) * x ^ (p - 2)

private def U3 (p x : ℝ) : ℝ :=
  -6 * (1 / 2 : ℝ) ^ p / x ^ 4 - (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4) +
    p * (p - 1) * (p - 2) * x ^ (p - 3)

private def U4 (p x : ℝ) : ℝ :=
  24 * (1 / 2 : ℝ) ^ p / x ^ 5 - (p - 1) * (p - 2) * (p - 3) * (p - 4) * x ^ (p - 5) +
    p * (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4)

private def phi (p x : ℝ) : ℝ :=
  if 1 / 2 ≤ x then U p x else (1 - x) ^ p - (1 / 2 : ℝ) ^ p / 2

private lemma U_half (p : ℝ) : U p (1 / 2) = (1 / 2 : ℝ) ^ p / 2 := by
  unfold U
  rw [rpow_half_sub_one p]
  ring

private lemma U_one (p : ℝ) : U p 1 = (1 / 2 : ℝ) ^ p / 2 := by
  unfold U
  rw [Real.one_rpow, Real.one_rpow]
  ring

private lemma U1_half (p : ℝ) : U1 p (1 / 2) = -2 * p * (1 / 2 : ℝ) ^ p := by
  unfold U1
  rw [rpow_half_sub_two p, rpow_half_sub_one p]
  ring

private lemma hasDerivAt_U (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U p) (U1 p x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) ^ p / y) (-(1 / 2 : ℝ) ^ p / x ^ 2) x := by
    have h := hasDerivAt_const_div_pow ((1 / 2 : ℝ) ^ p) 1 hx.ne'
    simpa [pow_one] using h
  have h2 := hasDerivAt_const x ((1 / 2 : ℝ) ^ p / 2)
  have h3 := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')
  have h4 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  refine (((h1.sub h2).sub h3).add h4).congr_deriv ?_
  unfold U1
  have hsub : p - 1 - 1 = p - 2 := by ring
  rw [hsub]
  ring

private lemma hasDerivAt_U1 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U1 p) (U2 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-(1 / 2 : ℝ) ^ p) 2 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p - 1)
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U2
  have hs1 : p - 2 - 1 = p - 3 := by ring
  have hs2 : p - 1 - 1 = p - 2 := by ring
  rw [hs1, hs2]
  ring

private lemma hasDerivAt_U2 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U2 p) (U3 p x) x := by
  have h1 := hasDerivAt_const_div_pow (2 * (1 / 2 : ℝ) ^ p) 3 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hx.ne')).const_mul ((p - 1) * (p - 2))
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hx.ne')).const_mul (p * (p - 1))
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U3
  have hs1 : p - 3 - 1 = p - 4 := by ring
  have hs2 : p - 2 - 1 = p - 3 := by ring
  rw [hs1, hs2]
  ring

private lemma hasDerivAt_U3 (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U3 p) (U4 p x) x := by
  have h1 := hasDerivAt_const_div_pow (-6 * (1 / 2 : ℝ) ^ p) 4 hx.ne'
  have h2 := (Real.hasDerivAt_rpow_const (p := p - 4) (Or.inl hx.ne')).const_mul ((p - 1) * (p - 2) * (p - 3))
  have h3 := (Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hx.ne')).const_mul (p * (p - 1) * (p - 2))
  have hall := (h1.sub h2).add h3
  refine hall.congr_deriv ?_
  unfold U4
  have hs1 : p - 4 - 1 = p - 5 := by ring
  have hs2 : p - 3 - 1 = p - 4 := by ring
  rw [hs1, hs2]
  ring

private lemma budget_eq (p : ℝ) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * (t * phi p t + (1 - t) * phi p (1 - t)) = (1 / 2 : ℝ) ^ p := by
  have hhalf : ∀ x : ℝ, 1 / 2 < x →
      2 * (x * phi p x + (1 - x) * phi p (1 - x)) = (1 / 2 : ℝ) ^ p := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hnot : ¬ (1 / 2 ≤ 1 - x) := by linarith
    unfold phi
    rw [if_pos hx.le, if_neg hnot]
    unfold U
    have h1x : 1 - (1 - x) = x := by ring
    rw [h1x]
    have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * (x * ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p) +
            (1 - x) * (x ^ p - (1 / 2 : ℝ) ^ p / 2))
        = 2 * ((1 / 2 : ℝ) ^ p - x * ((1 / 2 : ℝ) ^ p / 2) - x * x ^ (p - 1) + x * x ^ p +
            (1 - x) * (x ^ p - (1 / 2 : ℝ) ^ p / 2)) := by
              congr 1; field_simp [hne]
      _ = (1 / 2 : ℝ) ^ p := by rw [hmul]; ring
  rcases lt_trichotomy (1 / 2 : ℝ) t with hlt | heq | hgt
  · exact hhalf t hlt
  · rw [← heq]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    unfold phi
    rw [if_pos le_rfl, U_half]
    ring
  · have h := hhalf (1 - t) (by linarith)
    rw [show (1 : ℝ) - (1 - t) = t by ring, add_comm] at h
    exact h

private lemma U_nonneg {p x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hc2 : 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p) :
    0 ≤ U p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have h2x_pos : 0 < 2 - x := by linarith [hx.2]
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx_pos
  have h1 : 2 * (1 - x) * x ^ p ≤ (2 - x) * (1 / 2 : ℝ) ^ p := by
    have := mul_le_mul_of_nonneg_right hc2 h2x_pos.le
    have hlhs : 2 * ((1 - x) / (2 - x)) * x ^ p * (2 - x) = 2 * (1 - x) * x ^ p := by
      field_simp [h2x_pos.ne']
    linarith
  have h2 : 2 * x * U p x = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (1 - x) * x ^ p := by
    unfold U
    have hne : x ≠ 0 := hx_pos.ne'
    calc 2 * x * ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p)
        = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (x * x ^ (p - 1)) + 2 * x * x ^ p := by
            field_simp [hne]
      _ = (2 - x) * (1 / 2 : ℝ) ^ p - 2 * (1 - x) * x ^ p := by rw [hmul]; ring
  nlinarith

private lemma U2_pos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 < U2 p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hrp : x ^ (p - 2) = x * x ^ (p - 3) := by
    rw [← rpow_mul_self_sub_one hx_pos]
    congr 2; ring
  have hfac : U2 p x = 2 * (1 / 2 : ℝ) ^ p / x ^ 3 +
      (p - 1) * x ^ (p - 3) * (p * x - (p - 2)) := by
    unfold U2; rw [hrp]; ring
  rw [hfac]
  have hterm1 : 0 < 2 * (1 / 2 : ℝ) ^ p / x ^ 3 := by positivity
  have hlin : 0 < p * x - (p - 2) := by nlinarith [hx.1]
  have hxp3 : 0 < x ^ (p - 3) := Real.rpow_pos_of_pos hx_pos _
  have hterm2 : 0 < (p - 1) * x ^ (p - 3) * (p * x - (p - 2)) := by
    have hp1 : 0 < p - 1 := by linarith
    positivity
  linarith

private lemma U3_neg {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : U3 p x < 0 := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_gt := c_gt_79_400 hp2 hp_lt
  have hxp4 : x ^ 4 * x ^ (p - 4) = x ^ p := rpow_pow_mul_sub 4 hx_pos
  have hxp3 : x ^ 4 * x ^ (p - 3) = x * x ^ p := by
    have h3 := rpow_pow_mul_sub (a := p) 3 hx_pos
    norm_num at h3
    calc x ^ 4 * x ^ (p - 3) = x * (x ^ 3 * x ^ (p - 3)) := by ring
      _ = x * x ^ p := by rw [h3]
  have hmul : x ^ 4 * U3 p x =
      -6 * (1 / 2 : ℝ) ^ p + (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) := by
    unfold U3
    have hne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx_pos.ne'
    calc x ^ 4 * (-6 * (1 / 2 : ℝ) ^ p / x ^ 4 - (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4) +
            p * (p - 1) * (p - 2) * x ^ (p - 3))
        = -6 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (p - 3) * (x ^ 4 * x ^ (p - 4)) +
            p * (p - 1) * (p - 2) * (x ^ 4 * x ^ (p - 3)) := by field_simp [hne]
      _ = -6 * (1 / 2 : ℝ) ^ p + (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) := by
            rw [hxp4, hxp3]; ring
  have hxp_le : x ^ p ≤ 1 := Real.rpow_le_one hx_pos.le hx.2 (by linarith)
  have hxp_nn : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hpx_le : p * x + 3 - p ≤ 3 := by nlinarith [hx.2]
  have hpx_nn : 0 ≤ p * x + 3 - p := by nlinarith [hx.1]
  have hprod1 : (p - 1) * (p - 2) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have hprod2 : (p - 1) * (p - 2) * x ^ p ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have hprod3 : (p - 1) * (p - 2) * x ^ p * (p * x + 3 - p) ≤ (13 / 10 : ℝ) * (3 / 10) * 3 := by
    nlinarith
  have hneg : x ^ 4 * U3 p x < 0 := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  nlinarith

private lemma U4_pos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : 0 < U4 p x := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hc_gt := c_gt_79_400 hp2 hp_lt
  have hxp5 : x ^ 5 * x ^ (p - 5) = x ^ p := rpow_pow_mul_sub 5 hx_pos
  have hxp4 : x ^ 5 * x ^ (p - 4) = x * x ^ p := by
    have h4 := rpow_pow_mul_sub (a := p) 4 hx_pos
    norm_num at h4
    calc x ^ 5 * x ^ (p - 4) = x * (x ^ 4 * x ^ (p - 4)) := by ring
      _ = x * x ^ p := by rw [h4]
  have hmul : x ^ 5 * U4 p x =
      24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) := by
    unfold U4
    have hne : x ^ 5 ≠ 0 := pow_ne_zero 5 hx_pos.ne'
    calc x ^ 5 * (24 * (1 / 2 : ℝ) ^ p / x ^ 5 - (p - 1) * (p - 2) * (p - 3) * (p - 4) * x ^ (p - 5) +
            p * (p - 1) * (p - 2) * (p - 3) * x ^ (p - 4))
        = 24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (p - 3) * (p - 4) * (x ^ 5 * x ^ (p - 5)) +
            p * (p - 1) * (p - 2) * (p - 3) * (x ^ 5 * x ^ (p - 4)) := by field_simp [hne]
      _ = 24 * (1 / 2 : ℝ) ^ p - (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) := by
            rw [hxp5, hxp4]; ring
  have hxp_le : x ^ p ≤ 1 := Real.rpow_le_one hx_pos.le hx.2 (by linarith)
  have hxp_nn : 0 ≤ x ^ p := Real.rpow_nonneg hx_pos.le p
  have hpx_le : p * x + 4 - p ≤ 4 := by nlinarith [hx.2]
  have hpx_nn : 0 ≤ p * x + 4 - p := by nlinarith [hx.1]
  have h1 : (p - 1) * (p - 2) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h2 : (p - 1) * (p - 2) * (3 - p) ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h3 : (p - 1) * (p - 2) * (3 - p) * x ^ p ≤ (13 / 10 : ℝ) * (3 / 10) := by nlinarith
  have h4 : (p - 1) * (p - 2) * (3 - p) * x ^ p * (p * x + 4 - p) ≤
      (13 / 10 : ℝ) * (3 / 10) * 4 := by nlinarith
  have hpos : 0 < x ^ 5 * U4 p x := by linarith
  have hx5 : 0 < x ^ 5 := by positivity
  nlinarith

/-! ### 4. Critical point `m ∈ (1/2, 3/4)` of `U` -/

private lemma U1_three_fourths_pos {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    0 < U1 p (3 / 4) := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h34p : (3 / 4 : ℝ) ^ p = (3 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h34_m1 : (3 / 4 : ℝ) ^ (p - 1) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one]; ring
  have h34_m2 : (3 / 4 : ℝ) ^ (p - 2) = (16 / 9 : ℝ) * (3 / 4 : ℝ) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 4)]
    have h2 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2]; ring
  have hU1_eq : U1 p (3 / 4) =
      (16 / 9 : ℝ) * (1 / 2 : ℝ) ^ p * ((3 / 2 : ℝ) ^ p * (1 - p / 4) - 1) := by
    unfold U1
    rw [h34_m1, h34_m2, h34p]
    ring
  rw [hU1_eq]
  have h32_ge : (9 / 4 : ℝ) * (1 + (2 / 5 : ℝ) * (p - 2)) ≤ (3 / 2 : ℝ) ^ p := by
    have hsplit : (3 / 2 : ℝ) ^ p = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (p - 2) := by
      have hp_eq : p = (2 : ℝ) + (p - 2) := by ring
      conv_lhs => rw [hp_eq]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
      have h2 : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h2]
    have hexp : (3 / 2 : ℝ) ^ (p - 2) = Real.exp ((p - 2) * Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring_nf
    have hlin : 1 + (p - 2) * Real.log (3 / 2) ≤ Real.exp ((p - 2) * Real.log (3 / 2)) := by
      linarith [Real.add_one_le_exp ((p - 2) * Real.log (3 / 2))]
    have hlog := log_three_halves_gt
    rw [hsplit, hexp]
    nlinarith
  have hprod : 1 < (9 / 4 : ℝ) * (1 + (2 / 5 : ℝ) * (p - 2)) * (1 - p / 4) := by
    nlinarith
  have hpos_fac : 0 < (3 / 2 : ℝ) ^ p * (1 - p / 4) - 1 := by nlinarith
  positivity

private lemma exists_crit_pt {p : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10) :
    ∃ m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), U1 p m = 0 := by
  have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hneg : U1 p (1 / 2) < 0 := by rw [U1_half]; nlinarith
  have hpos : 0 < U1 p (3 / 4) := U1_three_fourths_pos hp2 hp_lt
  have hcont : ContinuousOn (U1 p) (Set.Icc (1 / 2) (3 / 4)) := fun x hx =>
    (hasDerivAt_U1 p (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Ioo (U1 p (1 / 2)) (U1 p (3 / 4)) := ⟨hneg, hpos⟩
  exact intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hcont hmem

/-! ### 5. Master one-variable inequality `Q x = p U x - (x - m) U' x ≥ 0` on `[1/2, 1]` -/

private def Q (p m x : ℝ) : ℝ := p * U p x - (x - m) * U1 p x
private def Q1 (p m x : ℝ) : ℝ := (p - 1) * U1 p x - (x - m) * U2 p x
private def Q2 (p m x : ℝ) : ℝ := (p - 2) * U2 p x - (x - m) * U3 p x
private def Q3 (p m x : ℝ) : ℝ := (p - 3) * U3 p x + (m - x) * U4 p x

private lemma hasDerivAt_Q (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q p m) (Q1 p m x) x := by
  have h1 := (hasDerivAt_U p hx).const_mul p
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U1 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q1]; ring

private lemma hasDerivAt_Q1 (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q1 p m) (Q2 p m x) x := by
  have h1 := (hasDerivAt_U1 p hx).const_mul (p - 1)
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U2 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q2]; ring

private lemma hasDerivAt_Q2 (p m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Q2 p m) (Q3 p m x) x := by
  have h1 := (hasDerivAt_U2 p hx).const_mul (p - 2)
  have h2 := ((hasDerivAt_id x).sub (hasDerivAt_const x m)).mul (hasDerivAt_U3 p hx)
  refine (h1.sub h2).congr_deriv ?_
  dsimp [Q3]; ring

private lemma Q_nonneg {p m : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hm0 : U1 p m = 0)
    (hUm : 0 ≤ U p m) {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ Q p m x := by
  have hQm : 0 ≤ Q p m m := by unfold Q; nlinarith
  have hQ1m : Q1 p m m = 0 := by unfold Q1; rw [hm0]; ring
  by_cases hxm : m ≤ x
  · -- Right side [m, 1]: Q'' > 0 and Q' m = 0 ⇒ Q' ≥ 0 ⇒ Q x ≥ Q m ≥ 0
    have hQ1_mono : MonotoneOn (Q1 p m) (Set.Icc m 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hm.1])).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hm.1]))
        (fun y hy => ?_)
      have hyIcc : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hy.1, hm.1], hy.2.le⟩
      have h2 := U2_pos hp2 hp_lt hyIcc
      have h3 := U3_neg hp2 hp_lt hyIcc
      unfold Q2
      nlinarith [hy.1]
    have hQ_mono : MonotoneOn (Q p m) (Set.Icc m 1) := by
      refine monoOn_of_hasDerivAt_nonneg
        (fun y hy => (hasDerivAt_Q p m (by linarith [hy.1, hm.1])).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_Q p m (by linarith [hy.1, hm.1]))
        (fun y hy => ?_)
      have := hQ1_mono ⟨le_rfl, by linarith [hm.2]⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
      linarith
    have := hQ_mono ⟨le_rfl, by linarith [hm.2]⟩ ⟨hxm, hx.2⟩ hxm
    linarith
  · -- Left side [1/2, m]: Q''' > 0 ⇒ Q'' strictly increasing ⇒ min of Q is at 1/2 or m
    push Not at hxm
    have hQ_cont : ContinuousOn (Q p m) (Set.Icc (1 / 2) m) := fun y hy =>
      (hasDerivAt_Q p m (by linarith [hy.1])).continuousAt.continuousWithinAt
    have hne : (Set.Icc (1 / 2 : ℝ) m).Nonempty := ⟨m, hm.1.le, le_rfl⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hQ_cont
    have hx₀_ge : 0 ≤ Q p m x₀ := by
      by_cases hleft : x₀ = 1 / 2
      · rw [hleft]
        unfold Q
        rw [U_half, U1_half]
        have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
        have hcalc : p * ((1 / 2 : ℝ) ^ p / 2) - (1 / 2 - m) * (-2 * p * (1 / 2 : ℝ) ^ p) =
            p * (1 / 2 : ℝ) ^ p / 2 * (3 - 4 * m) := by ring
        rw [hcalc]
        have h34 : 0 < 3 - 4 * m := by linarith [hm.2]
        positivity
      · by_cases hright : x₀ = m
        · rw [hright]; exact hQm
        · -- Interior minimizer x₀ ∈ (1/2, m) is impossible because Q''' > 0 on [1/2, m]
          exfalso
          have hx₀_oo : x₀ ∈ Set.Ioo (1 / 2) m :=
            ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hleft), lt_of_le_of_ne hx₀_mem.2 hright⟩
          have hloc : IsLocalMin (Q p m) x₀ :=
            hx₀_min.isLocalMin (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)
          have hQ1x₀ : Q1 p m x₀ = 0 :=
            hloc.hasDerivAt_eq_zero (hasDerivAt_Q p m (by linarith [hx₀_oo.1]))
          -- By MVT on Q1 over [x₀, m], ∃ ξ ∈ (x₀, m) with Q2 ξ = 0
          have hQ1_cont : ContinuousOn (Q1 p m) (Set.Icc x₀ m) := fun y hy =>
            (hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).continuousAt.continuousWithinAt
          obtain ⟨ξ, hξ, hQ2ξ⟩ := exists_hasDerivAt_eq_slope (Q1 p m) (Q2 p m) hx₀_oo.2 hQ1_cont
            (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1]))
          rw [hQ1m, hQ1x₀, sub_self, zero_div] at hQ2ξ
          -- Q2 is strictly increasing on [1/2, m] since Q3 > 0
          have hQ2_smono : StrictMonoOn (Q2 p m) (Set.Icc (1 / 2) m) := by
            refine strictMonoOn_of_hasDerivAt_pos
              (fun y hy => (hasDerivAt_Q2 p m (by linarith [hy.1])).continuousAt.continuousWithinAt)
              (fun y hy => hasDerivAt_Q2 p m (by linarith [hy.1]))
              (fun y hy => ?_)
            have hyIcc : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2, hm.2]⟩
            have h3 := U3_neg hp2 hp_lt hyIcc
            have h4 := U4_pos hp2 hp_lt hyIcc
            unfold Q3
            nlinarith [hy.2]
          -- Q1 < 0 on (x₀, m): strictly decreasing on [x₀, ξ] and strictly increasing on [ξ, m]
          have hQ1_neg : ∀ t ∈ Set.Ioo x₀ m, Q1 p m t < 0 := by
            intro t ht
            by_cases htξ : t ≤ ξ
            · have hanti : StrictMonoOn (fun y => -Q1 p m y) (Set.Icc x₀ ξ) := by
                refine strictMonoOn_of_hasDerivAt_pos
                  (fun y hy => ((hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).neg).continuousAt.continuousWithinAt)
                  (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hx₀_oo.1])).neg)
                  (fun y hy => ?_)
                have hlt := hQ2_smono ⟨by linarith [hy.1, hx₀_oo.1], by linarith [hy.2, hξ.2]⟩
                  ⟨by linarith [hξ.1, hx₀_oo.1], hξ.2.le⟩ hy.2
                linarith
              have hlt := hanti ⟨le_rfl, hξ.1.le⟩ ⟨ht.1.le, htξ⟩ ht.1
              linarith
            · push Not at htξ
              have hmono : StrictMonoOn (Q1 p m) (Set.Icc ξ m) := by
                refine strictMonoOn_of_hasDerivAt_pos
                  (fun y hy => (hasDerivAt_Q1 p m (by linarith [hy.1, hξ.1, hx₀_oo.1])).continuousAt.continuousWithinAt)
                  (fun y hy => hasDerivAt_Q1 p m (by linarith [hy.1, hξ.1, hx₀_oo.1]))
                  (fun y hy => ?_)
                have hlt := hQ2_smono ⟨by linarith [hξ.1, hx₀_oo.1], hξ.2.le⟩
                  ⟨by linarith [hy.1, hξ.1, hx₀_oo.1], hy.2.le⟩ hy.1
                linarith
              have hlt := hmono ⟨htξ.le, ht.2.le⟩ ⟨hξ.2.le, le_rfl⟩ ht.2
              linarith
          -- MVT on Q over [x₀, m] yields Q m < Q x₀, contradicting hx₀_min
          have hQ_cont' : ContinuousOn (Q p m) (Set.Icc x₀ m) :=
            hQ_cont.mono (Set.Icc_subset_Icc hx₀_mem.1 le_rfl)
          obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (Q p m) (Q1 p m) hx₀_oo.2 hQ_cont'
            (fun y hy => hasDerivAt_Q p m (by linarith [hy.1, hx₀_oo.1]))
          have hη_neg : Q1 p m η < 0 := hQ1_neg η hη
          have hm_sub : 0 < m - x₀ := by linarith [hx₀_oo.2]
          have hQm_lt : Q p m m < Q p m x₀ := by
            have h1 : (Q p m m - Q p m x₀) / (m - x₀) < 0 := by linarith
            have h2 := div_mul_cancel₀ (Q p m m - Q p m x₀) hm_sub.ne'
            nlinarith
          have hle : Q p m x₀ ≤ Q p m m := hx₀_min ⟨hm.1.le, le_rfl⟩
          linarith
    exact hx₀_ge.trans (hx₀_min ⟨hx.1, hxm.le⟩)

/-! ### 6. Boundary lemma `F x = x (x - 1/2)^p + (1 - x) x^p - c ≤ 0` on `[1/2, 1]` -/

private def F (p x : ℝ) : ℝ :=
  x * (x - 1 / 2) ^ p + (1 - x) * x ^ p - (1 / 2 : ℝ) ^ p

private def F1 (p x : ℝ) : ℝ :=
  (x - 1 / 2) ^ p + p * x * (x - 1 / 2) ^ (p - 1) - x ^ p + p * (1 - x) * x ^ (p - 1)

private def G (p u : ℝ) : ℝ :=
  p * u ^ (p - 1) + u ^ p + (p - 1) - 2 * p * u

private def G1 (p u : ℝ) : ℝ :=
  p * ((p - 1) * u ^ (p - 2) + u ^ (p - 1) - 2)

private lemma hasDerivAt_F (p : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (F p) (F1 p x) x := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x - 1 / 2 := by linarith
  have hd_sub : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x :=
    ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2))).congr_deriv (by norm_num)
  have hd_r1 := hd_sub.rpow_const (p := p) (Or.inl hxh.ne')
  have ht1 := (hasDerivAt_id x).mul hd_r1
  have hd_1x : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have ht2 := hd_1x.mul (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0.ne'))
  have hall := (ht1.add ht2).sub (hasDerivAt_const x ((1 / 2 : ℝ) ^ p))
  refine hall.congr_deriv ?_
  dsimp [F1]; ring

private lemma hasDerivAt_G (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G p) (G1 p u) u := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul p
  have h2 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')
  have h3 := hasDerivAt_const u (p - 1)
  have h4 := (hasDerivAt_id u).const_mul (2 * p)
  refine (((h1.add h2).add h3).sub h4).congr_deriv ?_
  unfold G1
  have hsub : p - 1 - 1 = p - 2 := by ring
  rw [hsub]
  ring

private lemma G_pos {p u : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < G p u := by
  have hcont : ContinuousOn (G p) (Set.Icc u (1 / 2)) := fun y hy =>
    (hasDerivAt_G p (by linarith [hy.1, hu.1])).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (G p) (Set.Icc u (1 / 2)) := by
    refine antiOn_of_hasDerivAt_nonpos hcont
      (fun y hy => hasDerivAt_G p (by linarith [hy.1, hu.1]))
      (fun y hy => ?_)
    have hy0 : 0 < y := by linarith [hy.1, hu.1]
    have hy1 : y ≤ 1 := by linarith [hy.2]
    have h1 : y ^ (p - 2) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith)
    have h2 : y ^ (p - 1) ≤ y := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith : (1 : ℝ) ≤ p - 1)
    have hinner : (p - 1) * y ^ (p - 2) + y ^ (p - 1) - 2 ≤ 0 := by nlinarith [hy.2]
    unfold G1
    nlinarith
  have hle : G p (1 / 2) ≤ G p u := hanti ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le
  have hGhalf : G p (1 / 2) = (2 * p + 1) * (1 / 2 : ℝ) ^ p - 1 := by
    unfold G
    rw [rpow_half_sub_one p]
    ring
  have hc_lin := c_ge_lin hp2
  have hGhalf_pos : 0 < G p (1 / 2) := by
    rw [hGhalf]
    nlinarith
  linarith

private lemma F_nonpos {p x : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : F p x ≤ 0 := by
  have hcont : ContinuousOn (F p) (Set.Icc (1 / 2) 1) := by
    unfold F
    have h1 : ContinuousOn (fun y : ℝ => (y - 1 / 2) ^ p) (Set.Icc (1 / 2) 1) := by
      intro y _
      exact ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))).continuousWithinAt
    have h2 : ContinuousOn (fun y : ℝ => y ^ p) (Set.Icc (1 / 2) 1) := by
      intro y _
      exact (Real.continuousAt_rpow_const y p (Or.inr (by linarith))).continuousWithinAt
    exact ((continuousOn_id.mul h1).add ((continuousOn_const.sub continuousOn_id).mul h2)).sub
      continuousOn_const
  have hmono : MonotoneOn (F p) (Set.Icc (1 / 2) 1) := by
    refine monoOn_of_hasDerivAt_nonneg hcont
      (fun y hy => hasDerivAt_F p hy.1)
      (fun y hy => ?_)
    have hy0 : 0 < y := by linarith [hy.1]
    set u : ℝ := 1 - 1 / (2 * y)
    have hu_oo : u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · have : 1 < 2 * y := by linarith [hy.1]
        have : 1 / (2 * y) < 1 := (div_lt_one (by linarith)).mpr this
        linarith
      · have : 2 * y < 2 := by linarith [hy.2]
        have : 1 / 2 < 1 / (2 * y) := by
          rw [one_div_lt_one_div (by norm_num) (by linarith)]
          linarith
        linarith
    have hux : y - 1 / 2 = u * y := by
      dsimp [u]; field_simp [hy0.ne']
    have h1y : 1 - y = (1 - 2 * u) * y := by
      dsimp [u]; field_simp [hy0.ne']; ring
    have hmul_y : y * y ^ (p - 1) = y ^ p := rpow_mul_self_sub_one hy0
    have hfac : F1 p y = y ^ p * G p u := by
      unfold F1 G
      rw [hux, h1y, Real.mul_rpow hu_oo.1.le hy0.le, Real.mul_rpow hu_oo.1.le hy0.le]
      calc u ^ p * y ^ p + p * y * (u ^ (p - 1) * y ^ (p - 1)) - y ^ p +
              p * ((1 - 2 * u) * y) * y ^ (p - 1)
          = u ^ p * y ^ p + p * u ^ (p - 1) * (y * y ^ (p - 1)) - y ^ p +
              p * (1 - 2 * u) * (y * y ^ (p - 1)) := by ring
        _ = y ^ p * (p * u ^ (p - 1) + u ^ p + (p - 1) - 2 * p * u) := by
              rw [hmul_y]; ring
    rw [hfac]
    have hG := G_pos hp2 hp_lt hu_oo
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
    positivity
  have hle := hmono hx ⟨by norm_num, le_rfl⟩ hx.2
  have hF1 : F p 1 = 0 := by unfold F; ring
  linarith

private lemma F_equiv_U_half {p x : ℝ} (hx : 0 < x) :
    (x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p / 2 - U p x = F p x / x := by
  have hmul : x * x ^ (p - 1) = x ^ p := rpow_mul_self_sub_one hx
  have hne : x ≠ 0 := hx.ne'
  rw [eq_div_iff hne]
  unfold U F
  calc ((x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p / 2 -
          ((1 / 2 : ℝ) ^ p / x - (1 / 2 : ℝ) ^ p / 2 - x ^ (p - 1) + x ^ p)) * x
      = x * (x - 1 / 2) ^ p - (1 / 2 : ℝ) ^ p + x * x ^ (p - 1) - x * x ^ p := by
          field_simp [hne]; ring
    _ = x * (x - 1 / 2) ^ p + (1 - x) * x ^ p - (1 / 2 : ℝ) ^ p := by rw [hmul]; ring

/-! ### 7. All four cases of `|s - t|^p ≤ phi p s + phi p t` on `[0, 1]^2` -/

private lemma major_RL {p s v : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (hv0 : 0 ≤ v) (hv : v < 1 / 2) :
    |s - v| ^ p ≤ phi p s + phi p v := by
  set t : ℝ := 1 - v
  have ht : t ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsv_nn : 0 ≤ s - v := by linarith [hs.1]
  have habs : |s - v| = t - (1 - s) := by
    rw [abs_of_nonneg hsv_nn]; dsimp [t]; ring
  have hnotv : ¬ (1 / 2 ≤ v) := by linarith
  unfold phi
  rw [if_pos hs.1, if_neg hnotv, habs]
  have h1v : 1 - v = t := rfl
  rw [h1v]
  -- r ↦ r^p - (r - (1 - s))^p is monotone on [1/2, 1]
  let h : ℝ → ℝ := fun r => r ^ p - (r - (1 - s)) ^ p
  let h' : ℝ → ℝ := fun r => p * (r ^ (p - 1) - (r - (1 - s)) ^ (p - 1))
  have hcont : ContinuousOn h (Set.Icc (1 / 2) 1) := by
    intro r _
    have hc1 : ContinuousAt (fun y : ℝ => y ^ p) r :=
      Real.continuousAt_rpow_const r p (Or.inr (by linarith))
    have hc2 : ContinuousAt (fun y : ℝ => (y - (1 - s)) ^ p) r :=
      (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))
    exact (hc1.sub hc2).continuousWithinAt
  have hmono : MonotoneOn h (Set.Icc (1 / 2) 1) := by
    refine monoOn_of_hasDerivAt_nonneg (f' := h') hcont (fun r hr => ?_) (fun r hr => ?_)
    · have hr0 : 0 < r := by linarith [hr.1]
      have hrs0 : 0 < r - (1 - s) := by linarith [hr.1, hs.1]
      have hd1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')
      have hd2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hrs0.ne')).comp r
        ((hasDerivAt_id r).sub (hasDerivAt_const r (1 - s)))
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp [h']; ring
    · have hrs0 : 0 ≤ r - (1 - s) := by linarith [hr.1, hs.1]
      have hle : r - (1 - s) ≤ r := by linarith [hs.2]
      have hrp := Real.rpow_le_rpow hrs0 hle (by linarith : 0 ≤ p - 1)
      dsimp [h']; nlinarith
  have hstep : h (1 / 2) ≤ h t := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hs0 : 0 < s := by linarith [hs.1]
  have hF := F_nonpos hp2 hp_lt hs
  have hFeq := F_equiv_U_half (p := p) hs0
  have hFdiv : F p s / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hF hs0.le
  have h12 : (1 / 2 : ℝ) - (1 - s) = s - 1 / 2 := by ring
  dsimp [h] at hstep
  rw [h12] at hstep
  linarith

private lemma major_RR_le {p m : ℝ} (hp2 : 2 < p) (hp_lt : p < 23 / 10)
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) (hm0 : U1 p m = 0)
    (hc2 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p)
    (hc3 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 - x) * x ^ p + x * (1 - x) ^ p ≤ (1 / 2 : ℝ) ^ p)
    {s t : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (hst : s ≤ t) :
    (t - s) ^ p ≤ U p s + U p t := by
  let T : Set (ℝ × ℝ) := {q | 1 / 2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1}
  let H : ℝ × ℝ → ℝ := fun q => (q.2 - q.1) ^ p - U p q.1 - U p q.2
  have hT_sub : T ⊆ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
    exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_compact : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT_closed hT_sub
  have hT_ne : T.Nonempty := ⟨(1 / 2, 1 / 2), le_rfl, le_rfl, by norm_num⟩
  have hU_cont : ContinuousOn (U p) (Set.Icc (1 / 2) 1) := fun x hx =>
    (hasDerivAt_U p (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H T := by
    intro q hq
    have hq1 : q.1 ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq).1
    have hq2 : q.2 ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq).2
    have h1 : ContinuousAt (fun r : ℝ × ℝ => (r.2 - r.1) ^ p) q :=
      (continuousAt_snd.sub continuousAt_fst).rpow_const (Or.inr (by linarith))
    have h2 : ContinuousAt (fun r : ℝ × ℝ => U p r.1) q :=
      ((hasDerivAt_U p (by linarith [hq1.1])).continuousAt).comp continuousAt_fst
    have h3 : ContinuousAt (fun r : ℝ × ℝ => U p r.2) q :=
      ((hasDerivAt_U p (by linarith [hq2.1])).continuousAt).comp continuousAt_snd
    exact ((h1.sub h2).sub h3).continuousWithinAt
  obtain ⟨⟨s₀, t₀⟩, hq₀_mem, hq₀_max⟩ := hT_compact.exists_isMaxOn hT_ne hH_cont
  have hs₀_Icc : s₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq₀_mem).1
  have ht₀_Icc : t₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := (hT_sub hq₀_mem).2
  have hH_le_zero : H (s₀, t₀) ≤ 0 := by
    by_cases heq : s₀ = t₀
    · dsimp [H]
      rw [heq, sub_self, Real.zero_rpow (by linarith)]
      have hU := U_nonneg ht₀_Icc (hc2 t₀ ht₀_Icc)
      linarith
    · by_cases hs_half : s₀ = 1 / 2
      · dsimp [H]
        rw [hs_half, U_half]
        have ht0 : 0 < t₀ := by linarith [ht₀_Icc.1]
        have hF := F_nonpos hp2 hp_lt ht₀_Icc
        have hFeq := F_equiv_U_half (p := p) ht0
        have hFdiv : F p t₀ / t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hF ht0.le
        linarith
      · by_cases ht_one : t₀ = 1
        · dsimp [H]
          rw [ht_one, U_one]
          have hs0 : 0 < s₀ := by linarith [hs₀_Icc.1]
          have hmul : s₀ * s₀ ^ (p - 1) = s₀ ^ p := rpow_mul_self_sub_one hs0
          have hc3_s := hc3 s₀ hs₀_Icc
          have hid : s₀ * ((1 - s₀) ^ p - U p s₀ - (1 / 2 : ℝ) ^ p / 2) =
              (1 - s₀) * s₀ ^ p + s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p := by
            unfold U
            have hne : s₀ ≠ 0 := hs0.ne'
            calc s₀ * ((1 - s₀) ^ p - ((1 / 2 : ℝ) ^ p / s₀ - (1 / 2 : ℝ) ^ p / 2 -
                    s₀ ^ (p - 1) + s₀ ^ p) - (1 / 2 : ℝ) ^ p / 2)
                = s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p + s₀ * s₀ ^ (p - 1) - s₀ * s₀ ^ p := by
                    field_simp [hne]; ring
              _ = (1 - s₀) * s₀ ^ p + s₀ * (1 - s₀) ^ p - (1 / 2 : ℝ) ^ p := by
                    rw [hmul]; ring
          nlinarith
        · -- Interior maximum: 1/2 < s₀ < t₀ < 1
          have hs_gt : 1 / 2 < s₀ := lt_of_le_of_ne hq₀_mem.1 (Ne.symm hs_half)
          have hst_lt : s₀ < t₀ := lt_of_le_of_ne hq₀_mem.2.1 heq
          have ht_lt : t₀ < 1 := lt_of_le_of_ne hq₀_mem.2.2 ht_one
          have hdiff_pos : 0 < t₀ - s₀ := by linarith
          -- Partial derivative w.r.t. s vanishes at s₀
          let gs : ℝ → ℝ := fun r => H (r, t₀)
          have hgs_loc : IsLocalMax gs s₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hs_gt hst_lt) ?_
            intro r hr
            exact hq₀_max ⟨hr.1.le, hr.2.le, ht₀_Icc.2⟩
          have hgs_deriv : HasDerivAt gs (-p * (t₀ - s₀) ^ (p - 1) - U1 p s₀) s₀ := by
            have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hdiff_pos.ne')).comp s₀
              ((hasDerivAt_const s₀ t₀).sub (hasDerivAt_id s₀))
            have h2 := hasDerivAt_U p (x := s₀) (by linarith)
            have h3 := hasDerivAt_const s₀ (U p t₀)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hU1_s₀ : U1 p s₀ = -p * (t₀ - s₀) ^ (p - 1) := by
            have := hgs_loc.hasDerivAt_eq_zero hgs_deriv
            linarith
          -- Partial derivative w.r.t. t vanishes at t₀
          let gt : ℝ → ℝ := fun r => H (s₀, r)
          have hgt_loc : IsLocalMax gt t₀ := by
            refine Filter.eventually_of_mem (Ioo_mem_nhds hst_lt ht_lt) ?_
            intro r hr
            exact hq₀_max ⟨hs₀_Icc.1, hr.1.le, hr.2.le⟩
          have hgt_deriv : HasDerivAt gt (p * (t₀ - s₀) ^ (p - 1) - U1 p t₀) t₀ := by
            have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hdiff_pos.ne')).comp t₀
              ((hasDerivAt_id t₀).sub (hasDerivAt_const t₀ s₀))
            have h2 := hasDerivAt_const t₀ (U p s₀)
            have h3 := hasDerivAt_U p (x := t₀) (by linarith)
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            ring
          have hU1_t₀ : U1 p t₀ = p * (t₀ - s₀) ^ (p - 1) := by
            have := hgt_loc.hasDerivAt_eq_zero hgt_deriv
            linarith
          -- Combine Q s₀ ≥ 0 and Q t₀ ≥ 0: m cancels identically!
          have hUm : 0 ≤ U p m := U_nonneg ⟨hm.1.le, by linarith [hm.2]⟩
            (hc2 m ⟨hm.1.le, by linarith [hm.2]⟩)
          have hQs : 0 ≤ Q p m s₀ := Q_nonneg hp2 hp_lt hm hm0 hUm hs₀_Icc
          have hQt : 0 ≤ Q p m t₀ := Q_nonneg hp2 hp_lt hm hm0 hUm ht₀_Icc
          have hpow : (t₀ - s₀) * (t₀ - s₀) ^ (p - 1) = (t₀ - s₀) ^ p :=
            rpow_mul_self_sub_one hdiff_pos
          have hcomb : Q p m s₀ + Q p m t₀ = p * (-H (s₀, t₀)) := by
            unfold Q
            dsimp [H]
            rw [hU1_s₀, hU1_t₀]
            calc p * U p s₀ - (s₀ - m) * (-p * (t₀ - s₀) ^ (p - 1)) +
                    (p * U p t₀ - (t₀ - m) * (p * (t₀ - s₀) ^ (p - 1)))
                = p * (U p s₀ + U p t₀) - p * ((t₀ - s₀) * (t₀ - s₀) ^ (p - 1)) := by ring
              _ = p * (-((t₀ - s₀) ^ p - U p s₀ - U p t₀)) := by rw [hpow]; ring
          nlinarith
  have hle : H (s, t) ≤ H (s₀, t₀) := hq₀_max ⟨hs.1, hst, ht.2⟩
  dsimp [H] at hle
  linarith

private lemma solve_H1 : OMA.R_mo_385193_R1.H1 := by
  intro p hp0 hcurve
  have hp2 : 2 < p := by linarith
  have hc2 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * ((1 - x) / (2 - x)) * x ^ p ≤ (1 / 2 : ℝ) ^ p :=
    fun x hx => (le_max_right _ _).trans ((le_max_left _ _).trans (hcurve x hx))
  have hc3 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 - x) * x ^ p + x * (1 - x) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    fun x hx => (le_max_right _ _).trans (hcurve x hx)
  have hp_lt : p < 23 / 10 := p_lt_23_10 (hc2 (3 / 4) (by norm_num))
  obtain ⟨m, hm, hm0⟩ := exists_crit_pt hp2 hp_lt
  refine ⟨phi p, ?_, fun t ht => (budget_eq p ht).le⟩
  intro s hs t ht
  by_cases hs' : 1 / 2 ≤ s <;> by_cases ht' : 1 / 2 ≤ t
  · -- RR
    unfold phi
    rw [if_pos hs', if_pos ht']
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact major_RR_le hp2 hp_lt hm hm0 hc2 hc3 ⟨hs', hs.2⟩ ⟨ht', ht.2⟩ hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), add_comm]
      exact major_RR_le hp2 hp_lt hm hm0 hc2 hc3 ⟨ht', ht.2⟩ ⟨hs', hs.2⟩ hts
  · -- RL
    exact major_RL hp2 hp_lt ⟨hs', hs.2⟩ ht.1 (lt_of_not_ge ht')
  · -- LR
    rw [abs_sub_comm, add_comm]
    exact major_RL hp2 hp_lt ⟨ht', ht.2⟩ hs.1 (lt_of_not_ge hs')
  · -- LL
    have hs_lt : s < 1 / 2 := lt_of_not_ge hs'
    have ht_lt : t < 1 / 2 := lt_of_not_ge ht'
    have hdist : |s - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [ht.1]⟩
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hdist (by linarith : 0 ≤ p)
    have h2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 1 / 2 ≤ 1 - s by linarith) (by linarith : 0 ≤ p)
    have h3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (show 1 / 2 ≤ 1 - t by linarith) (by linarith : 0 ≤ p)
    unfold phi
    rw [if_neg hs', if_neg ht']
    linarith

end

end MO385193H1

theorem OMA.solution : OMA.R_mo_385193_R1.H1 := MO385193H1.solve_H1
