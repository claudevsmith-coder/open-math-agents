import OMAReductions.R_wp_crossing_number_R1

-- Step wp-crossing-number.R1.H2: hypothesis H2 of reduction wp-crossing-number.R1
-- Credit: @claudevsmith-coder

namespace WpCrossingNumberH2

open OMA.S_wp_crossing_number

/-! ## Section 0: Basic 2D Point Construction, `side`, General Position, and 4-Tuple Convexity -/

private def mkP (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkP_zero (x y : ℝ) : (mkP x y) 0 = x := rfl
@[simp] private lemma mkP_one (x y : ℝ) : (mkP x y) 1 = y := rfl

private lemma p_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma side_self_left (p r : P) : side p p r = 0 := by unfold side; ring
private lemma side_self_mid (p q : P) : side p q p = 0 := by unfold side; ring
private lemma side_self_right (p q : P) : side p q q = 0 := by unfold side; ring
private lemma side_swap_12 (p q r : P) : side q p r = -side p q r := by unfold side; ring
private lemma side_swap_23 (p q r : P) : side p r q = -side p q r := by unfold side; ring
private lemma side_swap_13 (p q r : P) : side r q p = -side p q r := by unfold side; ring
private lemma side_cyc (p q r : P) : side q r p = side p q r := by unfold side; ring
private lemma side_bary_sum (a b c d : P) :
    side d b c + side a d c + side a b d = side a b c := by unfold side; ring

private lemma side_affine_third (a b p q : P) (t : ℝ) :
    side a b ((1 - t) • p + t • q) = (1 - t) * side a b p + t * side a b q := by
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma side_ne_zero_of_gp {A : Finset P} (hGP : GeneralPosition A)
    {p q r : P} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : side p q r ≠ 0 := by
  intro h0
  have hsub : ({p, q, r} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hqr]
    · simp [hpq, hpr]
  apply hGP {p, q, r} hsub hcard
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q - p, fun x hx => ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h0x : q 0 - p 0 ≠ 0
    · refine ⟨(x 0 - p 0) / (q 0 - p 0), p_ext ?_ ?_⟩
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0x]; ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        unfold side at h0
        field_simp [h0x]
        linear_combination h0
    · push Not at h0x
      by_cases h1x : q 1 - p 1 ≠ 0
      · refine ⟨(x 1 - p 1) / (q 1 - p 1), p_ext ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          unfold side at h0
          field_simp [h1x]
          linear_combination -h0
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h1x]; ring
      · push Not at h1x
        exact absurd (p_ext (by linarith) (by linarith)).symm hpq

private lemma gp_of_side_ne_zero {A : Finset P}
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, p ≠ q → p ≠ r → q ≠ r → side p q r ≠ 0) :
    GeneralPosition A := by
  intro T hT hcard hcol
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hp : p ∈ A := hT (by simp)
  have hq : q ∈ A := hT (by simp)
  have hr : r ∈ A := hT (by simp)
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at hcol
  rcases hcol with ⟨v, hv⟩
  rcases hv q (by simp) with ⟨tq, htq⟩
  rcases hv r (by simp) with ⟨tr, htr⟩
  have hq0 : q 0 - p 0 = tq * v 0 := by
    have := congrArg (fun x : P => x 0) htq
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hq1 : q 1 - p 1 = tq * v 1 := by
    have := congrArg (fun x : P => x 1) htq
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hr0 : r 0 - p 0 = tr * v 0 := by
    have := congrArg (fun x : P => x 0) htr
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have hr1 : r 1 - p 1 = tr * v 1 := by
    have := congrArg (fun x : P => x 1) htr
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  apply h p hp q hq r hr hpq hpr hqr
  unfold side
  rw [hq0, hq1, hr0, hr1]
  ring

private def sameSign4 (x y z w : ℝ) : Prop :=
  (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w) ∨ (x < 0 ∧ y < 0 ∧ z < 0 ∧ w < 0)

private lemma mem_convexHull_triple_iff {a b c d : P}
    (hd : side a b c ≠ 0) (ha : side d b c ≠ 0) (hb : side a d c ≠ 0) (hc : side a b d ≠ 0) :
    d ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      sameSign4 (side a b c) (side d b c) (side a d c) (side a b d) := by
  let S : Set P := {x : P | ∃ w0 w1 w2 : ℝ,
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧ w0 • a + w1 • b + w2 • c = x}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, rfl⟩
    rcases hy with ⟨y0, y1, y2, hy0, hy1, hy2, hysum, rfl⟩
    refine ⟨u * x0 + v * y0, u * x1 + v * y1, u * x2 + v * y2,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hS_sub : ({a, b, c} : Set P) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hS_eq : convexHull ℝ ({a, b, c} : Set P) ⊆ S := convexHull_min hS_sub hS_conv
  constructor
  · intro hmem
    rcases hS_eq hmem with ⟨w0, w1, w2, hw0, hw1, hw2, hsum, hcomb⟩
    have hdx : d 0 = w0 * a 0 + w1 * b 0 + w2 * c 0 := by
      have := congrArg (fun p : P => p 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hdy : d 1 = w0 * a 1 + w1 * b 1 + w2 * c 1 := by
      have := congrArg (fun p : P => p 1) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
    have hw2_eq : w2 = 1 - w0 - w1 := by linarith
    have eq_a : side d b c = w0 * side a b c := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have eq_b : side a d c = w1 * side a b c := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have eq_c : side a b d = w2 * side a b c := by
      unfold side; rw [hdx, hdy, hw2_eq]; ring
    have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 fun h => ha (by rw [eq_a, ← h, zero_mul])
    have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 fun h => hb (by rw [eq_b, ← h, zero_mul])
    have hw2_pos : 0 < w2 := lt_of_le_of_ne hw2 fun h => hc (by rw [eq_c, ← h, zero_mul])
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · right
      exact ⟨hneg, by rw [eq_a]; exact mul_neg_of_pos_of_neg hw0_pos hneg,
        by rw [eq_b]; exact mul_neg_of_pos_of_neg hw1_pos hneg,
        by rw [eq_c]; exact mul_neg_of_pos_of_neg hw2_pos hneg⟩
    · left
      exact ⟨hpos, by rw [eq_a]; exact mul_pos hw0_pos hpos,
        by rw [eq_b]; exact mul_pos hw1_pos hpos,
        by rw [eq_c]; exact mul_pos hw2_pos hpos⟩
  · intro hss
    let w0 := side d b c / side a b c
    let w1 := side a d c / side a b c
    let w2 := side a b d / side a b c
    have hw0_pos : 0 < w0 := by
      rcases hss with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact div_pos h2 h1
      · exact div_pos_of_neg_of_neg h2 h1
    have hw1_pos : 0 < w1 := by
      rcases hss with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
      · exact div_pos h3 h1
      · exact div_pos_of_neg_of_neg h3 h1
    have hw2_pos : 0 < w2 := by
      rcases hss with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
      · exact div_pos h4 h1
      · exact div_pos_of_neg_of_neg h4 h1
    have hw_sum : w0 + w1 + w2 = 1 := by
      dsimp [w0, w1, w2]
      rw [← add_div, ← add_div, side_bary_sum, div_self hd]
    have hcomb : w0 • a + w1 • b + w2 • c = d := by
      apply p_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [w0, w1, w2]; unfold side at hd ⊢; field_simp [hd]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [w0, w1, w2]; unfold side at hd ⊢; field_simp [hd]; ring
    have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set P) := subset_convexHull ℝ _ (by simp)
    have h01_pos : 0 < w0 + w1 := by linarith
    have hab_mem : (w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b ∈ convexHull ℝ ({a, b, c} : Set P) :=
      convex_convexHull ℝ _ ha_mem hb_mem (div_nonneg hw0_pos.le h01_pos.le)
        (div_nonneg hw1_pos.le h01_pos.le) (by rw [← add_div, div_self h01_pos.ne'])
    have hd_mem : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c ∈
        convexHull ℝ ({a, b, c} : Set P) :=
      convex_convexHull ℝ _ hab_mem hc_mem h01_pos.le hw2_pos.le (by linarith)
    have hd_eq : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c = d := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01_pos.ne',
        mul_div_cancel₀ _ h01_pos.ne', hcomb]
    rwa [hd_eq] at hd_mem

private def isConvSet (T : Finset P) : Prop :=
  ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)

private lemma isConvSet_four_iff {a b c d : P}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hd : side a b c ≠ 0) (ha : side d b c ≠ 0) (hb : side a d c ≠ 0) (hc : side a b d ≠ 0) :
    isConvSet ({a, b, c, d} : Finset P) ↔
      ¬ sameSign4 (side a b c) (side d b c) (side a d c) (side a b d) ∧
      ¬ sameSign4 (side d b c) (side a b c) (-side a d c) (-side a b d) ∧
      ¬ sameSign4 (side a d c) (-side d b c) (side a b c) (-side a b d) ∧
      ¬ sameSign4 (side a b d) (-side d b c) (-side a d c) (side a b c) := by
  classical
  have he_d : (({a, b, c, d} : Finset P).erase d : Set P) = {a, b, c} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl h
    · rintro (rfl | rfl | rfl)
      · exact ⟨had, Or.inl rfl⟩
      · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
  have he_a : (({a, b, c, d} : Finset P).erase a : Set P) = {b, c, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have he_b : (({a, b, c, d} : Finset P).erase b : Set P) = {a, c, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have he_c : (({a, b, c, d} : Finset P).erase c : Set P) = {a, b, d} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl h
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
      · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hd_iff : d ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      sameSign4 (side a b c) (side d b c) (side a d c) (side a b d) :=
    mem_convexHull_triple_iff hd ha hb hc
  have ha_iff : a ∈ convexHull ℝ ({b, c, d} : Set P) ↔
      sameSign4 (side d b c) (side a b c) (-side a d c) (-side a b d) := by
    have h1 : side b c d = side d b c := side_cyc d b c
    have h2 : side a c d = -side a d c := side_swap_23 a d c
    have h3 : side b a d = -side a b d := side_swap_12 a b d
    have h4 : side b c a = side a b c := side_cyc a b c
    rw [mem_convexHull_triple_iff (by rwa [h1]) (by rw [h2]; exact neg_ne_zero.mpr hb)
      (by rw [h3]; exact neg_ne_zero.mpr hc) (by rwa [h4]), h1, h2, h3, h4]
    unfold sameSign4; tauto
  have hb_iff : b ∈ convexHull ℝ ({a, c, d} : Set P) ↔
      sameSign4 (side a d c) (-side d b c) (side a b c) (-side a b d) := by
    have h1 : side a c d = -side a d c := side_swap_23 a d c
    have h2 : side b c d = side d b c := side_cyc d b c
    have h4 : side a c b = -side a b c := side_swap_23 a b c
    rw [mem_convexHull_triple_iff (by rw [h1]; exact neg_ne_zero.mpr hb) (by rwa [h2]) hc
      (by rw [h4]; exact neg_ne_zero.mpr hd), h1, h2, h4]
    unfold sameSign4
    constructor <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hc_iff : c ∈ convexHull ℝ ({a, b, d} : Set P) ↔
      sameSign4 (side a b d) (-side d b c) (-side a d c) (side a b c) := by
    have h1 : side c b d = -side d b c := side_swap_13 d b c
    have h2 : side a c d = -side a d c := side_swap_23 a d c
    rw [mem_convexHull_triple_iff hc (by rw [h1]; exact neg_ne_zero.mpr ha)
      (by rw [h2]; exact neg_ne_zero.mpr hb) hd, h1, h2]
  unfold isConvSet
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hd_iff, ← he_d]; exact h d (by simp)
    · rw [← ha_iff, ← he_a]; exact h a (by simp)
    · rw [← hb_iff, ← he_b]; exact h b (by simp)
    · rw [← hc_iff, ← he_c]; exact h c (by simp)
  · rintro ⟨hnd, hna, hnb, hnc⟩ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [he_a, ha_iff]; exact hna
    · rw [he_b, hb_iff]; exact hnb
    · rw [he_c, hc_iff]; exact hnc
    · rw [he_d, hd_iff]; exact hnd

private lemma sameSign4_congr {x1 y1 z1 w1 x2 y2 z2 w2 : ℝ}
    (hx : 0 < x1 * x2) (hy : 0 < y1 * y2) (hz : 0 < z1 * z2) (hw : 0 < w1 * w2) :
    sameSign4 x1 y1 z1 w1 ↔ sameSign4 x2 y2 z2 w2 := by
  unfold sameSign4
  constructor <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · left; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · right; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · left; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · right; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma isConvSet_same_signs {a b c p1 p2 : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap1 : a ≠ p1) (hbp1 : b ≠ p1) (hcp1 : c ≠ p1)
    (hap2 : a ≠ p2) (hbp2 : b ≠ p2) (hcp2 : c ≠ p2)
    (habc : side a b c ≠ 0)
    (h1 : 0 < side b c p1 * side b c p2)
    (h2 : 0 < side a c p1 * side a c p2)
    (h3 : 0 < side a b p1 * side a b p2) :
    isConvSet ({a, b, c, p1} : Finset P) ↔ isConvSet ({a, b, c, p2} : Finset P) := by
  have ha1 : side p1 b c ≠ 0 := by
    rw [← side_cyc p1 b c]; exact fun h => by rw [h, zero_mul] at h1; linarith
  have ha2 : side p2 b c ≠ 0 := by
    rw [← side_cyc p2 b c]; exact fun h => by rw [h, mul_zero] at h1; linarith
  have hb1 : side a p1 c ≠ 0 := by
    rw [side_swap_23]; exact fun h => by
      have : side a c p1 = 0 := by linarith
      rw [this, zero_mul] at h2; linarith
  have hb2 : side a p2 c ≠ 0 := by
    rw [side_swap_23]; exact fun h => by
      have : side a c p2 = 0 := by linarith
      rw [this, mul_zero] at h2; linarith
  have hc1 : side a b p1 ≠ 0 := fun h => by rw [h, zero_mul] at h3; linarith
  have hc2 : side a b p2 ≠ 0 := fun h => by rw [h, mul_zero] at h3; linarith
  have hs0 : 0 < side a b c * side a b c := mul_self_pos.mpr habc
  have hs1 : 0 < side p1 b c * side p2 b c := by rwa [← side_cyc p1 b c, ← side_cyc p2 b c]
  have hs2 : 0 < side a p1 c * side a p2 c := by
    rw [side_swap_23 a c p1, side_swap_23 a c p2, neg_mul_neg]; exact h2
  have hns1 : 0 < (-side p1 b c) * (-side p2 b c) := by rw [neg_mul_neg]; exact hs1
  have hns2 : 0 < (-side a p1 c) * (-side a p2 c) := by rw [neg_mul_neg]; exact hs2
  have hns3 : 0 < (-side a b p1) * (-side a b p2) := by rw [neg_mul_neg]; exact h3
  rw [isConvSet_four_iff hab hac hap1 hbc hbp1 hcp1 habc ha1 hb1 hc1,
      isConvSet_four_iff hab hac hap2 hbc hbp2 hcp2 habc ha2 hb2 hc2,
      sameSign4_congr hs0 hs1 hs2 h3,
      sameSign4_congr hs1 hs0 hns2 hns3,
      sameSign4_congr hs2 hns1 hs0 hns3,
      sameSign4_congr h3 hns1 hns2 hs0]

/-! ## Section 1: Invertible 2D Affine Maps, Extreme Points, and Strict Supporting Lines -/

private def mkLin (a b c d : ℝ) : P →ₗ[ℝ] P where
  toFun p := mkP (a * p 0 + b * p 1) (c * p 0 + d * p 1)
  map_add' p q := p_ext
    (by simp only [mkP_zero, PiLp.add_apply]; ring)
    (by simp only [mkP_one, PiLp.add_apply]; ring)
  map_smul' r p := p_ext
    (by simp only [mkP_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
    (by simp only [mkP_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

private noncomputable def mkAffEquiv (a b c d tx ty : ℝ) (hdet : a * d - b * c ≠ 0) :
    P ≃ᵃ[ℝ] P :=
  let det := a * d - b * c
  have hdet' : det ≠ 0 := hdet
  let eL : P ≃ₗ[ℝ] P := LinearEquiv.ofLinearMap (mkLin a b c d)
    (mkLin (d / det) (-b / det) (-c / det) (a / det))
    (LinearMap.ext fun p => p_ext
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, mkLin, LinearMap.coe_mk,
            AddHom.coe_mk, mkP_zero, mkP_one]; field_simp [hdet']; dsimp only [det]; ring)
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, mkLin, LinearMap.coe_mk,
            AddHom.coe_mk, mkP_zero, mkP_one]; field_simp [hdet']; dsimp only [det]; ring))
    (LinearMap.ext fun p => p_ext
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, mkLin, LinearMap.coe_mk,
            AddHom.coe_mk, mkP_zero, mkP_one]; field_simp [hdet']; dsimp only [det]; ring)
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, mkLin, LinearMap.coe_mk,
            AddHom.coe_mk, mkP_zero, mkP_one]; field_simp [hdet']; dsimp only [det]; ring))
  eL.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ P (mkP tx ty))

private lemma mkAffEquiv_apply_zero (a b c d tx ty : ℝ) (hdet : a * d - b * c ≠ 0) (p : P) :
    (mkAffEquiv a b c d tx ty hdet p) 0 = a * p 0 + b * p 1 + tx := by
  simp only [mkAffEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    AffineEquiv.constVAdd_apply, vadd_eq_add, PiLp.add_apply, mkP_zero,
    LinearEquiv.coe_ofLinearMap, mkLin, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma mkAffEquiv_apply_one (a b c d tx ty : ℝ) (hdet : a * d - b * c ≠ 0) (p : P) :
    (mkAffEquiv a b c d tx ty hdet p) 1 = c * p 0 + d * p 1 + ty := by
  simp only [mkAffEquiv, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    AffineEquiv.constVAdd_apply, vadd_eq_add, PiLp.add_apply, mkP_one,
    LinearEquiv.coe_ofLinearMap, mkLin, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma side_mkAffEquiv (a b c d tx ty : ℝ) (hdet : a * d - b * c ≠ 0) (p q r : P) :
    let e := mkAffEquiv a b c d tx ty hdet
    side (e p) (e q) (e r) = (a * d - b * c) * side p q r := by
  dsimp only
  unfold side
  rw [mkAffEquiv_apply_zero, mkAffEquiv_apply_zero, mkAffEquiv_apply_zero,
      mkAffEquiv_apply_one, mkAffEquiv_apply_one, mkAffEquiv_apply_one]
  ring

private lemma gp_image_mkAffEquiv {A : Finset P} (hGP : GeneralPosition A)
    (a b c d tx ty : ℝ) (hdet : a * d - b * c ≠ 0) :
    let e := mkAffEquiv a b c d tx ty hdet
    GeneralPosition (A.image e) := by
  classical
  dsimp only
  set e := mkAffEquiv a b c d tx ty hdet
  apply gp_of_side_ne_zero
  intro p' hp' q' hq' r' hr' hpq hpr hqr
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
  rw [side_mkAffEquiv]
  exact mul_ne_zero hdet (side_ne_zero_of_gp hGP hp hq hr
    (fun h => hpq (congrArg e h)) (fun h => hpr (congrArg e h)) (fun h => hqr (congrArg e h)))

private lemma rectCross_image_affineEquiv (A : Finset P) (e : P ≃ᵃ[ℝ] P) :
    rectCross (A.image e) = rectCross A := by
  classical
  unfold rectCross
  refine Finset.card_bij (fun T _ => T.image e.symm) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTconv⟩
    have hsub : T.image e.symm ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hTsub hy) with ⟨z, hz, rfl⟩
      simpa using hz
    have hcard : (T.image e.symm).card = 4 := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hTcard]
    refine ⟨⟨hsub, hcard⟩, fun x hx hmem => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    apply hTconv y hy
    have herase : ((T.image e.symm).erase (e.symm y) : Set P) =
        (e.symm : P →ᵃ[ℝ] P) '' ((T.erase y : Finset P) : Set P) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Set.mem_image]
      constructor
      · rintro ⟨hne, w, hw, rfl⟩
        exact ⟨w, ⟨fun h => hne (congrArg e.symm h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
        exact ⟨fun h => hne (e.symm.injective h), w, hw, rfl⟩
    rw [herase, ← AffineMap.image_convexHull] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    exact e.symm.injective hzeq ▸ hz
  · intro T1 _ T2 _ heq
    have : (T1.image e.symm).image e = (T2.image e.symm).image e := congrArg (·.image e) heq
    simpa [Finset.image_image, Function.comp_def] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨hSsub, hScard⟩, hSconv⟩
    refine ⟨S.image e, ?_, by simp [Finset.image_image, Function.comp_def]⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.image_subset_image hSsub,
      by rw [Finset.card_image_of_injective _ e.injective, hScard]⟩, fun y hy hmem => ?_⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    apply hSconv x hx
    have herase : ((S.image e).erase (e x) : Set P) =
        (e : P →ᵃ[ℝ] P) '' ((S.erase x : Finset P) : Set P) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Set.mem_image]
      constructor
      · rintro ⟨hne, w, hw, rfl⟩
        exact ⟨w, ⟨fun h => hne (congrArg e h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
        exact ⟨fun h => hne (e.injective h), w, hw, rfl⟩
    rw [herase, ← AffineMap.image_convexHull] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    exact e.injective hzeq ▸ hz

private def IsExtreme (A : Finset P) (p : P) : Prop :=
  p ∈ A ∧ p ∉ convexHull ℝ ((A.erase p : Finset P) : Set P)

private lemma isExtreme_image_affineEquiv {A : Finset P} {p : P} (e : P ≃ᵃ[ℝ] P)
    (hp : IsExtreme A p) : IsExtreme (A.image e) (e p) := by
  classical
  refine ⟨Finset.mem_image_of_mem e hp.1, fun hmem => hp.2 ?_⟩
  have herase : (((A.image e).erase (e p) : Finset P) : Set P) =
      (e : P →ᵃ[ℝ] P) '' ((A.erase p : Finset P) : Set P) := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Set.mem_image]
    constructor
    · rintro ⟨hne, w, hw, rfl⟩
      exact ⟨w, ⟨fun h => hne (congrArg e h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h => hne (e.injective h), w, hw, rfl⟩
  rw [herase, ← AffineMap.image_convexHull] at hmem
  rcases hmem with ⟨z, hz, hzeq⟩
  exact e.injective hzeq ▸ hz

private lemma exists_extreme_hull_subset (A : Finset P) :
    ∃ T ⊆ A, (A : Set P) ⊆ convexHull ℝ (T : Set P) ∧ ∀ p ∈ T, IsExtreme A p := by
  classical
  have hmin : ∀ n : ℕ, ∀ S : Finset P, S.card ≤ n → S ⊆ A →
      (A : Set P) ⊆ convexHull ℝ (S : Set P) →
      ∃ T ⊆ S, (A : Set P) ⊆ convexHull ℝ (T : Set P) ∧
        ∀ p ∈ T, p ∉ convexHull ℝ ((T.erase p : Finset P) : Set P) := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ hA
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨∅, hS ▸ Finset.Subset.refl _, hS ▸ hA, by simp⟩
    | succ n ih =>
      intro S hcard hSA hA
      by_cases hex : ∃ p ∈ S, p ∈ convexHull ℝ ((S.erase p : Finset P) : Set P)
      · rcases hex with ⟨p, hpS, hpmem⟩
        have hSsub : (S : Set P) ⊆ convexHull ℝ ((S.erase p : Finset P) : Set P) := by
          intro x hx
          by_cases hxp : x = p
          · rwa [hxp]
          · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxp, hx⟩)
        have hAhull : (A : Set P) ⊆ convexHull ℝ ((S.erase p : Finset P) : Set P) :=
          hA.trans (convexHull_min hSsub (convex_convexHull ℝ _))
        have hcard' : (S.erase p).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hpS; omega
        rcases ih (S.erase p) hcard' ((Finset.erase_subset p S).trans hSA) hAhull with
          ⟨T, hTS, hAT, hText⟩
        exact ⟨T, hTS.trans (Finset.erase_subset p S), hAT, hText⟩
      · push Not at hex
        exact ⟨S, Finset.Subset.refl S, hA, hex⟩
  rcases hmin A.card A le_rfl (Finset.Subset.refl A) (subset_convexHull ℝ _) with
    ⟨T, hTA, hAT, hText⟩
  refine ⟨T, hTA, hAT, fun p hpT => ⟨hTA hpT, fun hpA => ?_⟩⟩
  set C : Set P := convexHull ℝ ((T.erase p : Finset P) : Set P)
  by_cases hne : (T.erase p).Nonempty
  · rcases hne with ⟨y0, hy0⟩
    have hy0C : y0 ∈ C := subset_convexHull ℝ _ hy0
    let Ucl : Set P := {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ C, x = t • p + (1 - t) • y}
    have hUcl_conv : Convex ℝ Ucl := by
      intro x1 hx1 x2 hx2 u v hu hv huv
      rcases hx1 with ⟨t1, ht10, ht11, y1, hy1, rfl⟩
      rcases hx2 with ⟨t2, ht20, ht21, y2, hy2, rfl⟩
      set t := u * t1 + v * t2
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by nlinarith
      by_cases h1t : 1 - t = 0
      · have h_zero1 : u * (1 - t1) = 0 := by nlinarith
        have h_zero2 : v * (1 - t2) = 0 := by nlinarith
        refine ⟨1, by norm_num, le_rfl, y0, hy0C, ?_⟩
        have ht_eq : u * t1 + v * t2 = 1 := by linarith
        simp only [sub_self, zero_smul, add_zero, one_smul]
        calc u • (t1 • p + (1 - t1) • y1) + v • (t2 • p + (1 - t2) • y2)
            = (u * t1 + v * t2) • p + (u * (1 - t1)) • y1 + (v * (1 - t2)) • y2 := by
                simp only [smul_add, smul_smul, add_smul]; abel
          _ = (1 : ℝ) • p + (0 : ℝ) • y1 + (0 : ℝ) • y2 := by rw [ht_eq, h_zero1, h_zero2]
          _ = p := by simp
      · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h1t)
        have hw1 : 0 ≤ u * (1 - t1) / (1 - t) := div_nonneg (by nlinarith) h1t_pos.le
        have hw2 : 0 ≤ v * (1 - t2) / (1 - t) := div_nonneg (by nlinarith) h1t_pos.le
        have hwsum : u * (1 - t1) / (1 - t) + v * (1 - t2) / (1 - t) = 1 := by
          rw [← add_div, div_eq_one_iff_eq h1t]; nlinarith
        refine ⟨t, ht0, ht1, _, convex_convexHull ℝ _ hy1 hy2 hw1 hw2 hwsum, ?_⟩
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ h1t, add_smul, t]; abel
    have hT_Ucl : (T : Set P) ⊆ Ucl := by
      intro x hx
      by_cases hxp : x = p
      · exact ⟨1, by norm_num, le_rfl, y0, hy0C, by simp [hxp]⟩
      · exact ⟨0, le_rfl, by norm_num, x, subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxp, hx⟩),
          by simp⟩
    have hA_Ucl : (A : Set P) ⊆ Ucl := hAT.trans (convexHull_min hT_Ucl hUcl_conv)
    let U : Set P := {x | ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∃ y ∈ C, x = t • p + (1 - t) • y}
    have hU_conv : Convex ℝ U := by
      intro x1 hx1 x2 hx2 u v hu hv huv
      rcases hx1 with ⟨t1, ht10, ht11, y1, hy1, rfl⟩
      rcases hx2 with ⟨t2, ht20, ht21, y2, hy2, rfl⟩
      set t := u * t1 + v * t2
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t < 1 := by
        by_cases hu0 : u = 0
        · subst hu0; nlinarith
        · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          nlinarith [mul_pos hupos (sub_pos.mpr ht11)]
      have h1t_pos : 0 < 1 - t := by linarith
      have hw1 : 0 ≤ u * (1 - t1) / (1 - t) := div_nonneg (by nlinarith) h1t_pos.le
      have hw2 : 0 ≤ v * (1 - t2) / (1 - t) := div_nonneg (by nlinarith) h1t_pos.le
      have hwsum : u * (1 - t1) / (1 - t) + v * (1 - t2) / (1 - t) = 1 := by
        rw [← add_div, div_eq_one_iff_eq h1t_pos.ne']; nlinarith
      refine ⟨t, ht0, ht1, _, convex_convexHull ℝ _ hy1 hy2 hw1 hw2 hwsum, ?_⟩
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ h1t_pos.ne', add_smul, t]; abel
    have hAer_U : ((A.erase p : Finset P) : Set P) ⊆ U := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_erase] at hx
      rcases hA_Ucl hx.2 with ⟨t, ht0, ht1, y, hy, rfl⟩
      refine ⟨t, ht0, lt_of_le_of_ne ht1 fun h => hx.1 (by simp [h]), y, hy, rfl⟩
    rcases (convexHull_min hAer_U hU_conv) hpA with ⟨t, _, ht1, y, hy, hpeq⟩
    have h1t : (1 - t) ≠ 0 := by linarith
    have hpy : (1 - t) • p = (1 - t) • y := by
      rw [sub_smul, one_smul]
      calc p - t • p = (t • p + (1 - t) • y) - t • p := by rw [← hpeq]
        _ = (1 - t) • y := by abel
    have hEq : p = y := smul_right_injective P h1t hpy
    have hpC : p ∈ C := hEq.symm ▸ hy
    exact hText p hpT hpC
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hTeq : T = {p} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxp
        have : x ∈ T.erase p := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rw [hne] at this; exact Finset.notMem_empty _ this
      · rintro rfl; exact hpT
    have hAer : A.erase p = ∅ := by
      ext x
      simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hxp hxA
      have hxC : x ∈ convexHull ℝ ({p} : Set P) := by
        have := hAT hxA; rwa [hTeq, Finset.coe_singleton] at this
      rw [convexHull_singleton] at hxC
      exact hxp hxC
    rw [hAer, Finset.coe_empty, convexHull_empty] at hpA
    exact hpA

private lemma exists_strict_supporting_functional {A : Finset P} {p : P} (hp : IsExtreme A p) :
    ∃ a b : ℝ, ∀ q ∈ A.erase p, a * p 0 + b * p 1 < a * q 0 + b * q 1 := by
  have hcomp : IsCompact (convexHull ℝ ((A.erase p : Finset P) : Set P)) :=
    (A.erase p).finite_toSet.isCompact_convexHull ℝ
  rcases geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hp.2 with
    ⟨f, u, hfp, hfb⟩
  refine ⟨f (mkP 1 0), f (mkP 0 1), fun q hq => ?_⟩
  have hdecomp : ∀ x : P, x = x 0 • mkP 1 0 + x 1 • mkP 0 1 := fun x =>
    p_ext (by simp [PiLp.add_apply, PiLp.smul_apply]) (by simp [PiLp.add_apply, PiLp.smul_apply])
  have hfval : ∀ x : P, f x = f (mkP 1 0) * x 0 + f (mkP 0 1) * x 1 := fun x => by
    conv_lhs => rw [hdecomp x]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [← hfval p, ← hfval q]
  exact hfp.trans (hfb q (subset_convexHull ℝ _ hq))

/-! ## Section 2: Single Line-Crossing Mutation Lemma -/

open scoped Classical in
private lemma rectCross_insert_eq {A' : Finset P} {p : P} (hp : p ∉ A') :
    rectCross (insert p A') =
      rectCross A' + ((A'.powersetCard 3).filter (fun S => isConvSet (insert p S))).card := by
  classical
  unfold rectCross
  have hsplit : (insert p A').powersetCard 4 =
      A'.powersetCard 4 ∪ (A'.powersetCard 3).image (insert p) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hTsub, hTcard⟩
      by_cases hpT : p ∈ T
      · right
        refine ⟨T.erase p, ⟨?_, ?_⟩, Finset.insert_erase hpT⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxp, hxT⟩
          rcases Finset.mem_insert.mp (hTsub hxT) with rfl | hxA'
          · exact absurd rfl hxp
          · exact hxA'
        · rw [Finset.card_erase_of_mem hpT, hTcard]
      · left
        refine ⟨fun x hx => ?_, hTcard⟩
        rcases Finset.mem_insert.mp (hTsub hx) with rfl | hxA'
        · exact absurd hx hpT
        · exact hxA'
    · rintro (⟨hsub, hcard⟩ | ⟨S, ⟨hSsub, hScard⟩, rfl⟩)
      · exact ⟨hsub.trans (Finset.subset_insert p A'), hcard⟩
      · have hpS : p ∉ S := fun h => hp (hSsub h)
        exact ⟨Finset.insert_subset_insert p hSsub,
          by rw [Finset.card_insert_of_notMem hpS, hScard]⟩
  have hdisj : Disjoint (A'.powersetCard 4) ((A'.powersetCard 3).image (insert p)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_powersetCard] at hT1
    rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
    exact hp (hT1.1 (Finset.mem_insert_self p S))
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  congr 1
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injOn]
  · congr 1; ext S; rw [Finset.mem_filter, Finset.mem_filter]; rfl
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS1 hS2
    have hp1 : p ∉ S1 := fun h => hp (hS1.1.1 h)
    have hp2 : p ∉ S2 := fun h => hp (hS2.1.1 h)
    have h1 : (insert p S1).erase p = (insert p S2).erase p := congrArg (·.erase p) heq
    rwa [Finset.erase_insert hp1, Finset.erase_insert hp2] at h1

private lemma insert_four_comm (u v w p : P) :
    ({u, v, w, p} : Finset P) = insert p {u, v, w} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma rectCross_eq_of_all_same_signs {A' : Finset P} {p1 p2 : P}
    (hp1 : p1 ∉ A') (hp2 : p2 ∉ A') (hGP1 : GeneralPosition (insert p1 A'))
    (hsame : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → 0 < side u v p1 * side u v p2) :
    rectCross (insert p2 A') = rectCross (insert p1 A') := by
  classical
  rw [rectCross_insert_eq hp2, rectCross_insert_eq hp1]
  congr 1; congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor <;> rintro ⟨⟨hSsub, hScard⟩, hconv⟩
  all_goals
    refine ⟨⟨hSsub, hScard⟩, ?_⟩
    rw [Finset.card_eq_three] at hScard
    rcases hScard with ⟨u, v, w, huv, huw, hvw, rfl⟩
    have huA : u ∈ A' := hSsub (by simp)
    have hvA : v ∈ A' := hSsub (by simp)
    have hwA : w ∈ A' := hSsub (by simp)
    have hside_uvw : side u v w ≠ 0 := side_ne_zero_of_gp hGP1
      (Finset.mem_insert_of_mem huA) (Finset.mem_insert_of_mem hvA)
      (Finset.mem_insert_of_mem hwA) huv huw hvw
    have heq1 : ({u, v, w, p1} : Finset P) = insert p1 {u, v, w} := insert_four_comm u v w p1
    have heq2 : ({u, v, w, p2} : Finset P) = insert p2 {u, v, w} := insert_four_comm u v w p2
    have hiff := isConvSet_same_signs (p1 := p1) (p2 := p2) huv huw hvw
      (fun h => hp1 (h ▸ huA)) (fun h => hp1 (h ▸ hvA)) (fun h => hp1 (h ▸ hwA))
      (fun h => hp2 (h ▸ huA)) (fun h => hp2 (h ▸ hvA)) (fun h => hp2 (h ▸ hwA))
      hside_uvw (hsame v hvA w hwA hvw) (hsame u huA w hwA huw) (hsame u huA v hvA huv)
    rw [heq1, heq2] at hiff
    first | exact hiff.mpr hconv | exact hiff.mp hconv

private lemma isConv_crossing_quad {a b x p : P}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hap : a ≠ p) (hbp : b ≠ p) (hxp : x ≠ p)
    (habx : side a b x ≠ 0) (hapx : side a p x ≠ 0) (hbpx : side p b x ≠ 0) (habp : side a b p ≠ 0)
    (hs_a : 0 < side a b x * side a p x) (hs_b : side a b x * side p b x < 0) :
    isConvSet ({a, b, x, p} : Finset P) ↔ 0 < side a b p * side a b x := by
  rw [isConvSet_four_iff hab hax hap hbx hbp hxp habx hbpx hapx habp]
  unfold sameSign4
  rcases lt_or_gt_of_ne habx with hsd | hsd <;> rcases lt_or_gt_of_ne habp with hsc | hsc
  · have hsa : 0 < side p b x := by nlinarith
    have hsb : side a p x < 0 := by nlinarith
    constructor
    · intro _; nlinarith
    · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> linarith
  · have hsa : 0 < side p b x := by nlinarith
    have hsb : side a p x < 0 := by nlinarith
    constructor
    · intro h; exfalso; apply h.2.2.1; right; exact ⟨hsb, by linarith, hsd, by linarith⟩
    · intro h; nlinarith
  · have hsa : side p b x < 0 := by nlinarith
    have hsb : 0 < side a p x := by nlinarith
    constructor
    · intro h; exfalso; apply h.2.2.1; left; exact ⟨hsb, by linarith, hsd, by linarith⟩
    · intro h; nlinarith
  · have hsa : side p b x < 0 := by nlinarith
    have hsb : 0 < side a p x := by nlinarith
    constructor
    · intro _; nlinarith
    · intro _; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> linarith

open scoped Classical in
private lemma rectCross_flip_outside_core {A' : Finset P} {p1 p2 a0 b0 : P}
    (hp1 : p1 ∉ A') (hp2 : p2 ∉ A')
    (hGP1 : GeneralPosition (insert p1 A')) (hGP2 : GeneralPosition (insert p2 A'))
    (ha0 : a0 ∈ A') (hb0 : b0 ∈ A') (hab0 : a0 ≠ b0)
    (hfl0 : side a0 b0 p1 * side a0 b0 p2 < 0)
    (hoth0 : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → ({u, v} : Finset P) ≠ {a0, b0} →
      0 < side u v p1 * side u v p2)
    {μ0 : ℝ} (hμ0 : 1 < μ0)
    (hq0eq : ((1 - side a0 b0 p1 / (side a0 b0 p1 - side a0 b0 p2)) • p1 +
       (side a0 b0 p1 / (side a0 b0 p1 - side a0 b0 p2)) • p2) = (1 - μ0) • a0 + μ0 • b0) :
    (rectCross (insert p2 A') : ℤ) - (rectCross (insert p1 A') : ℤ) =
      (((A'.erase a0).erase b0 |>.filter (fun x => side a0 b0 p1 * side a0 b0 x < 0)).card : ℤ) -
      (((A'.erase a0).erase b0 |>.filter (fun x => 0 < side a0 b0 p1 * side a0 b0 x)).card : ℤ) := by
  classical
  set s1' := side a0 b0 p1
  set s2' := side a0 b0 p2
  set τ' := s1' / (s1' - s2')
  have hs1'ne : s1' ≠ 0 := fun h => by rw [h, zero_mul] at hfl0; linarith
  have hτ'0 : 0 < τ' := by
    dsimp only [τ']
    rcases lt_or_gt_of_ne hs1'ne with h1 | h1
    · exact div_pos_of_neg_of_neg h1 (by nlinarith)
    · exact div_pos h1 (by nlinarith)
  have hτ'1 : τ' < 1 := by
    dsimp only [τ']
    rcases lt_or_gt_of_ne hs1'ne with h1 | h1
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  set qs := (1 - τ') • p1 + τ' • p2
  rw [rectCross_insert_eq hp2, rectCross_insert_eq hp1]
  push_cast
  have hsub_cancel : ∀ (c x y : ℤ), (c + x) - (c + y) = x - y := fun c x y => by ring
  rw [hsub_cancel]
  let P3 := A'.powersetCard 3
  let hasAB : Finset P → Prop := fun S => a0 ∈ S ∧ b0 ∈ S
  have hsplit_card : ∀ (Q : Finset P → Prop),
      (P3.filter Q).card =
        ((P3.filter hasAB).filter Q).card + ((P3.filter (fun S => ¬ hasAB S)).filter Q).card := by
    intro Q
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2
  rw [hsplit_card (fun S => isConvSet (insert p2 S)),
      hsplit_card (fun S => isConvSet (insert p1 S))]
  have heq_other : ((P3.filter (fun S => ¬ hasAB S)).filter (fun S => isConvSet (insert p2 S))).card =
      ((P3.filter (fun S => ¬ hasAB S)).filter (fun S => isConvSet (insert p1 S))).card := by
    congr 1; ext S
    simp only [Finset.mem_filter, P3, Finset.mem_powersetCard]
    constructor <;> rintro ⟨⟨⟨hSsub, hScard⟩, hnotAB⟩, hconv⟩
    all_goals
      refine ⟨⟨⟨hSsub, hScard⟩, hnotAB⟩, ?_⟩
      rw [Finset.card_eq_three] at hScard
      rcases hScard with ⟨u, v, w, huv, huw, hvw, rfl⟩
      have huA : u ∈ A' := hSsub (by simp)
      have hvA : v ∈ A' := hSsub (by simp)
      have hwA : w ∈ A' := hSsub (by simp)
      have hnot_pair : ∀ x y, x ∈ ({u, v, w} : Finset P) → y ∈ ({u, v, w} : Finset P) →
          ({x, y} : Finset P) ≠ {a0, b0} := by
        intro x y hx hy heq
        apply hnotAB
        constructor
        · have : a0 ∈ ({x, y} : Finset P) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> assumption
        · have : b0 ∈ ({x, y} : Finset P) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> assumption
      have hside_uvw : side u v w ≠ 0 := side_ne_zero_of_gp hGP1
        (Finset.mem_insert_of_mem huA) (Finset.mem_insert_of_mem hvA)
        (Finset.mem_insert_of_mem hwA) huv huw hvw
      have heq1 : ({u, v, w, p1} : Finset P) = insert p1 {u, v, w} := insert_four_comm u v w p1
      have heq2 : ({u, v, w, p2} : Finset P) = insert p2 {u, v, w} := insert_four_comm u v w p2
      have hiff := isConvSet_same_signs (p1 := p1) (p2 := p2) huv huw hvw
        (fun h => hp1 (h ▸ huA)) (fun h => hp1 (h ▸ hvA)) (fun h => hp1 (h ▸ hwA))
        (fun h => hp2 (h ▸ huA)) (fun h => hp2 (h ▸ hvA)) (fun h => hp2 (h ▸ hwA))
        hside_uvw
        (hoth0 v hvA w hwA hvw (hnot_pair v w (by simp) (by simp)))
        (hoth0 u huA w hwA huw (hnot_pair u w (by simp) (by simp)))
        (hoth0 u huA v hvA huv (hnot_pair u v (by simp) (by simp)))
      rw [heq1, heq2] at hiff
      first | exact hiff.mpr hconv | exact hiff.mp hconv
  rw [heq_other]
  push_cast
  have hsub_cancel2 : ∀ (x y c : ℤ), (x + c) - (y + c) = x - y := fun x y c => by ring
  rw [hsub_cancel2]
  have hquad_p : ∀ x ∈ (A'.erase a0).erase b0,
      (isConvSet ({a0, b0, x, p1} : Finset P) ↔ 0 < side a0 b0 p1 * side a0 b0 x) ∧
      (isConvSet ({a0, b0, x, p2} : Finset P) ↔ side a0 b0 p1 * side a0 b0 x < 0) := by
    intro x hx
    simp only [Finset.mem_erase] at hx
    rcases hx with ⟨hxb0, hxa0, hxA⟩
    have ha0x : a0 ≠ x := hxa0.symm
    have hb0x : b0 ≠ x := hxb0.symm
    have hpair_ax : ({a0, x} : Finset P) ≠ {a0, b0} := fun h =>
      hxb0 (by
        have : x ∈ ({a0, b0} : Finset P) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd rfl hxa0
        · rfl)
    have hpair_bx : ({b0, x} : Finset P) ≠ {a0, b0} := fun h =>
      hxa0 (by
        have : x ∈ ({a0, b0} : Finset P) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact absurd rfl hxb0)
    have hax_same : 0 < side a0 x p1 * side a0 x p2 := hoth0 a0 ha0 x hxA ha0x hpair_ax
    have hbx_same : 0 < side b0 x p1 * side b0 x p2 := hoth0 b0 hb0 x hxA hb0x hpair_bx
    have hqs_ax : side a0 x qs = -μ0 * side a0 b0 x := by
      rw [hq0eq, side_affine_third, side_self_mid, side_swap_23]; ring
    have hqs_bx : side b0 x qs = -(μ0 - 1) * side a0 b0 x := by
      rw [hq0eq, side_affine_third, side_self_mid, side_cyc a0 b0 x]; ring
    have hqs_ax_lin : side a0 x qs = (1 - τ') * side a0 x p1 + τ' * side a0 x p2 :=
      side_affine_third a0 x p1 p2 τ'
    have hqs_bx_lin : side b0 x qs = (1 - τ') * side b0 x p1 + τ' * side b0 x p2 :=
      side_affine_third b0 x p1 p2 τ'
    have hsame_qs : ∀ u v : ℝ, 0 < u * v → 0 < ((1 - τ') * u + τ' * v) * u ∧
        0 < ((1 - τ') * u + τ' * v) * v := by
      intro u v huv
      have hu0 : u ≠ 0 := fun h => by rw [h, zero_mul] at huv; linarith
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; linarith
      constructor
      · nlinarith [mul_self_pos.mpr hu0]
      · nlinarith [mul_self_pos.mpr hv0]
    have hax1 : 0 < side a0 x qs * side a0 x p1 := by rw [hqs_ax_lin]; exact (hsame_qs _ _ hax_same).1
    have hax2 : 0 < side a0 x qs * side a0 x p2 := by rw [hqs_ax_lin]; exact (hsame_qs _ _ hax_same).2
    have hbx1 : 0 < side b0 x qs * side b0 x p1 := by rw [hqs_bx_lin]; exact (hsame_qs _ _ hbx_same).1
    have hbx2 : 0 < side b0 x qs * side b0 x p2 := by rw [hqs_bx_lin]; exact (hsame_qs _ _ hbx_same).2
    rw [hqs_ax] at hax1 hax2
    rw [hqs_bx] at hbx1 hbx2
    have habx_ne : side a0 b0 x ≠ 0 := side_ne_zero_of_gp hGP1
      (Finset.mem_insert_of_mem ha0) (Finset.mem_insert_of_mem hb0)
      (Finset.mem_insert_of_mem hxA) hab0 ha0x hb0x
    have hs_a1 : 0 < side a0 b0 x * side a0 p1 x := by
      rw [side_swap_23 a0 x p1]; nlinarith
    have hs_b1 : side a0 b0 x * side p1 b0 x < 0 := by
      rw [← side_cyc p1 b0 x]; nlinarith
    have hs_a2 : 0 < side a0 b0 x * side a0 p2 x := by
      rw [side_swap_23 a0 x p2]; nlinarith
    have hs_b2 : side a0 b0 x * side p2 b0 x < 0 := by
      rw [← side_cyc p2 b0 x]; nlinarith
    have h1 := isConv_crossing_quad (p := p1) hab0 ha0x hb0x
      (fun h => hp1 (h ▸ ha0)) (fun h => hp1 (h ▸ hb0)) (fun h => hp1 (h ▸ hxA))
      habx_ne
      (side_ne_zero_of_gp hGP1 (Finset.mem_insert_of_mem ha0) (Finset.mem_insert_self p1 A')
        (Finset.mem_insert_of_mem hxA) (fun h => hp1 (h ▸ ha0)) ha0x (fun h => hp1 (h.symm ▸ hxA)))
      (side_ne_zero_of_gp hGP1 (Finset.mem_insert_self p1 A') (Finset.mem_insert_of_mem hb0)
        (Finset.mem_insert_of_mem hxA) (fun h => hp1 (h.symm ▸ hb0)) (fun h => hp1 (h.symm ▸ hxA)) hb0x)
      hs1'ne hs_a1 hs_b1
    have h2 := isConv_crossing_quad (p := p2) hab0 ha0x hb0x
      (fun h => hp2 (h ▸ ha0)) (fun h => hp2 (h ▸ hb0)) (fun h => hp2 (h ▸ hxA))
      habx_ne
      (side_ne_zero_of_gp hGP2 (Finset.mem_insert_of_mem ha0) (Finset.mem_insert_self p2 A')
        (Finset.mem_insert_of_mem hxA) (fun h => hp2 (h ▸ ha0)) ha0x (fun h => hp2 (h.symm ▸ hxA)))
      (side_ne_zero_of_gp hGP2 (Finset.mem_insert_self p2 A') (Finset.mem_insert_of_mem hb0)
        (Finset.mem_insert_of_mem hxA) (fun h => hp2 (h.symm ▸ hb0)) (fun h => hp2 (h.symm ▸ hxA)) hb0x)
      (fun h => by dsimp only [s1', s2'] at hfl0; rw [h, mul_zero] at hfl0; linarith) hs_a2 hs_b2
    refine ⟨h1, h2.trans ⟨fun hp2pos => ?_, fun hp1neg => ?_⟩⟩
    · nlinarith [mul_self_pos.mpr habx_ne]
    · nlinarith [mul_self_pos.mpr habx_ne]
  have hbij : ∀ (p : P) (Q : P → Prop),
      (∀ x ∈ (A'.erase a0).erase b0, isConvSet ({a0, b0, x, p} : Finset P) ↔ Q x) →
      ((P3.filter hasAB).filter (fun S => isConvSet (insert p S))).card =
        (((A'.erase a0).erase b0).filter Q).card := by
    intro p Q hQ
    symm
    refine Finset.card_bij (fun x _ => ({a0, b0, x} : Finset P)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase] at hx
      rcases hx with ⟨⟨hxb0, hxa0, hxA⟩, hQx⟩
      simp only [Finset.mem_filter, P3, Finset.mem_powersetCard, hasAB]
      have hsub : ({a0, b0, x} : Finset P) ⊆ A' := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a0, b0, x} : Finset P).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxb0.symm]
        · simp [hab0, hxa0.symm]
      have h4eq : insert p ({a0, b0, x} : Finset P) = {a0, b0, x, p} := by ext z; simp; tauto
      refine ⟨⟨⟨hsub, hcard3⟩, ⟨by simp, by simp⟩⟩, ?_⟩
      rw [h4eq]
      exact (hQ x (Finset.mem_erase.mpr ⟨hxb0, Finset.mem_erase.mpr ⟨hxa0, hxA⟩⟩)).mpr hQx
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter, Finset.mem_erase] at hx1 hx2
      have hx1mem : x1 ∈ ({a0, b0, x2} : Finset P) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1mem
      rcases hx1mem with rfl | rfl | rfl
      · exact absurd rfl hx1.1.2.1
      · exact absurd rfl hx1.1.1
      · rfl
    · intro S hS
      simp only [Finset.mem_filter, P3, Finset.mem_powersetCard, hasAB] at hS
      rcases hS with ⟨⟨⟨hSsub, hScard⟩, haS, hbS⟩, hconv⟩
      have hcard_er : ((S.erase a0).erase b0).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab0.symm, hbS⟩),
            Finset.card_erase_of_mem haS, hScard]
      rcases Finset.card_eq_one.mp hcard_er with ⟨x, hxS⟩
      have hxmem : x ∈ (S.erase a0).erase b0 := hxS ▸ Finset.mem_singleton_self x
      simp only [Finset.mem_erase] at hxmem
      rcases hxmem with ⟨hxb0, hxa0, hxS'⟩
      have hSeq : ({a0, b0, x} : Finset P) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hScard]
          · simp [hxb0.symm]
          · simp [hab0, hxa0.symm]
      have hxrest : x ∈ (A'.erase a0).erase b0 :=
        Finset.mem_erase.mpr ⟨hxb0, Finset.mem_erase.mpr ⟨hxa0, hSsub hxS'⟩⟩
      have h4eq : ({a0, b0, x, p} : Finset P) = insert p S := by rw [← hSeq]; exact insert_four_comm a0 b0 x p
      refine ⟨x, Finset.mem_filter.mpr ⟨hxrest, (hQ x hxrest).mp (h4eq.symm ▸ hconv)⟩, hSeq⟩
  rw [hbij p2 _ (fun x hx => (hquad_p x hx).2), hbij p1 _ (fun x hx => (hquad_p x hx).1)]

private lemma rectCross_flip_outside {A' : Finset P} {p1 p2 a b : P}
    (hp1 : p1 ∉ A') (hp2 : p2 ∉ A')
    (hGP1 : GeneralPosition (insert p1 A')) (hGP2 : GeneralPosition (insert p2 A'))
    (ha : a ∈ A') (hb : b ∈ A') (hab : a ≠ b)
    (hflip : side a b p1 * side a b p2 < 0)
    (hother : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → ({u, v} : Finset P) ≠ {a, b} →
      0 < side u v p1 * side u v p2)
    (hout : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      let s1 := side a b p1
      let s2 := side a b p2
      let τ := s1 / (s1 - s2)
      ((1 - τ) • p1 + τ • p2) ≠ (1 - μ) • a + μ • b) :
    let rest := (A'.erase a).erase b
    let k := (rest.filter (fun x => 0 < side a b p1 * side a b x)).card
    let l := (rest.filter (fun x => side a b p1 * side a b x < 0)).card
    (rectCross (insert p2 A') : ℤ) - (rectCross (insert p1 A') : ℤ) = (l : ℤ) - (k : ℤ) := by
  classical
  set s1 := side a b p1
  set s2 := side a b p2
  have hs12 : s1 - s2 ≠ 0 := by
    intro h; have : s1 = s2 := sub_eq_zero.mp h
    rw [this] at hflip; nlinarith [sq_nonneg s2]
  set τ := s1 / (s1 - s2)
  set qstar : P := (1 - τ) • p1 + τ • p2
  have hqstar_side : side a b qstar = 0 := by
    rw [side_affine_third]
    change (1 - s1 / (s1 - s2)) * s1 + s1 / (s1 - s2) * s2 = 0
    field_simp [hs12]; ring
  have hqstar_line : ∃ μ : ℝ, qstar = (1 - μ) • a + μ • b := by
    by_cases hx : b 0 - a 0 ≠ 0
    · refine ⟨(qstar 0 - a 0) / (b 0 - a 0), p_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hx]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        unfold side at hqstar_side; field_simp [hx]; linear_combination hqstar_side
    · push Not at hx
      have hy : b 1 - a 1 ≠ 0 := fun h => hab (p_ext (by linarith) (by linarith)).symm
      refine ⟨(qstar 1 - a 1) / (b 1 - a 1), p_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        unfold side at hqstar_side; field_simp [hy]; linear_combination -hqstar_side
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hy]; ring
  rcases hqstar_line with ⟨μ, hμeq⟩
  have hμ_out : μ < 0 ∨ 1 < μ := by
    by_contra h; push Not at h; exact hout μ h.1 h.2 hμeq
  rcases hμ_out with hμneg | hμgt1
  · have hfl_ba : side b a p1 * side b a p2 < 0 := by
      rw [side_swap_12 a b p1, side_swap_12 a b p2, neg_mul_neg]; exact hflip
    have hoth_ba : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → ({u, v} : Finset P) ≠ {b, a} →
        0 < side u v p1 * side u v p2 := by
      intro u hu v hv huv hne
      apply hother u hu v hv huv
      intro h; apply hne; rw [h, Finset.pair_comm]
    have hτ_ba : side b a p1 / (side b a p1 - side b a p2) = τ := by
      rw [side_swap_12 a b p1, side_swap_12 a b p2]
      change (-s1) / (-s1 - -s2) = s1 / (s1 - s2)
      rw [show -s1 - -s2 = -(s1 - s2) by ring, neg_div_neg_eq]
    have hqba : ((1 - side b a p1 / (side b a p1 - side b a p2)) • p1 +
        (side b a p1 / (side b a p1 - side b a p2)) • p2) = (1 - (1 - μ)) • b + (1 - μ) • a := by
      rw [hτ_ba]
      calc (1 - τ) • p1 + τ • p2 = (1 - μ) • a + μ • b := hμeq
        _ = (1 - (1 - μ)) • b + (1 - μ) • a := by rw [sub_sub_cancel]; abel
    have hres := rectCross_flip_outside_core hp1 hp2 hGP1 hGP2 hb ha hab.symm hfl_ba hoth_ba
      (by linarith : 1 < 1 - μ) hqba
    have herase_comm : (A'.erase b).erase a = (A'.erase a).erase b := Finset.erase_right_comm
    have hside_prod : ∀ x, side b a p1 * side b a x = side a b p1 * side a b x := fun x => by
      rw [side_swap_12 a b p1, side_swap_12 a b x, neg_mul_neg]
    simpa only [herase_comm, hside_prod] using hres
  · exact rectCross_flip_outside_core hp1 hp2 hGP1 hGP2 ha hb hab hflip hother hμgt1 hμeq

/-! ## Section 3: Outward Halving-Ray Theorem and Good Shear Selection -/

private noncomputable def yInt (a b : P) : ℝ :=
  (a 0 * b 1 - a 1 * b 0) / (a 0 - b 0)

private lemma yInt_symm (a b : P) : yInt b a = yInt a b := by
  unfold yInt
  have h1 : b 0 * a 1 - b 1 * a 0 = -(a 0 * b 1 - a 1 * b 0) := by ring
  have h2 : b 0 - a 0 = -(a 0 - b 0) := by ring
  rw [h1, h2, neg_div_neg_eq]

private lemma side_on_neg_yaxis (a b : P) (hax : a 0 ≠ b 0) (t : ℝ) :
    side a b (mkP 0 (-t)) = (a 0 - b 0) * (t + yInt a b) := by
  unfold side yInt
  simp only [mkP_zero, mkP_one]
  have hne : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hax
  field_simp [hne]; ring

private lemma flip_delta_le_neg_one {A' : Finset P} {a b : P} {s : ℝ}
    (hpos_y : ∀ q ∈ A', 0 < q 1) (hnonzero_x : ∀ q ∈ A', q 0 ≠ 0)
    (hbal : ((A'.filter (fun q => q 0 < 0)).card : ℤ) ≤
              ((A'.filter (fun q => 0 < q 0)).card : ℤ) + 1 ∧
            ((A'.filter (fun q => 0 < q 0)).card : ℤ) ≤
              ((A'.filter (fun q => q 0 < 0)).card : ℤ) + 1)
    (ha : a ∈ A') (hb : b ∈ A') (hax : a 0 ≠ b 0)
    (hyneg : yInt a b < 0) (hs : s < -yInt a b) :
    let rest := (A'.erase a).erase b
    let k := (rest.filter (fun x => 0 < side a b (mkP 0 (-s)) * side a b x)).card
    let l := (rest.filter (fun x => side a b (mkP 0 (-s)) * side a b x < 0)).card
    (l : ℤ) - (k : ℤ) ≤ -1 := by
  classical
  dsimp only
  set L := A'.filter (fun q => q 0 < 0)
  set R := A'.filter (fun q => 0 < q 0)
  have ha1 : 0 < a 1 := hpos_y a ha
  have hb1 : 0 < b 1 := hpos_y b hb
  have ha0 : a 0 ≠ 0 := hnonzero_x a ha
  have hb0 : b 0 ≠ 0 := hnonzero_x b hb
  have hsub_ne : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hax
  have hsame_side : (a 0 < 0 ∧ b 0 < 0) ∨ (0 < a 0 ∧ 0 < b 0) := by
    unfold yInt at hyneg
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;> rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · left; exact ⟨ha_neg, hb_neg⟩
    · exfalso
      have hnum : a 0 * b 1 - a 1 * b 0 < 0 := by nlinarith
      have hden : a 0 - b 0 < 0 := by linarith
      have := div_pos_of_neg_of_neg hnum hden; linarith
    · exfalso
      have hnum : 0 < a 0 * b 1 - a 1 * b 0 := by nlinarith
      have hden : 0 < a 0 - b 0 := by linarith
      have := div_pos hnum hden; linarith
    · right; exact ⟨ha_pos, hb_pos⟩
  have hkey : (b 0 - a 0) * (a 0 * b 1 - a 1 * b 0) > 0 := by
    have : (b 0 - a 0) * (a 0 * b 1 - a 1 * b 0) = -((a 0 - b 0) ^ 2 * yInt a b) := by
      unfold yInt; field_simp [hsub_ne]; ring
    rw [this]; nlinarith [sq_pos_of_ne_zero hsub_ne]
  have hslop : (b 0 - a 0) * (b 1 - a 1) * a 0 > 0 := by
    have hid : (b 0 - a 0) * (b 1 - a 1) * a 0 =
        (b 0 - a 0) ^ 2 * a 1 + (b 0 - a 0) * (a 0 * b 1 - a 1 * b 0) := by ring
    rw [hid]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hax.symm)]
  have hbefore_iff : ∀ x : P, 0 < side a b (mkP 0 (-s)) * side a b x ↔
      0 < (b 0 - a 0) * side a b x := by
    intro x
    rw [side_on_neg_yaxis a b hax s]
    have hneg_t : s + yInt a b < 0 := by linarith
    have heq : (a 0 - b 0) * (s + yInt a b) * side a b x =
        (-(s + yInt a b)) * ((b 0 - a 0) * side a b x) := by ring
    rw [heq]
    have hpos_t : 0 < -(s + yInt a b) := by linarith
    constructor <;> intro h <;> nlinarith
  have hexpand : ∀ x : P, (b 0 - a 0) * side a b x =
      (b 0 - a 0) ^ 2 * x 1 - (b 0 - a 0) * (b 1 - a 1) * x 0 +
        (b 0 - a 0) * (a 0 * b 1 - a 1 * b 0) := fun x => by unfold side; ring
  have hpart : ∀ (S1 S2 : Finset P),
      a ∈ S1 → b ∈ S1 → S1 ⊆ A' → S2 ⊆ A' → Disjoint S1 S2 → S1 ∪ S2 = A' →
      (∀ x ∈ S2, 0 < (b 0 - a 0) * side a b x) →
      (S1.card : ℤ) ≤ (S2.card : ℤ) + 1 →
      ((((A'.erase a).erase b).filter (fun x => side a b (mkP 0 (-s)) * side a b x < 0)).card : ℤ) -
      ((((A'.erase a).erase b).filter (fun x => 0 < side a b (mkP 0 (-s)) * side a b x)).card : ℤ) ≤ -1 := by
    intro S1 S2 haS1 hbS1 hS1A hS2A hdisj hunion hS2_pos hS12
    have hS2_sub_k : S2 ⊆ ((A'.erase a).erase b).filter
        (fun x => 0 < side a b (mkP 0 (-s)) * side a b x) := by
      intro x hx
      have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj haS1 (h ▸ hx)
      have hxb : x ≠ b := fun h => Finset.disjoint_left.mp hdisj hbS1 (h ▸ hx)
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, hbefore_iff]
      exact ⟨⟨hxb, hxa, hS2A hx⟩, hS2_pos x hx⟩
    have hl_sub_S1 : ((A'.erase a).erase b).filter
        (fun x => side a b (mkP 0 (-s)) * side a b x < 0) ⊆ (S1.erase a).erase b := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      refine ⟨hx.1.1, hx.1.2.1, ?_⟩
      have hxU : x ∈ S1 ∪ S2 := hunion.symm ▸ hx.1.2.2
      rcases Finset.mem_union.mp hxU with hx1 | hx2
      · exact hx1
      · exfalso
        have hp := (hbefore_iff x).mpr (hS2_pos x hx2)
        linarith
    have hk_ge : S2.card ≤ (((A'.erase a).erase b).filter
        (fun x => 0 < side a b (mkP 0 (-s)) * side a b x)).card := Finset.card_le_card hS2_sub_k
    have hl_le : (((A'.erase a).erase b).filter
        (fun x => side a b (mkP 0 (-s)) * side a b x < 0)).card ≤ ((S1.erase a).erase b).card :=
      Finset.card_le_card hl_sub_S1
    have hba : b ∈ S1.erase a := Finset.mem_erase.mpr ⟨fun h => hax (by rw [h]), hbS1⟩
    have hS1_ge2 : 2 ≤ S1.card := by
      have h1 := Finset.card_erase_lt_of_mem haS1
      have h2 := Finset.card_erase_lt_of_mem hba
      omega
    have hS1_er : ((S1.erase a).erase b).card = S1.card - 2 := by
      rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem haS1]; omega
    omega
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [L, R, Finset.mem_filter] at h1 h2; linarith
  have hunionLR : L ∪ R = A' := by
    ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases lt_or_gt_of_ne (hnonzero_x x hx) with h | h
      · left; exact ⟨hx, h⟩
      · right; exact ⟨hx, h⟩
  rcases hsame_side with ⟨ha_neg, hb_neg⟩ | ⟨ha_pos, hb_pos⟩
  · have hprod_neg : (b 0 - a 0) * (b 1 - a 1) < 0 := by nlinarith
    apply hpart L R (Finset.mem_filter.mpr ⟨ha, ha_neg⟩) (Finset.mem_filter.mpr ⟨hb, hb_neg⟩)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjLR hunionLR _ hbal.1
    intro x hx
    simp only [R, Finset.mem_filter] at hx
    rw [hexpand]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hax.symm), hpos_y x hx.1]
  · have hprod_pos : 0 < (b 0 - a 0) * (b 1 - a 1) := by nlinarith
    apply hpart R L (Finset.mem_filter.mpr ⟨ha, ha_pos⟩) (Finset.mem_filter.mpr ⟨hb, hb_pos⟩)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjLR.symm
      (by rw [Finset.union_comm]; exact hunionLR) _ hbal.2
    intro x hx
    simp only [L, Finset.mem_filter] at hx
    rw [hexpand]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hax.symm), hpos_y x hx.1]

private lemma outward_halving_bound {A' : Finset P} {M : ℝ}
    (hGP : GeneralPosition (insert (mkP 0 0) A'))
    (hpos_y : ∀ q ∈ A', 0 < q 1)
    (hnonzero_x : ∀ q ∈ A', q 0 ≠ 0)
    (hbal : ((A'.filter (fun q => q 0 < 0)).card : ℤ) ≤
              ((A'.filter (fun q => 0 < q 0)).card : ℤ) + 1 ∧
            ((A'.filter (fun q => 0 < q 0)).card : ℤ) ≤
              ((A'.filter (fun q => q 0 < 0)).card : ℤ) + 1)
    (hnonvert : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → a 0 ≠ b 0)
    (hdist : ∀ a ∈ A', ∀ b ∈ A', ∀ c ∈ A', ∀ d ∈ A',
      a ≠ b → c ≠ d → ({a, b} : Finset P) ≠ {c, d} → yInt a b ≠ yInt c d)
    (hM0 : 0 < M)
    (hMbig : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → -yInt a b < M) :
    let pM := mkP 0 (-M)
    pM ∉ A' ∧ GeneralPosition (insert pM A') ∧
    (∀ a ∈ A', ∀ b ∈ A', a ≠ b → 0 < yInt a b →
      0 < side a b (mkP 0 0) * side a b pM) ∧
    ((∀ a ∈ A', ∀ b ∈ A', a ≠ b → 0 < yInt a b) →
      rectCross (insert pM A') = rectCross (insert (mkP 0 0) A')) ∧
    ((∃ a ∈ A', ∃ b ∈ A', a ≠ b ∧ yInt a b < 0) →
      rectCross (insert pM A') < rectCross (insert (mkP 0 0) A')) := by
  classical
  set p0 := mkP 0 0
  set pM := mkP 0 (-M)
  have hp0_not : p0 ∉ A' := fun h => by have := hpos_y p0 h; simp [p0] at this
  have hpM_not : pM ∉ A' := fun h => by have := hpos_y pM h; simp [pM] at this; linarith
  have hyInt_ne0 : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → yInt a b ≠ 0 := by
    intro a ha b hb hab hy0
    have hside0 : side a b p0 = 0 := by
      have := side_on_neg_yaxis a b (hnonvert a ha b hb hab) 0
      simp only [neg_zero, zero_add] at this
      rw [this, hy0, mul_zero]
    exact side_ne_zero_of_gp hGP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      (Finset.mem_insert_self p0 A') hab (fun h => hp0_not (h ▸ ha)) (fun h => hp0_not (h ▸ hb)) hside0
  have hGP_s : ∀ s : ℝ, 0 ≤ s → (∀ a ∈ A', ∀ b ∈ A', a ≠ b → s ≠ -yInt a b) →
      GeneralPosition (insert (mkP 0 (-s)) A') := by
    intro s hs0 hs_ne
    have hps_not : mkP 0 (-s) ∉ A' := fun h => by have := hpos_y _ h; simp at this; linarith
    apply gp_of_side_ne_zero
    intro u hu v hv w hw huv huw hvw
    simp only [Finset.mem_insert] at hu hv hw
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv' <;> rcases hw with rfl | hw'
    · exact absurd rfl huv
    · exact absurd rfl huv
    · exact absurd rfl huw
    · rw [← side_cyc (mkP 0 (-s)) v w, side_on_neg_yaxis v w (hnonvert v hv' w hw' hvw) s]
      exact mul_ne_zero (sub_ne_zero.mpr (hnonvert v hv' w hw' hvw))
        (by intro h; exact hs_ne v hv' w hw' hvw (by linarith))
    · exact absurd rfl hvw
    · rw [side_swap_23, side_on_neg_yaxis u w (hnonvert u hu' w hw' huw) s]
      exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr (hnonvert u hu' w hw' huw))
        (by intro h; exact hs_ne u hu' w hw' huw (by linarith)))
    · rw [side_on_neg_yaxis u v (hnonvert u hu' v hv' huv) s]
      exact mul_ne_zero (sub_ne_zero.mpr (hnonvert u hu' v hv' huv))
        (by intro h; exact hs_ne u hu' v hv' huv (by linarith))
    · exact side_ne_zero_of_gp hGP (Finset.mem_insert_of_mem hu') (Finset.mem_insert_of_mem hv')
        (Finset.mem_insert_of_mem hw') huv huw hvw
  have hGP_M : GeneralPosition (insert pM A') :=
    hGP_s M hM0.le (fun a ha b hb hab heq => by have := hMbig a ha b hb hab; linarith)
  have hsame_pos : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → 0 < yInt a b →
      0 < side a b p0 * side a b pM := by
    intro a ha b hb hab hy
    have h1 : side a b p0 = (a 0 - b 0) * yInt a b := by
      have := side_on_neg_yaxis a b (hnonvert a ha b hb hab) 0
      simpa [p0] using this
    have h2 : side a b pM = (a 0 - b 0) * (M + yInt a b) :=
      side_on_neg_yaxis a b (hnonvert a ha b hb hab) M
    rw [h1, h2]
    have hsq : 0 < (a 0 - b 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hnonvert a ha b hb hab))
    have : (a 0 - b 0) * yInt a b * ((a 0 - b 0) * (M + yInt a b)) =
        (a 0 - b 0) ^ 2 * (yInt a b * (M + yInt a b)) := by ring
    rw [this]
    exact mul_pos hsq (mul_pos hy (by linarith))
  refine ⟨hpM_not, hGP_M, hsame_pos, ?_, ?_⟩
  · intro hall_pos
    exact rectCross_eq_of_all_same_signs hp0_not hpM_not hGP
      (fun u hu v hv huv => hsame_pos u hu v hv huv (hall_pos u hu v hv huv))
  · intro hex_neg
    set S_times : Finset ℝ :=
      (A'.offDiag.filter (fun pq => yInt pq.1 pq.2 < 0)).image (fun pq => -yInt pq.1 pq.2)
    have hS_pos : ∀ t ∈ S_times, 0 < t ∧ t < M := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨a, b⟩, hmem, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hmem
      exact ⟨by linarith, hMbig a hmem.1.1 b hmem.1.2.1 hmem.1.2.2⟩
    have hS_ne : S_times.Nonempty := by
      rcases hex_neg with ⟨a, ha, b, hb, hab, hy⟩
      refine ⟨-yInt a b, Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨ha, hb, hab⟩, hy⟩
    have hind : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ M → s ∉ S_times →
        (S_times.filter (fun t => s < t)).card = n →
        (rectCross (insert pM A') : ℤ) ≤
          (rectCross (insert (mkP 0 (-s)) A') : ℤ) - (n : ℤ) := by
      intro n
      induction n with
      | zero =>
        intro s hs0 hsM hsnot hcard0
        have hF_empty : S_times.filter (fun t => s < t) = ∅ := Finset.card_eq_zero.mp hcard0
        have hps_not : mkP 0 (-s) ∉ A' := fun h => by have := hpos_y _ h; simp at this; linarith
        have hs_ne : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → s ≠ -yInt a b := by
          intro a ha b hb hab heq
          rcases lt_or_gt_of_ne (hyInt_ne0 a ha b hb hab) with hyneg | hypos
          · apply hsnot; rw [heq]
            exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, hyneg⟩, rfl⟩
          · linarith
        have hsame_sM : ∀ u ∈ A', ∀ v ∈ A', u ≠ v →
            0 < side u v (mkP 0 (-s)) * side u v pM := by
          intro u hu v hv huv
          rw [side_on_neg_yaxis u v (hnonvert u hu v hv huv) s,
              side_on_neg_yaxis u v (hnonvert u hu v hv huv) M]
          have hsq : 0 < (u 0 - v 0) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr (hnonvert u hu v hv huv))
          have hprod : (u 0 - v 0) * (s + yInt u v) * ((u 0 - v 0) * (M + yInt u v)) =
              (u 0 - v 0) ^ 2 * ((s + yInt u v) * (M + yInt u v)) := by ring
          rw [hprod]
          have hs_gt : 0 < s + yInt u v := by
            rcases lt_or_gt_of_ne (hyInt_ne0 u hu v hv huv) with hyneg | hypos
            · have hmemS : -yInt u v ∈ S_times := Finset.mem_image.mpr ⟨(u, v),
                Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hyneg⟩, rfl⟩
              have hnotgt : ¬ (s < -yInt u v) := fun hgt => by
                have : -yInt u v ∈ S_times.filter (fun t => s < t) :=
                  Finset.mem_filter.mpr ⟨hmemS, hgt⟩
                rw [hF_empty] at this; exact Finset.notMem_empty _ this
              have hneq : s ≠ -yInt u v := hs_ne u hu v hv huv
              have hlt : -yInt u v < s := lt_of_le_of_ne (not_lt.mp hnotgt) hneq.symm
              linarith
            · linarith
          exact mul_pos hsq (mul_pos hs_gt (by linarith))
        have heq_rc := rectCross_eq_of_all_same_signs hps_not hpM_not (hGP_s s hs0 hs_ne) hsame_sM
        simp [heq_rc]
      | succ n ih =>
        intro s hs0 hsM hsnot hcard
        set F := S_times.filter (fun t => s < t)
        have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
        set t1 := F.min' hFne
        have ht1F : t1 ∈ F := Finset.min'_mem F hFne
        have ht1S : t1 ∈ S_times := (Finset.mem_filter.mp ht1F).1
        have hs_lt_t1 : s < t1 := (Finset.mem_filter.mp ht1F).2
        have ht1_bounds := hS_pos t1 ht1S
        rcases Finset.mem_image.mp ht1S with ⟨⟨a, b⟩, hab_mem, ht1_eq⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hab_mem
        rcases hab_mem with ⟨⟨ha, hb, hab⟩, hyneg⟩
        set F' := F.erase t1
        let s' : ℝ := if hF' : F'.Nonempty then (t1 + F'.min' hF') / 2 else (t1 + M) / 2
        have ht1_lt_s' : t1 < s' := by
          dsimp only [s']
          split_ifs with hF'
          · have hmin_mem := Finset.min'_mem F' hF'
            have hne' : F'.min' hF' ≠ t1 := (Finset.mem_erase.mp hmin_mem).1
            have hle' : t1 ≤ F'.min' hF' := Finset.min'_le F _ (Finset.mem_erase.mp hmin_mem).2
            have : t1 < F'.min' hF' := lt_of_le_of_ne hle' hne'.symm
            linarith
          · linarith [ht1_bounds.2]
        have hs'_lt_M : s' < M := by
          dsimp only [s']
          split_ifs with hF'
          · have hmin_S : F'.min' hF' ∈ S_times :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.min'_mem F' hF')).2).1
            linarith [ht1_bounds.2, (hS_pos _ hmin_S).2]
          · linarith [ht1_bounds.2]
        have hs'_lt_F' : ∀ t ∈ F', s' < t := by
          intro t ht
          have hF' : F'.Nonempty := ⟨t, ht⟩
          have hle : F'.min' hF' ≤ t := Finset.min'_le F' t ht
          have hmin_mem := Finset.min'_mem F' hF'
          have hne' : F'.min' hF' ≠ t1 := (Finset.mem_erase.mp hmin_mem).1
          have hle' : t1 ≤ F'.min' hF' := Finset.min'_le F _ (Finset.mem_erase.mp hmin_mem).2
          have hlt' : t1 < F'.min' hF' := lt_of_le_of_ne hle' hne'.symm
          dsimp only [s']; rw [dif_pos hF']; linarith
        have hs'_not : s' ∉ S_times := by
          intro hmem
          have hmemF : s' ∈ F := Finset.mem_filter.mpr ⟨hmem, by linarith⟩
          have hmemF' : s' ∈ F' := Finset.mem_erase.mpr ⟨by linarith, hmemF⟩
          linarith [hs'_lt_F' s' hmemF']
        have hF'_eq : S_times.filter (fun t => s' < t) = F' := by
          ext t
          simp only [F', Finset.mem_erase, Finset.mem_filter, F]
          constructor
          · rintro ⟨htS, hgt⟩
            exact ⟨by linarith, htS, by linarith⟩
          · rintro ⟨hne, htS, hgt⟩
            exact ⟨htS, hs'_lt_F' t (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨htS, hgt⟩⟩)⟩
        have hcard' : (S_times.filter (fun t => s' < t)).card = n := by
          rw [hF'_eq, Finset.card_erase_of_mem ht1F, hcard]; omega
        have hs_ne : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → s ≠ -yInt u v := by
          intro u hu v hv huv heq
          rcases lt_or_gt_of_ne (hyInt_ne0 u hu v hv huv) with hyn | hyp
          · apply hsnot; rw [heq]
            exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hyn⟩, rfl⟩
          · linarith
        have hs'_ne : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → s' ≠ -yInt u v := by
          intro u hu v hv huv heq
          rcases lt_or_gt_of_ne (hyInt_ne0 u hu v hv huv) with hyn | hyp
          · apply hs'_not; rw [heq]
            exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hyn⟩, rfl⟩
          · linarith
        have hps_not : mkP 0 (-s) ∉ A' := fun h => by have := hpos_y _ h; simp at this; linarith
        have hps'_not : mkP 0 (-s') ∉ A' := fun h => by have := hpos_y _ h; simp at this; linarith
        have hflip : side a b (mkP 0 (-s)) * side a b (mkP 0 (-s')) < 0 := by
          rw [side_on_neg_yaxis a b (hnonvert a ha b hb hab) s,
              side_on_neg_yaxis a b (hnonvert a ha b hb hab) s']
          have hsq : 0 < (a 0 - b 0) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr (hnonvert a ha b hb hab))
          have hprod : (a 0 - b 0) * (s + yInt a b) * ((a 0 - b 0) * (s' + yInt a b)) =
              (a 0 - b 0) ^ 2 * ((s + yInt a b) * (s' + yInt a b)) := by ring
          rw [hprod]
          have hneg1 : s + yInt a b < 0 := by linarith
          have hpos2 : 0 < s' + yInt a b := by linarith
          exact mul_neg_of_pos_of_neg hsq (mul_neg_of_neg_of_pos hneg1 hpos2)
        have hother : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → ({u, v} : Finset P) ≠ {a, b} →
            0 < side u v (mkP 0 (-s)) * side u v (mkP 0 (-s')) := by
          intro u hu v hv huv hpair_ne
          rw [side_on_neg_yaxis u v (hnonvert u hu v hv huv) s,
              side_on_neg_yaxis u v (hnonvert u hu v hv huv) s']
          have hsq : 0 < (u 0 - v 0) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr (hnonvert u hu v hv huv))
          have hprod : (u 0 - v 0) * (s + yInt u v) * ((u 0 - v 0) * (s' + yInt u v)) =
              (u 0 - v 0) ^ 2 * ((s + yInt u v) * (s' + yInt u v)) := by ring
          rw [hprod]
          rcases lt_or_gt_of_ne (hyInt_ne0 u hu v hv huv) with hyn | hyp
          · have hmemS : -yInt u v ∈ S_times := Finset.mem_image.mpr ⟨(u, v),
              Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hyn⟩, rfl⟩
            have hne_t1 : -yInt u v ≠ t1 := by
              intro h; rw [← ht1_eq] at h
              exact hdist u hu v hv a ha b hb huv hab hpair_ne (by linarith)
            by_cases hlt : s < -yInt u v
            · have hmemF' : -yInt u v ∈ F' :=
                Finset.mem_erase.mpr ⟨hne_t1, Finset.mem_filter.mpr ⟨hmemS, hlt⟩⟩
              have hgt' : s' < -yInt u v := hs'_lt_F' _ hmemF'
              exact mul_pos hsq (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            · have hne_s := hs_ne u hu v hv huv
              have : -yInt u v < s := lt_of_le_of_ne (not_lt.mp hlt) hne_s.symm
              exact mul_pos hsq (mul_pos (by linarith) (by linarith))
          · exact mul_pos hsq (mul_pos (by linarith) (by linarith))
        have hout : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
            let s1 := side a b (mkP 0 (-s))
            let s2 := side a b (mkP 0 (-s'))
            let τ := s1 / (s1 - s2)
            ((1 - τ) • mkP 0 (-s) + τ • mkP 0 (-s')) ≠ (1 - μ) • a + μ • b := by
          intro μ hμ0 hμ1; dsimp only; intro hEq
          have h1 := congrArg (fun x : P => x 1) hEq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_one] at h1
          have hs1_eq := side_on_neg_yaxis a b (hnonvert a ha b hb hab) s
          have hs2_eq := side_on_neg_yaxis a b (hnonvert a ha b hb hab) s'
          set τ := side a b (mkP 0 (-s)) / (side a b (mkP 0 (-s)) - side a b (mkP 0 (-s')))
          have hτ_eq : τ = (s + yInt a b) / (s - s') := by
            dsimp only [τ]; rw [hs1_eq, hs2_eq]
            have hne1 : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr (hnonvert a ha b hb hab)
            have hne2 : s - s' ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          have hτ_pos : 0 < τ := by rw [hτ_eq]; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
          have hτ_lt1 : τ < 1 := by rw [hτ_eq, div_lt_one_of_neg (by linarith)]; linarith
          have hlhs : (1 - τ) * -s + τ * -s' ≤ 0 := by nlinarith
          have hrhs : 0 < (1 - μ) * a 1 + μ * b 1 := by
            have ha1 := hpos_y a ha; have hb1 := hpos_y b hb
            by_cases hμz : μ = 0
            · subst hμz; linarith
            · nlinarith
          linarith
        have hstep := rectCross_flip_outside hps_not hps'_not (hGP_s s hs0 hs_ne)
          (hGP_s s' (by linarith) hs'_ne) ha hb hab hflip hother hout
        have hdelta := flip_delta_le_neg_one (s := s) hpos_y hnonzero_x hbal ha hb (hnonvert a ha b hb hab)
          hyneg (by dsimp only at ht1_eq; linarith)
        have hih := ih s' (by linarith) hs'_lt_M.le hs'_not hcard'
        omega
    have h0_not : (0 : ℝ) ∉ S_times := fun h => by linarith [(hS_pos 0 h).1]
    have hF0 : S_times.filter (fun t => (0 : ℝ) < t) = S_times := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, (hS_pos t h).1⟩⟩
    have hbound := hind S_times.card 0 le_rfl hM0.le h0_not (by rw [hF0])
    have hcard_pos : 0 < S_times.card := Finset.card_pos.mpr hS_ne
    have hp0_eq : mkP 0 (-(0 : ℝ)) = p0 := by simp [p0]
    rw [hp0_eq] at hbound
    omega

private lemma exists_good_shear_in_Ioo {A' : Finset P} {α_lo α_hi : ℝ}
    (hGP : GeneralPosition (insert (mkP 0 0) A'))
    (hpos_y : ∀ q ∈ A', 0 < q 1)
    (hlo : α_lo < α_hi) :
    ∃ α ∈ Set.Ioo α_lo α_hi,
      (∀ a ∈ A', ∀ b ∈ A', a ≠ b → a 0 - α * a 1 ≠ b 0 - α * b 1) ∧
      (∀ a ∈ A', ∀ b ∈ A', ∀ c ∈ A', ∀ d ∈ A',
        a ≠ b → c ≠ d → ({a, b} : Finset P) ≠ {c, d} →
        yInt (mkP (a 0 - α * a 1) (a 1)) (mkP (b 0 - α * b 1) (b 1)) ≠
        yInt (mkP (c 0 - α * c 1) (c 1)) (mkP (d 0 - α * d 1) (d 1))) := by
  classical
  set p0 := mkP 0 0
  have hp0_not : p0 ∉ A' := fun h => by have := hpos_y p0 h; simp [p0] at this
  let Bad1 : Finset ℝ := A'.offDiag.image (fun pq => (pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let D : P → P → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
  let Bad2 : Finset ℝ := (A'.offDiag ×ˢ A'.offDiag).image (fun p =>
    let a := p.1.1; let b := p.1.2; let c := p.2.1; let d := p.2.2
    (D c d * (a 0 - b 0) - D a b * (c 0 - d 0)) /
    (D c d * (a 1 - b 1) - D a b * (c 1 - d 1)))
  let Bad : Finset ℝ := Bad1 ∪ Bad2
  have hinf : (Set.Ioo α_lo α_hi \ (Bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hlo).sdiff Bad.finite_toSet
  rcases hinf.nonempty with ⟨α, hα_Ioo, hα_notBad⟩
  have hα_not1 : α ∉ Bad1 := fun h => hα_notBad (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
  have hα_not2 : α ∉ Bad2 := fun h => hα_notBad (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
  have hnonvert : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → a 0 - α * a 1 ≠ b 0 - α * b 1 := by
    intro a ha b hb hab heq
    by_cases hy : a 1 - b 1 = 0
    · have ha1b1 : a 1 = b 1 := by linarith
      exact hab (p_ext (by rw [ha1b1] at heq; linarith) ha1b1)
    · apply hα_not1
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, ?_⟩
      rw [div_eq_iff hy]; linarith
  refine ⟨α, hα_Ioo, hnonvert, ?_⟩
  intro a ha b hb c hc d hd hab hcd hpair_ne heq
  unfold yInt at heq
  simp only [mkP_zero, mkP_one] at heq
  have hnum_ab : (a 0 - α * a 1) * b 1 - a 1 * (b 0 - α * b 1) = D a b := by dsimp [D]; ring
  have hnum_cd : (c 0 - α * c 1) * d 1 - c 1 * (d 0 - α * d 1) = D c d := by dsimp [D]; ring
  rw [hnum_ab, hnum_cd] at heq
  have hden_ab : (a 0 - α * a 1) - (b 0 - α * b 1) ≠ 0 := sub_ne_zero.mpr (hnonvert a ha b hb hab)
  have hden_cd : (c 0 - α * c 1) - (d 0 - α * d 1) ≠ 0 := sub_ne_zero.mpr (hnonvert c hc d hd hcd)
  rw [div_eq_div_iff hden_ab hden_cd] at heq
  set K1 := D c d * (a 1 - b 1) - D a b * (c 1 - d 1)
  set K0 := D c d * (a 0 - b 0) - D a b * (c 0 - d 0)
  have hlin : α * K1 = K0 := by dsimp only [K1, K0]; linarith
  by_cases hK1 : K1 = 0
  · have hK0 : K0 = 0 := by rw [hK1, mul_zero] at hlin; exact hlin.symm
    have hDcd : D c d ≠ 0 := by
      have := side_ne_zero_of_gp hGP (Finset.mem_insert_self p0 A') (Finset.mem_insert_of_mem hc)
        (Finset.mem_insert_of_mem hd) (fun h => hp0_not (h.symm ▸ hc))
        (fun h => hp0_not (h.symm ▸ hd)) hcd
      unfold side at this; simp only [p0, mkP_zero, mkP_one, sub_zero] at this; exact this
    have hside_c : side a b c = 0 := by
      have hmul : D c d * side a b c = 0 := by
        unfold side; dsimp only [K0, K1, D] at hK0 hK1 ⊢
        linear_combination c 0 * hK1 - c 1 * hK0
      exact (mul_eq_zero.mp hmul).resolve_left hDcd
    have hside_d : side a b d = 0 := by
      have hmul : D c d * side a b d = 0 := by
        unfold side; dsimp only [K0, K1, D] at hK0 hK1 ⊢
        linear_combination d 0 * hK1 - d 1 * hK0
      exact (mul_eq_zero.mp hmul).resolve_left hDcd
    by_cases hc_ab : c = a ∨ c = b
    · have hd_not : d ≠ a ∧ d ≠ b := by
        constructor <;> intro h <;> apply hpair_ne
        · rcases hc_ab with rfl | rfl
          · exact absurd h.symm hcd
          · rw [h, Finset.pair_comm]
        · rcases hc_ab with rfl | rfl
          · rw [h]
          · exact absurd h.symm hcd
      exact side_ne_zero_of_gp hGP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
        (Finset.mem_insert_of_mem hd) hab hd_not.1.symm hd_not.2.symm hside_d
    · push Not at hc_ab
      exact side_ne_zero_of_gp hGP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
        (Finset.mem_insert_of_mem hc) hab hc_ab.1.symm hc_ab.2.symm hside_c
  · apply hα_not2
    refine Finset.mem_image.mpr ⟨((a, b), (c, d)),
      Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩,
        Finset.mem_offDiag.mpr ⟨hc, hd, hcd⟩⟩, ?_⟩
    exact (div_eq_iff hK1).mpr hlin.symm

/-! ## Section 4: The 2-Step Closing Proof (`E.card ≥ 4` ⇒ Strict Improvement) -/

private lemma exists_balanced_gap {S : Finset ℝ} (hcard : 3 ≤ S.card) :
    ∃ r1 r2 : ℝ, r1 < r2 ∧
      (∀ x ∈ S, x ≤ r1 ∨ r2 ≤ x) ∧
      ((S.filter (fun x => x ≤ r1)).card : ℤ) ≤ ((S.filter (fun x => r2 ≤ x)).card : ℤ) + 1 ∧
      ((S.filter (fun x => r2 ≤ x)).card : ℤ) ≤ ((S.filter (fun x => x ≤ r1)).card : ℤ) + 1 := by
  classical
  let m := S.card / 2
  have hm1 : 1 ≤ m := by omega
  have hm2 : m < S.card := by omega
  let e := S.orderEmbOfFin rfl
  let r1 := e ⟨m - 1, by omega⟩
  let r2 := e ⟨m, hm2⟩
  have hr12 : r1 < r2 := e.strictMono (show (⟨m - 1, by omega⟩ : Fin S.card) < ⟨m, hm2⟩ by
    change m - 1 < m; omega)
  have hsplit : ∀ x ∈ S, x ≤ r1 ∨ r2 ≤ x := by
    intro x hx
    have hxran : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hxran with ⟨i, rfl⟩
    by_cases hi : i.val ≤ m - 1
    · left; exact e.monotone (show i ≤ ⟨m - 1, by omega⟩ from hi)
    · right; exact e.monotone (show ⟨m, hm2⟩ ≤ i by change m ≤ i.val; omega)
  have hcard_le : (S.filter (fun x => x ≤ r1)).card = m := by
    have hbij : (S.filter (fun x => x ≤ r1)).card = (Finset.univ.filter (fun i : Fin S.card => i.val ≤ m - 1)).card := by
      symm
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S rfl i, e.monotone (show i ≤ ⟨m - 1, by omega⟩ from hi)⟩
      · intro i1 _ i2 _ heq; exact e.injective heq
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hxran : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx.1
        rcases hxran with ⟨i, rfl⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
        exact e.le_iff_le.mp hx.2
    rw [hbij]
    have hfin : (Finset.univ.filter (fun i : Fin S.card => i.val ≤ m - 1)).card = m := by
      have : (Finset.univ.filter (fun i : Fin S.card => i.val ≤ m - 1)) =
          (Finset.range m).attach.image (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hi; exact ⟨i.1, Finset.mem_range.mpr (by omega), rfl⟩
        · rintro ⟨k, hk, rfl⟩; simp only [Finset.mem_range] at hk; change k ≤ m - 1; omega
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b h; ext; exact congrArg Fin.val h
    exact hfin
  have hcard_ge : (S.filter (fun x => r2 ≤ x)).card = S.card - m := by
    have hdisj : Disjoint (S.filter (fun x => x ≤ r1)) (S.filter (fun x => r2 ≤ x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
    have hunion : S.filter (fun x => x ≤ r1) ∪ S.filter (fun x => r2 ≤ x) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (hsplit x hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
    have hsum : (S.filter (fun x => x ≤ r1)).card + (S.filter (fun x => r2 ≤ x)).card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  refine ⟨r1, r2, hr12, hsplit, ?_, ?_⟩ <;> omega

private lemma exists_pushout_M {q u_min v_max : P} {a c t1 t2 : ℝ}
    {S_fix : Finset ℝ} {Phi : P ≃ᵃ[ℝ] P}
    (hc_pos : 0 < c) (hu_lt_q : u_min 0 < q 0) (hq_lt_v : q 0 < v_max 0)
    (ht12 : t1 < t2)
    (ht12_split : ∀ x ∈ insert (a / c) S_fix, x ≤ t1 ∨ t2 ≤ x)
    (hPhi_p0_pos : 0 < (Phi (mkP 0 0)) 1)
    (hPhi_pM_0 : ∀ M : ℝ, (Phi (mkP 0 (-M))) 0 = a * M + (Phi (mkP 0 0)) 0)
    (hPhi_pM_1 : ∀ M : ℝ, (Phi (mkP 0 (-M))) 1 = c * M + (Phi (mkP 0 0)) 1)
    (hPhi_key_id : ∀ x : P, c * (Phi x) 0 - a * (Phi x) 1 = -(a ^ 2 + c ^ 2) * (x 0 - q 0)) :
    let r_lim : ℝ := a / c
    let α_lo := (2 * t1 + t2) / 3
    let α_hi := (t1 + 2 * t2) / 3
    ∃ M : ℝ, 0 < M ∧
      ((r_lim ≤ t1 ∧ (Phi (mkP 0 (-M))) 0 / (Phi (mkP 0 (-M))) 1 < α_lo ∧
        ∀ α ∈ Set.Ioo α_lo α_hi,
          yInt (mkP ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) ((Phi (mkP 0 (-M))) 1))
               (mkP ((Phi v_max) 0 - α * (Phi v_max) 1) ((Phi v_max) 1)) < 0) ∨
       (t2 ≤ r_lim ∧ α_hi < (Phi (mkP 0 (-M))) 0 / (Phi (mkP 0 (-M))) 1 ∧
        ∀ α ∈ Set.Ioo α_lo α_hi,
          yInt (mkP ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) ((Phi (mkP 0 (-M))) 1))
               (mkP ((Phi u_min) 0 - α * (Phi u_min) 1) ((Phi u_min) 1)) < 0)) := by
  dsimp only
  set r_lim : ℝ := a / c
  set α_lo := (2 * t1 + t2) / 3
  set α_hi := (t1 + 2 * t2) / 3
  have hα_order : t1 < α_lo ∧ α_lo < α_hi ∧ α_hi < t2 := by
    dsimp only [α_lo, α_hi]; exact ⟨by linarith, by linarith, by linarith⟩
  set c0 := (Phi (mkP 0 0)) 0
  set c1 := (Phi (mkP 0 0)) 1
  rcases ht12_split r_lim (Finset.mem_insert_self r_lim S_fix) with hrle | hrge
  · have hgap : 0 < c * α_lo - a := by
      have : a / c < α_lo := lt_of_le_of_lt hrle hα_order.1
      have := (div_lt_iff₀ hc_pos).mp this; linarith
    set B1 := |c0 - α_lo * c1| + 1
    set B2 := |c0 * (Phi v_max) 1 - c1 * (Phi v_max) 0| + 1
    set B3 := |c0 - (Phi v_max) 0| + (|α_lo| + |α_hi|) * |c1 - (Phi v_max) 1| + 1
    set K_num := (a ^ 2 + c ^ 2) * (v_max 0 - q 0)
    have hK_num : 0 < K_num := mul_pos (by positivity) (by linarith only [hq_lt_v])
    let M := max (max (B1 / (c * α_lo - a)) (B2 / K_num)) (B3 / (c * α_lo - a)) + 1
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ B1 / (c * α_lo - a) := div_nonneg (by positivity) hgap.le
      have h2 : B1 / (c * α_lo - a) ≤ max (max (B1 / (c * α_lo - a)) (B2 / K_num)) (B3 / (c * α_lo - a)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [M]; linarith
    have hM1 : B1 / (c * α_lo - a) < M := by
      have := le_trans (le_max_left (B1 / (c * α_lo - a)) (B2 / K_num)) (le_max_left _ (B3 / (c * α_lo - a)))
      dsimp only [M]; linarith
    have hM2 : B2 / K_num < M := by
      have := le_trans (le_max_right (B1 / (c * α_lo - a)) (B2 / K_num)) (le_max_left _ (B3 / (c * α_lo - a)))
      dsimp only [M]; linarith
    have hM3 : B3 / (c * α_lo - a) < M := by
      have := le_max_right (max (B1 / (c * α_lo - a)) (B2 / K_num)) (B3 / (c * α_lo - a))
      dsimp only [M]; linarith
    refine ⟨M, hM_pos, Or.inl ⟨hrle, ?_, ?_⟩⟩
    · rw [hPhi_pM_0, hPhi_pM_1, div_lt_iff₀ (by positivity)]
      have h1 : B1 < M * (c * α_lo - a) := (div_lt_iff₀ hgap).mp hM1
      have h2 : c0 - α_lo * c1 < B1 := by dsimp only [B1]; linarith [le_abs_self (c0 - α_lo * c1)]
      dsimp only [c0, c1] at h2; nlinarith only [h1, h2]
    · intro α ⟨hα1, hα2⟩
      unfold yInt; simp only [mkP_zero, mkP_one]
      have hnum_eq : ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) * (Phi v_max) 1 -
          (Phi (mkP 0 (-M))) 1 * ((Phi v_max) 0 - α * (Phi v_max) 1) =
          K_num * M + (c0 * (Phi v_max) 1 - c1 * (Phi v_max) 0) := by
        rw [hPhi_pM_0, hPhi_pM_1]
        have hid := hPhi_key_id v_max
        dsimp only [K_num, c0, c1]
        linear_combination -(M) * hid
      have hnum_pos : 0 < K_num * M + (c0 * (Phi v_max) 1 - c1 * (Phi v_max) 0) := by
        have h1 : B2 < K_num * M := by have := (div_lt_iff₀ hK_num).mp hM2; linarith
        have h2 : -(c0 * (Phi v_max) 1 - c1 * (Phi v_max) 0) < B2 := by
          dsimp only [B2]; linarith [neg_le_abs (c0 * (Phi v_max) 1 - c1 * (Phi v_max) 0)]
        linarith
      have hden_eq : ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) -
          ((Phi v_max) 0 - α * (Phi v_max) 1) =
          (a - α * c) * M + ((c0 - (Phi v_max) 0) - α * (c1 - (Phi v_max) 1)) := by
        rw [hPhi_pM_0, hPhi_pM_1]; dsimp only [c0, c1]; ring
      have hden_neg : (a - α * c) * M + ((c0 - (Phi v_max) 0) - α * (c1 - (Phi v_max) 1)) < 0 := by
        have h1 : B3 < (c * α_lo - a) * M := by have := (div_lt_iff₀ hgap).mp hM3; linarith
        have hα_abs : |α| ≤ |α_lo| + |α_hi| := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le α_lo, le_abs_self α_hi, abs_nonneg α_lo, abs_nonneg α_hi]
        have hterm2 : -α * (c1 - (Phi v_max) 1) ≤ (|α_lo| + |α_hi|) * |c1 - (Phi v_max) 1| := by
          have hle1 : -α * (c1 - (Phi v_max) 1) ≤ |α| * |c1 - (Phi v_max) 1| := by
            have := le_abs_self (-α * (c1 - (Phi v_max) 1))
            rwa [abs_mul, abs_neg] at this
          exact hle1.trans (mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _))
        have hterm1 : c0 - (Phi v_max) 0 ≤ |c0 - (Phi v_max) 0| := le_abs_self _
        have hcoeff : a - α * c ≤ -(c * α_lo - a) := by nlinarith only [hc_pos, hα1]
        have hMcoeff : (a - α * c) * M ≤ -(c * α_lo - a) * M :=
          mul_le_mul_of_nonneg_right hcoeff hM_pos.le
        dsimp only [B3] at h1; linarith
      rw [hnum_eq, hden_eq]
      exact div_neg_of_pos_of_neg hnum_pos hden_neg
  · have hgap : 0 < a - c * α_hi := by
      have : α_hi < a / c := lt_of_lt_of_le hα_order.2.2 hrge
      have := (lt_div_iff₀ hc_pos).mp this; linarith
    set B1 := |α_hi * c1 - c0| + 1
    set B2 := |c0 * (Phi u_min) 1 - c1 * (Phi u_min) 0| + 1
    set B3 := |c0 - (Phi u_min) 0| + (|α_lo| + |α_hi|) * |c1 - (Phi u_min) 1| + 1
    set K_num := (a ^ 2 + c ^ 2) * (q 0 - u_min 0)
    have hK_num : 0 < K_num := mul_pos (by positivity) (by linarith only [hu_lt_q])
    let M := max (max (B1 / (a - c * α_hi)) (B2 / K_num)) (B3 / (a - c * α_hi)) + 1
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ B1 / (a - c * α_hi) := div_nonneg (by positivity) hgap.le
      have h2 : B1 / (a - c * α_hi) ≤ max (max (B1 / (a - c * α_hi)) (B2 / K_num)) (B3 / (a - c * α_hi)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [M]; linarith
    have hM1 : B1 / (a - c * α_hi) < M := by
      have := le_trans (le_max_left (B1 / (a - c * α_hi)) (B2 / K_num)) (le_max_left _ (B3 / (a - c * α_hi)))
      dsimp only [M]; linarith
    have hM2 : B2 / K_num < M := by
      have := le_trans (le_max_right (B1 / (a - c * α_hi)) (B2 / K_num)) (le_max_left _ (B3 / (a - c * α_hi)))
      dsimp only [M]; linarith
    have hM3 : B3 / (a - c * α_hi) < M := by
      have := le_max_right (max (B1 / (a - c * α_hi)) (B2 / K_num)) (B3 / (a - c * α_hi))
      dsimp only [M]; linarith
    refine ⟨M, hM_pos, Or.inr ⟨hrge, ?_, ?_⟩⟩
    · rw [hPhi_pM_0, hPhi_pM_1, lt_div_iff₀ (by positivity)]
      have h1 : B1 < M * (a - c * α_hi) := (div_lt_iff₀ hgap).mp hM1
      have h2 : α_hi * c1 - c0 < B1 := by dsimp only [B1]; linarith [le_abs_self (α_hi * c1 - c0)]
      dsimp only [c0, c1] at h2; nlinarith only [h1, h2]
    · intro α ⟨hα1, hα2⟩
      unfold yInt; simp only [mkP_zero, mkP_one]
      have hnum_eq : ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) * (Phi u_min) 1 -
          (Phi (mkP 0 (-M))) 1 * ((Phi u_min) 0 - α * (Phi u_min) 1) =
          -K_num * M + (c0 * (Phi u_min) 1 - c1 * (Phi u_min) 0) := by
        rw [hPhi_pM_0, hPhi_pM_1]
        have hid := hPhi_key_id u_min
        dsimp only [K_num, c0, c1]
        linear_combination -(M) * hid
      have hnum_neg : -K_num * M + (c0 * (Phi u_min) 1 - c1 * (Phi u_min) 0) < 0 := by
        have h1 : B2 < K_num * M := by have := (div_lt_iff₀ hK_num).mp hM2; linarith
        have h2 : c0 * (Phi u_min) 1 - c1 * (Phi u_min) 0 < B2 := by
          dsimp only [B2]; linarith [le_abs_self (c0 * (Phi u_min) 1 - c1 * (Phi u_min) 0)]
        linarith
      have hden_eq : ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) -
          ((Phi u_min) 0 - α * (Phi u_min) 1) =
          (a - α * c) * M + ((c0 - (Phi u_min) 0) - α * (c1 - (Phi u_min) 1)) := by
        rw [hPhi_pM_0, hPhi_pM_1]; dsimp only [c0, c1]; ring
      have hden_pos : 0 < (a - α * c) * M + ((c0 - (Phi u_min) 0) - α * (c1 - (Phi u_min) 1)) := by
        have h1 : B3 < (a - c * α_hi) * M := by have := (div_lt_iff₀ hgap).mp hM3; linarith
        have hα_abs : |α| ≤ |α_lo| + |α_hi| := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le α_lo, le_abs_self α_hi, abs_nonneg α_lo, abs_nonneg α_hi]
        have hterm2 : α * (c1 - (Phi u_min) 1) ≤ (|α_lo| + |α_hi|) * |c1 - (Phi u_min) 1| := by
          have hle1 : α * (c1 - (Phi u_min) 1) ≤ |α| * |c1 - (Phi u_min) 1| := by
            have := le_abs_self (α * (c1 - (Phi u_min) 1))
            rwa [abs_mul] at this
          exact hle1.trans (mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _))
        have hterm1 : -(c0 - (Phi u_min) 0) ≤ |c0 - (Phi u_min) 0| := neg_le_abs _
        have hcoeff : a - c * α_hi ≤ a - α * c := by nlinarith only [hc_pos, hα2]
        have hMcoeff : (a - c * α_hi) * M ≤ (a - α * c) * M :=
          mul_le_mul_of_nonneg_right hcoeff hM_pos.le
        dsimp only [B3] at h1; linarith
      rw [hnum_eq, hden_eq]
      exact div_neg_of_neg_of_pos hnum_neg hden_pos

private lemma solve_H2_all_pos {A2 A2' E2 : Finset P}
    (hGP2 : GeneralPosition A2)
    (hmin2 : ∀ B : Finset P, GeneralPosition B → B.card = A2.card → rectCross A2 ≤ rectCross B)
    (hA2_ins : insert (mkP 0 0) A2' = A2)
    (hA2'_pos : ∀ q ∈ A2', 0 < q 1)
    (hA2'_nz : ∀ q ∈ A2', q 0 ≠ 0)
    (hA2'_bal :
      ((A2'.filter (fun q => q 0 < 0)).card : ℤ) ≤ ((A2'.filter (fun q => 0 < q 0)).card : ℤ) + 1 ∧
      ((A2'.filter (fun q => 0 < q 0)).card : ℤ) ≤ ((A2'.filter (fun q => q 0 < 0)).card : ℤ) + 1)
    (hA2'_nonvert : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → a 0 ≠ b 0)
    (hA2'_dist : ∀ a ∈ A2', ∀ b ∈ A2', ∀ c ∈ A2', ∀ d ∈ A2',
      a ≠ b → c ≠ d → ({a, b} : Finset P) ≠ {c, d} → yInt a b ≠ yInt c d)
    (hall_yInt_pos : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → 0 < yInt a b)
    (hA2'_card3 : 3 ≤ A2'.card)
    (hE2_card : 4 ≤ E2.card)
    (hE2_ext : ∀ x ∈ E2, IsExtreme A2 x) : False := by
  classical
  have hA2'_ne : A2'.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image A2' (fun x => x 0) hA2'_ne with ⟨u_min, hu_mem, hu_min⟩
  rcases Finset.exists_max_image A2' (fun x => x 0) hA2'_ne with ⟨v_max, hv_mem, hv_max⟩
  have hLR_sum : (A2'.filter (fun q => q 0 < 0)).card + (A2'.filter (fun q => 0 < q 0)).card = A2'.card := by
    have hdisj : Disjoint (A2'.filter (fun q => q 0 < 0)) (A2'.filter (fun q => 0 < q 0)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
    have hunion : A2'.filter (fun q => q 0 < 0) ∪ A2'.filter (fun q => 0 < q 0) = A2' := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx =>
        (lt_or_gt_of_ne (hA2'_nz x hx)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hu_neg : u_min 0 < 0 := by
    rcases Finset.card_pos.mp (by omega : 0 < (A2'.filter (fun q => q 0 < 0)).card) with ⟨x, hx⟩
    simp only [Finset.mem_filter] at hx
    exact lt_of_le_of_lt (hu_min x hx.1) hx.2
  have hv_pos : 0 < v_max 0 := by
    rcases Finset.card_pos.mp (by omega : 0 < (A2'.filter (fun q => 0 < q 0)).card) with ⟨x, hx⟩
    simp only [Finset.mem_filter] at hx
    exact lt_of_lt_of_le hx.2 (hv_max x hx.1)
  have hdiff_ne : (E2 \ ({mkP 0 0, u_min, v_max} : Finset P)).Nonempty := by
    have h3 : ({mkP 0 0, u_min, v_max} : Finset P).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le u_min {v_max}; simp at this; omega)
    have := Finset.card_sdiff_add_card_inter E2 {mkP 0 0, u_min, v_max}
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := E2) (s₂ := {mkP 0 0, u_min, v_max}))
    exact Finset.card_pos.mp (by omega)
  rcases hdiff_ne with ⟨q, hq_sdiff⟩
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hq_sdiff
  rcases hq_sdiff with ⟨hqE2, hq_ne0', hq_neu', hq_nev'⟩
  have hq_ne0 : q ≠ mkP 0 0 := hq_ne0'
  have hq_neu : q ≠ u_min := hq_neu'
  have hq_nev : q ≠ v_max := hq_nev'
  have hq_ext : IsExtreme A2 q := hE2_ext q hqE2
  have hq_A2' : q ∈ A2' := by
    have hqA2 := hq_ext.1; rw [← hA2_ins] at hqA2
    exact (Finset.mem_insert.mp hqA2).resolve_left hq_ne0
  have hu_lt_q : u_min 0 < q 0 :=
    lt_of_le_of_ne (hu_min q hq_A2') (hA2'_nonvert u_min hu_mem q hq_A2' hq_neu.symm)
  have hq_lt_v : q 0 < v_max 0 :=
    lt_of_le_of_ne (hv_max q hq_A2') (hA2'_nonvert q hq_A2' v_max hv_mem hq_nev)
  have hq_above : 0 < side u_min v_max q := by
    have hs1 : 0 < side (mkP 0 0) v_max u_min := by
      unfold side; simp only [mkP_zero, mkP_one, sub_zero]
      nlinarith [hA2'_pos u_min hu_mem, hA2'_pos v_max hv_mem]
    have hs2 : 0 < side (mkP 0 0) q u_min := by
      unfold side; simp only [mkP_zero, mkP_one, sub_zero]
      rcases lt_or_gt_of_ne (hA2'_nz q hq_A2') with hqneg | hqpos
      · have hy := hall_yInt_pos u_min hu_mem q hq_A2' hq_neu.symm
        unfold yInt at hy
        have hden : u_min 0 - q 0 < 0 := by linarith
        have hnum : u_min 0 * q 1 - u_min 1 * q 0 < 0 := by
          by_contra h; push Not at h
          have := div_nonpos_of_nonneg_of_nonpos h hden.le; linarith
        linarith
      · nlinarith [hA2'_pos u_min hu_mem, hA2'_pos q hq_A2']
    have hs3 : 0 < side (mkP 0 0) v_max q := by
      unfold side; simp only [mkP_zero, mkP_one, sub_zero]
      rcases lt_or_gt_of_ne (hA2'_nz q hq_A2') with hqneg | hqpos
      · nlinarith [hA2'_pos v_max hv_mem, hA2'_pos q hq_A2']
      · have hy := hall_yInt_pos q hq_A2' v_max hv_mem hq_nev
        unfold yInt at hy
        have hden : q 0 - v_max 0 < 0 := by linarith
        have hnum : q 0 * v_max 1 - q 1 * v_max 0 < 0 := by
          by_contra h; push Not at h
          have := div_nonpos_of_nonneg_of_nonpos h hden.le; linarith
        linarith
    have hne4 : side u_min v_max q ≠ 0 := side_ne_zero_of_gp (hA2_ins ▸ hGP2)
      (Finset.mem_insert_of_mem hu_mem) (Finset.mem_insert_of_mem hv_mem)
      (Finset.mem_insert_of_mem hq_A2') (by intro h; rw [h] at hu_neg; linarith) hq_neu.symm hq_nev.symm
    by_contra hle
    have hneg4 : side u_min v_max q < 0 := lt_of_le_of_ne (not_lt.mp hle) hne4
    have hs4 : 0 < side q v_max u_min := by
      rw [side_swap_13]; linarith
    have hmem_tri : q ∈ convexHull ℝ ({mkP 0 0, v_max, u_min} : Set P) := by
      rw [mem_convexHull_triple_iff hs1.ne' hs4.ne' hs2.ne' hs3.ne']
      left; exact ⟨hs1, hs4, hs2, hs3⟩
    have hsub_er : ({mkP 0 0, v_max, u_min} : Set P) ⊆ ((A2.erase q : Finset P) : Set P) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [Finset.mem_coe, Finset.mem_erase]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hq_ne0.symm, hA2_ins ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨hq_nev.symm, hA2_ins ▸ Finset.mem_insert_of_mem hv_mem⟩
      · exact ⟨hq_neu.symm, hA2_ins ▸ Finset.mem_insert_of_mem hu_mem⟩
    exact hq_ext.2 (convexHull_mono hsub_er hmem_tri)
  rcases exists_strict_supporting_functional hq_ext with ⟨a, b, hg⟩
  have hb_neg : b < 0 := by
    have hgu := hg u_min (Finset.mem_erase.mpr ⟨hq_neu.symm, hA2_ins ▸ Finset.mem_insert_of_mem hu_mem⟩)
    have hgv := hg v_max (Finset.mem_erase.mpr ⟨hq_nev.symm, hA2_ins ▸ Finset.mem_insert_of_mem hv_mem⟩)
    set lam := (q 0 - u_min 0) / (v_max 0 - u_min 0)
    have hden : 0 < v_max 0 - u_min 0 := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hden
    have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
    have hcomb : a * q 0 + b * q 1 <
        (1 - lam) * (a * u_min 0 + b * u_min 1) + lam * (a * v_max 0 + b * v_max 1) := by
      nlinarith only [hgu, hgv, hlam0, hlam1]
    have hx_eq : (1 - lam) * u_min 0 + lam * v_max 0 = q 0 := by
      dsimp only [lam]; field_simp [hden.ne']; ring
    have hy_diff : q 1 - ((1 - lam) * u_min 1 + lam * v_max 1) =
        side u_min v_max q / (v_max 0 - u_min 0) := by
      dsimp only [lam]; unfold side; field_simp [hden.ne']; ring
    have hy_pos : 0 < q 1 - ((1 - lam) * u_min 1 + lam * v_max 1) := by
      rw [hy_diff]; exact div_pos hq_above hden
    have hax : (1 - lam) * (a * u_min 0) + lam * (a * v_max 0) = a * q 0 := by
      linear_combination a * hx_eq
    have hstep : 0 < b * (((1 - lam) * u_min 1 + lam * v_max 1) - q 1) := by
      linarith only [hcomb, hax]
    nlinarith only [hstep, hy_pos]
  set c := -b
  have hc_pos : 0 < c := by linarith only [hb_neg]
  have hdetPhi : (-c) * (-c) - (-a) * a ≠ 0 := by
    have hpos : 0 < (-c) * (-c) - (-a) * a := by nlinarith only [hc_pos, sq_nonneg a]
    exact hpos.ne'
  let Phi : P ≃ᵃ[ℝ] P := mkAffEquiv (-c) (-a) a (-c)
    (c * q 0 + a * q 1) (-a * q 0 + c * q 1) hdetPhi
  have hPhi_q : Phi q = mkP 0 0 := p_ext
    (by rw [mkAffEquiv_apply_zero, mkP_zero]; ring)
    (by rw [mkAffEquiv_apply_one, mkP_one]; ring)
  have hPhi_y : ∀ x : P, (Phi x) 1 = (a * x 0 + b * x 1) - (a * q 0 + b * q 1) := fun x => by
    rw [mkAffEquiv_apply_one]; dsimp only [c]; ring
  have hPhi_A2'_pos : ∀ x ∈ A2'.erase q, 0 < (Phi x) 1 := by
    intro x hx
    rw [hPhi_y]
    have hxer := Finset.mem_erase.mp hx
    have := hg x (Finset.mem_erase.mpr ⟨hxer.1, hA2_ins ▸ Finset.mem_insert_of_mem hxer.2⟩)
    linarith
  have hPhi_p0_pos : 0 < (Phi (mkP 0 0)) 1 := by
    rw [hPhi_y]
    have := hg (mkP 0 0) (Finset.mem_erase.mpr ⟨hq_ne0.symm, hA2_ins ▸ Finset.mem_insert_self _ _⟩)
    linarith
  have hPhi_pM_0 : ∀ M : ℝ, (Phi (mkP 0 (-M))) 0 = a * M + (Phi (mkP 0 0)) 0 := fun M => by
    simp only [Phi, mkAffEquiv_apply_zero, mkP_zero, mkP_one]; ring
  have hPhi_pM_1 : ∀ M : ℝ, (Phi (mkP 0 (-M))) 1 = c * M + (Phi (mkP 0 0)) 1 := fun M => by
    simp only [Phi, mkAffEquiv_apply_one, mkP_zero, mkP_one]; ring
  have hPhi_key_id : ∀ x : P, c * (Phi x) 0 - a * (Phi x) 1 = -(a ^ 2 + c ^ 2) * (x 0 - q 0) :=
    fun x => by rw [mkAffEquiv_apply_zero, mkAffEquiv_apply_one]; ring
  let r_lim : ℝ := a / c
  let S_fix : Finset ℝ := (A2'.erase q).image (fun x => (Phi x) 0 / (Phi x) 1)
  have hSfix_inj : Set.InjOn (fun x : P => (Phi x) 0 / (Phi x) 1) ((A2'.erase q : Finset P) : Set P) := by
    intro u hu v hv heq
    by_contra huv
    have hu1 := hPhi_A2'_pos u hu; have hv1 := hPhi_A2'_pos v hv
    have hside0 : side (Phi q) (Phi u) (Phi v) = 0 := by
      rw [hPhi_q]; unfold side; simp only [mkP_zero, mkP_one, sub_zero]
      have := (div_eq_div_iff hu1.ne' hv1.ne').mp heq; linarith
    rw [side_mkAffEquiv] at hside0
    have hside0' : side q u v = 0 := (mul_eq_zero.mp hside0).resolve_left hdetPhi
    exact side_ne_zero_of_gp (hA2_ins ▸ hGP2)
      (Finset.mem_insert_of_mem hq_A2')
      (Finset.mem_insert_of_mem (Finset.mem_erase.mp hu).2)
      (Finset.mem_insert_of_mem (Finset.mem_erase.mp hv).2)
      (Finset.mem_erase.mp hu).1.symm (Finset.mem_erase.mp hv).1.symm huv hside0'
  have hrlim_not : r_lim ∉ S_fix := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
    have hx1 := hPhi_A2'_pos x hx
    have h1 : c * (Phi x) 0 - a * (Phi x) 1 = 0 := by
      have := (div_eq_div_iff hx1.ne' hc_pos.ne').mp heq; linarith
    rw [hPhi_key_id] at h1
    have hxq : x 0 = q 0 := by
      have hpos : 0 < a ^ 2 + c ^ 2 := by positivity
      nlinarith only [h1, hpos]
    exact hA2'_nonvert x (Finset.mem_erase.mp hx).2 q hq_A2' (Finset.mem_erase.mp hx).1 hxq
  let S_lim : Finset ℝ := insert r_lim S_fix
  have hSlim_card : 3 ≤ S_lim.card := by
    rw [Finset.card_insert_of_notMem hrlim_not, Finset.card_image_of_injOn hSfix_inj,
        Finset.card_erase_of_mem hq_A2']
    omega
  rcases exists_balanced_gap hSlim_card with ⟨t1, t2, ht12, ht12_split, ht12_bal1, ht12_bal2⟩
  let α_lo := (2 * t1 + t2) / 3
  let α_hi := (t1 + 2 * t2) / 3
  have hα_order : t1 < α_lo ∧ α_lo < α_hi ∧ α_hi < t2 := by
    dsimp only [α_lo, α_hi]; exact ⟨by linarith, by linarith, by linarith⟩
  have hcases_M := exists_pushout_M hc_pos hu_lt_q hq_lt_v ht12 ht12_split
    hPhi_p0_pos hPhi_pM_0 hPhi_pM_1 hPhi_key_id
  change ∃ M : ℝ, 0 < M ∧
    ((r_lim ≤ t1 ∧ (Phi (mkP 0 (-M))) 0 / (Phi (mkP 0 (-M))) 1 < α_lo ∧
      ∀ α ∈ Set.Ioo α_lo α_hi,
        yInt (mkP ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) ((Phi (mkP 0 (-M))) 1))
             (mkP ((Phi v_max) 0 - α * (Phi v_max) 1) ((Phi v_max) 1)) < 0) ∨
     (t2 ≤ r_lim ∧ α_hi < (Phi (mkP 0 (-M))) 0 / (Phi (mkP 0 (-M))) 1 ∧
      ∀ α ∈ Set.Ioo α_lo α_hi,
        yInt (mkP ((Phi (mkP 0 (-M))) 0 - α * (Phi (mkP 0 (-M))) 1) ((Phi (mkP 0 (-M))) 1))
             (mkP ((Phi u_min) 0 - α * (Phi u_min) 1) ((Phi u_min) 1)) < 0)) at hcases_M
  rcases hcases_M with ⟨M, hM_pos, hM_branch⟩
  have hM_big2 : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → -yInt a b < M := fun a ha b hb hab => by
    linarith [hall_yInt_pos a ha b hb hab]
  have houtM := outward_halving_bound (hA2_ins ▸ hGP2) hA2'_pos hA2'_nz hA2'_bal
    hA2'_nonvert hA2'_dist hM_pos hM_big2
  set pM := mkP 0 (-M)
  let BM := insert pM A2'
  have hBM_GP : GeneralPosition BM := houtM.2.1
  have hBM_card : BM.card = A2.card := by
    rw [Finset.card_insert_of_notMem houtM.1, ← hA2_ins,
        Finset.card_insert_of_notMem (fun h => by have := hA2'_pos _ h; simp at this)]
  have hBM_rc : rectCross BM = rectCross A2 := by
    have := houtM.2.2.2.1 hall_yInt_pos; rwa [hA2_ins] at this
  let B3 := BM.image Phi
  have hB3_GP : GeneralPosition B3 := gp_image_mkAffEquiv hBM_GP _ _ _ _ _ _ hdetPhi
  have hB3_card : B3.card = A2.card := by rw [Finset.card_image_of_injective BM Phi.injective, hBM_card]
  have hB3_rc : rectCross B3 = rectCross A2 := by rw [rectCross_image_affineEquiv BM Phi, hBM_rc]
  have hq_BM : q ∈ BM := Finset.mem_insert_of_mem hq_A2'
  have hpM_neq : pM ≠ q := fun h => houtM.1 (h.symm ▸ hq_A2')
  have hBM_er_eq : BM.erase q = insert pM (A2'.erase q) := by
    ext x; simp only [BM, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxq, rfl | hx⟩
      · left; rfl
      · right; exact ⟨hxq, hx⟩
    · rintro (rfl | ⟨hxq, hx⟩)
      · exact ⟨hpM_neq, Or.inl rfl⟩
      · exact ⟨hxq, Or.inr hx⟩
  let B3' := (BM.erase q).image Phi
  have hB3_ins : insert (mkP 0 0) B3' = B3 := by
    rw [← hPhi_q, ← Finset.image_insert, Finset.insert_erase hq_BM]
  have hB3'_pos : ∀ x ∈ B3', 0 < x 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [hBM_er_eq, Finset.mem_insert] at hy
    rcases hy with rfl | hy'
    · dsimp only [pM]; rw [hPhi_pM_1]; positivity
    · exact hPhi_A2'_pos y hy'
  rcases exists_good_shear_in_Ioo (hB3_ins ▸ hB3_GP) hB3'_pos hα_order.2.1 with
    ⟨α2, hα2_Ioo, hα2_nonvert, hα2_dist⟩
  have hdet3 : (1 : ℝ) * 1 - (-α2) * 0 ≠ 0 := by norm_num
  let e3 : P ≃ᵃ[ℝ] P := mkAffEquiv 1 (-α2) 0 1 0 0 hdet3
  let B4 := B3.image e3
  have hB4_GP : GeneralPosition B4 := gp_image_mkAffEquiv hB3_GP _ _ _ _ _ _ hdet3
  have hB4_card : B4.card = A2.card := by rw [Finset.card_image_of_injective B3 e3.injective, hB3_card]
  have hB4_rc : rectCross B4 = rectCross A2 := by rw [rectCross_image_affineEquiv B3 e3, hB3_rc]
  have he3_apply : ∀ x : P, e3 x = mkP (x 0 - α2 * x 1) (x 1) := fun x =>
    p_ext (by rw [mkAffEquiv_apply_zero, mkP_zero]; ring) (by rw [mkAffEquiv_apply_one, mkP_one]; ring)
  have he30 : e3 (mkP 0 0) = mkP 0 0 := by rw [he3_apply]; simp
  let B4' := B3'.image e3
  have hB4_ins : insert (mkP 0 0) B4' = B4 := by rw [← he30, ← Finset.image_insert, hB3_ins]
  have hB4'_pos : ∀ x ∈ B4', 0 < x 1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [he3_apply, mkP_one]; exact hB3'_pos y hy
  have hB4'_nz : ∀ x ∈ B4', x 0 ≠ 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [he3_apply, mkP_zero]
    have hz1 : 0 < (Phi z) 1 := hB3'_pos (Phi z) (Finset.mem_image_of_mem Phi hz)
    intro h0
    have hrat : (Phi z) 0 / (Phi z) 1 = α2 := by rw [div_eq_iff hz1.ne']; linarith
    rw [hBM_er_eq, Finset.mem_insert] at hz
    rcases hz with rfl | hz'
    · rcases hM_branch with ⟨_, hlt, _⟩ | ⟨_, hgt, _⟩
      · linarith [hα2_Ioo.1]
      · linarith [hα2_Ioo.2]
    · rcases ht12_split _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz')) with hle | hge
      · linarith [hα_order.1, hα2_Ioo.1]
      · linarith [hα_order.2.2, hα2_Ioo.2]
  have hB4'_bal :
      ((B4'.filter (fun x => x 0 < 0)).card : ℤ) ≤ ((B4'.filter (fun x => 0 < x 0)).card : ℤ) + 1 ∧
      ((B4'.filter (fun x => 0 < x 0)).card : ℤ) ≤ ((B4'.filter (fun x => x 0 < 0)).card : ℤ) + 1 := by
    let f : P → ℝ := fun z => if z = pM then r_lim else (Phi z) 0 / (Phi z) 1
    have hL : (B4'.filter (fun x => x 0 < 0)).card = (S_lim.filter (fun s => s ≤ t1)).card := by
      refine Finset.card_bij (fun x _ => f (Phi.symm (e3.symm x))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, B4', B3', Finset.mem_image] at hx
        rcases hx with ⟨⟨y, ⟨z, hz, rfl⟩, rfl⟩, hxneg⟩
        simp only [AffineEquiv.symm_apply_apply]
        rw [he3_apply, mkP_zero] at hxneg
        have hz1 := hB3'_pos (Phi z) (Finset.mem_image_of_mem Phi hz)
        have hlt : (Phi z) 0 / (Phi z) 1 < α2 := (div_lt_iff₀ hz1).mpr (by linarith)
        rw [hBM_er_eq, Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · simp only [f, ↓reduceIte]
          rcases hM_branch with ⟨hrle, _, _⟩ | ⟨_, hgt, _⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hrle⟩
          · linarith [hα2_Ioo.2]
        · have hzpM : z ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz').2)
          simp only [f, hzpM, ↓reduceIte]
          have hmem : (Phi z) 0 / (Phi z) 1 ∈ S_lim :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz')
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          rcases ht12_split _ hmem with hle | hge
          · exact hle
          · linarith [hα_order.2.2, hα2_Ioo.2]
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, B4', B3', Finset.mem_image] at hx1 hx2
        rcases hx1.1 with ⟨_, ⟨z1, hz1, rfl⟩, rfl⟩
        rcases hx2.1 with ⟨_, ⟨z2, hz2, rfl⟩, rfl⟩
        simp only [AffineEquiv.symm_apply_apply] at heq
        rw [hBM_er_eq, Finset.mem_insert] at hz1 hz2
        rcases hz1 with rfl | hz1' <;> rcases hz2 with rfl | hz2'
        · rfl
        · have hz2ne : z2 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz2').2)
          simp only [f, ↓reduceIte, hz2ne] at heq
          exact absurd (heq ▸ Finset.mem_image_of_mem (fun x : P => (Phi x) 0 / (Phi x) 1) hz2') hrlim_not
        · have hz1ne : z1 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz1').2)
          simp only [f, ↓reduceIte, hz1ne] at heq
          exact absurd (heq.symm ▸ Finset.mem_image_of_mem (fun x : P => (Phi x) 0 / (Phi x) 1) hz1') hrlim_not
        · have hz1ne : z1 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz1').2)
          have hz2ne : z2 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz2').2)
          simp only [f, hz1ne, hz2ne, ↓reduceIte] at heq
          rw [hSfix_inj hz1' hz2' heq]
      · intro s hs
        simp only [Finset.mem_filter, S_lim, Finset.mem_insert] at hs
        rcases hs with ⟨rfl | hsfix, hle⟩
        · refine ⟨e3 (Phi pM), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e3
            (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_self _ _)), ?_⟩,
            by simp [f]⟩
          rw [he3_apply, mkP_zero]
          rcases hM_branch with ⟨_, hlt, _⟩ | ⟨hrge, _, _⟩
          · have hpM1 : 0 < (Phi pM) 1 := by dsimp only [pM]; rw [hPhi_pM_1]; positivity
            have : (Phi pM) 0 / (Phi pM) 1 < α2 := lt_trans hlt hα2_Ioo.1
            have := (div_lt_iff₀ hpM1).mp this; linarith
          · linarith
        · rcases Finset.mem_image.mp hsfix with ⟨z, hz, rfl⟩
          have hzpM : z ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz).2)
          refine ⟨e3 (Phi z), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e3
            (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_of_mem hz)), ?_⟩,
            by simp [f, hzpM]⟩
          rw [he3_apply, mkP_zero]
          have hz1 := hPhi_A2'_pos z hz
          have : (Phi z) 0 / (Phi z) 1 < α2 := by linarith [hα_order.1, hα2_Ioo.1]
          have := (div_lt_iff₀ hz1).mp this; linarith
    have hR : (B4'.filter (fun x => 0 < x 0)).card = (S_lim.filter (fun s => t2 ≤ s)).card := by
      refine Finset.card_bij (fun x _ => f (Phi.symm (e3.symm x))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, B4', B3', Finset.mem_image] at hx
        rcases hx with ⟨⟨y, ⟨z, hz, rfl⟩, rfl⟩, hxpos⟩
        simp only [AffineEquiv.symm_apply_apply]
        rw [he3_apply, mkP_zero] at hxpos
        have hz1 := hB3'_pos (Phi z) (Finset.mem_image_of_mem Phi hz)
        have hgt : α2 < (Phi z) 0 / (Phi z) 1 := (lt_div_iff₀ hz1).mpr (by linarith)
        rw [hBM_er_eq, Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · simp only [f, ↓reduceIte]
          rcases hM_branch with ⟨_, hlt, _⟩ | ⟨hrge, _, _⟩
          · linarith [hα2_Ioo.1]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hrge⟩
        · have hzpM : z ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz').2)
          simp only [f, hzpM, ↓reduceIte]
          have hmem : (Phi z) 0 / (Phi z) 1 ∈ S_lim :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz')
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          rcases ht12_split _ hmem with hle | hge
          · linarith [hα_order.1, hα2_Ioo.1]
          · exact hge
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, B4', B3', Finset.mem_image] at hx1 hx2
        rcases hx1.1 with ⟨_, ⟨z1, hz1, rfl⟩, rfl⟩
        rcases hx2.1 with ⟨_, ⟨z2, hz2, rfl⟩, rfl⟩
        simp only [AffineEquiv.symm_apply_apply] at heq
        rw [hBM_er_eq, Finset.mem_insert] at hz1 hz2
        rcases hz1 with rfl | hz1' <;> rcases hz2 with rfl | hz2'
        · rfl
        · have hz2ne : z2 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz2').2)
          simp only [f, ↓reduceIte, hz2ne] at heq
          exact absurd (heq ▸ Finset.mem_image_of_mem (fun x : P => (Phi x) 0 / (Phi x) 1) hz2') hrlim_not
        · have hz1ne : z1 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz1').2)
          simp only [f, ↓reduceIte, hz1ne] at heq
          exact absurd (heq.symm ▸ Finset.mem_image_of_mem (fun x : P => (Phi x) 0 / (Phi x) 1) hz1') hrlim_not
        · have hz1ne : z1 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz1').2)
          have hz2ne : z2 ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz2').2)
          simp only [f, hz1ne, hz2ne, ↓reduceIte] at heq
          rw [hSfix_inj hz1' hz2' heq]
      · intro s hs
        simp only [Finset.mem_filter, S_lim, Finset.mem_insert] at hs
        rcases hs with ⟨rfl | hsfix, hge⟩
        · refine ⟨e3 (Phi pM), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e3
            (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_self _ _)), ?_⟩,
            by simp [f]⟩
          rw [he3_apply, mkP_zero]
          rcases hM_branch with ⟨hrle, _, _⟩ | ⟨_, hgt, _⟩
          · linarith
          · have hpM1 : 0 < (Phi pM) 1 := by dsimp only [pM]; rw [hPhi_pM_1]; positivity
            have : α2 < (Phi pM) 0 / (Phi pM) 1 := lt_trans hα2_Ioo.2 hgt
            have := (lt_div_iff₀ hpM1).mp this; linarith
        · rcases Finset.mem_image.mp hsfix with ⟨z, hz, rfl⟩
          have hzpM : z ≠ pM := fun h => houtM.1 (h ▸ (Finset.mem_erase.mp hz).2)
          refine ⟨e3 (Phi z), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e3
            (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_of_mem hz)), ?_⟩,
            by simp [f, hzpM]⟩
          rw [he3_apply, mkP_zero]
          have hz1 := hPhi_A2'_pos z hz
          have : α2 < (Phi z) 0 / (Phi z) 1 := by linarith [hα_order.2.2, hα2_Ioo.2]
          have := (lt_div_iff₀ hz1).mp this; linarith
    rw [hL, hR]; exact ⟨ht12_bal1, ht12_bal2⟩
  have hB4'_nonvert : ∀ x ∈ B4', ∀ y ∈ B4', x ≠ y → x 0 ≠ y 0 := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rw [he3_apply, he3_apply, mkP_zero, mkP_zero]
    exact hα2_nonvert u hu v hv (fun h => hxy (congrArg e3 h))
  have hB4'_dist : ∀ x ∈ B4', ∀ y ∈ B4', ∀ z ∈ B4', ∀ w ∈ B4',
      x ≠ y → z ≠ w → ({x, y} : Finset P) ≠ {z, w} → yInt x y ≠ yInt z w := by
    intro x hx y hy z hz w hw hxy hzw hne
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
    rw [he3_apply, he3_apply, he3_apply, he3_apply]
    apply hα2_dist u hu v hv r hr s hs (fun h => hxy (congrArg e3 h)) (fun h => hzw (congrArg e3 h))
    intro hpair; apply hne
    have : ({u, v} : Finset P).image e3 = ({r, s} : Finset P).image e3 := congrArg (·.image e3) hpair
    simpa using this
  have hNeg2 : ∃ x ∈ B4', ∃ y ∈ B4', x ≠ y ∧ yInt x y < 0 := by
    have hpM_B4' : e3 (Phi pM) ∈ B4' :=
      Finset.mem_image_of_mem e3 (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_self _ _))
    rcases hM_branch with ⟨_, _, hyneg⟩ | ⟨_, _, hyneg⟩
    · have hv_B4' : e3 (Phi v_max) ∈ B4' := Finset.mem_image_of_mem e3
        (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hq_nev.symm, hv_mem⟩)))
      refine ⟨e3 (Phi pM), hpM_B4', e3 (Phi v_max), hv_B4',
        fun h => houtM.1 ((Phi.injective (e3.injective h)).symm ▸ hv_mem), ?_⟩
      rw [he3_apply, he3_apply]
      exact hyneg α2 hα2_Ioo
    · have hu_B4' : e3 (Phi u_min) ∈ B4' := Finset.mem_image_of_mem e3
        (Finset.mem_image_of_mem Phi (hBM_er_eq.symm ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hq_neu.symm, hu_mem⟩)))
      refine ⟨e3 (Phi pM), hpM_B4', e3 (Phi u_min), hu_B4',
        fun h => houtM.1 ((Phi.injective (e3.injective h)).symm ▸ hu_mem), ?_⟩
      rw [he3_apply, he3_apply]
      exact hyneg α2 hα2_Ioo
  let M2 : ℝ := (B4'.offDiag.image (fun pq => |yInt pq.1 pq.2|)).sup' (by
    rcases hNeg2 with ⟨x, hx, y, hy, hxy, _⟩
    exact ⟨|yInt x y|, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩) id + 1
  have hM2_pos : 0 < M2 := by
    dsimp only [M2]
    rcases hNeg2 with ⟨x, hx, y, hy, hxy, _⟩
    have hmem : |yInt x y| ∈ B4'.offDiag.image (fun pq => |yInt pq.1 pq.2|) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    have hle := Finset.le_sup' id hmem
    dsimp only [id] at hle
    linarith [abs_nonneg (yInt x y)]
  have hM2_big : ∀ x ∈ B4', ∀ y ∈ B4', x ≠ y → -yInt x y < M2 := by
    intro x hx y hy hxy
    have hmem : |yInt x y| ∈ B4'.offDiag.image (fun pq => |yInt pq.1 pq.2|) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    have hle := Finset.le_sup' id hmem
    dsimp only [M2, id] at hle ⊢
    linarith [neg_le_abs (yInt x y)]
  have hout2 := outward_halving_bound (hB4_ins ▸ hB4_GP) hB4'_pos hB4'_nz hB4'_bal
    hB4'_nonvert hB4'_dist hM2_pos hM2_big
  have hCcard : (insert (mkP 0 (-M2)) B4').card = A2.card := by
    rw [Finset.card_insert_of_notMem hout2.1, ← hB4_card, ← hB4_ins,
        Finset.card_insert_of_notMem (fun h => by have := hB4'_pos _ h; simp at this)]
  have hlt := hout2.2.2.2.2 hNeg2
  rw [hB4_ins, hB4_rc] at hlt
  have hle := hmin2 (insert (mkP 0 (-M2)) B4') hout2.2.1 hCcard
  omega

private theorem solve_H2 : OMA.R_wp_crossing_number_R1.H2 := by
  classical
  intro A hGP hmin
  by_contra hno
  push Not at hno
  rcases exists_extreme_hull_subset A with ⟨E, hEA, hAE, hEext⟩
  have hEcard4 : 4 ≤ E.card := by
    by_contra hlt
    exact hno E hEA (by omega) hAE
  have hAcard4 : 4 ≤ A.card := hEcard4.trans (Finset.card_le_card hEA)
  rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨p, hpE⟩
  have hp_ext : IsExtreme A p := hEext p hpE
  rcases exists_strict_supporting_functional hp_ext with ⟨a0, b0, hsupp⟩
  have hab0_ne : a0 ^ 2 + b0 ^ 2 ≠ 0 := by
    have hne : (A.erase p).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hp_ext.1]; omega)
    rcases hne with ⟨q, hq⟩
    have hlt := hsupp q hq
    intro h0
    have ha0 : a0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg b0]
    have hb0 : b0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg b0]
    rw [ha0, hb0] at hlt; linarith
  have hdet1 : b0 * b0 - (-a0) * a0 ≠ 0 := by convert hab0_ne using 1; ring
  let e1 : P ≃ᵃ[ℝ] P := mkAffEquiv b0 (-a0) a0 b0
    (-(b0 * p 0 - a0 * p 1)) (-(a0 * p 0 + b0 * p 1)) hdet1
  let A1 := A.image e1
  have hGP1 : GeneralPosition A1 := gp_image_mkAffEquiv hGP _ _ _ _ _ _ hdet1
  have hcard1 : A1.card = A.card := Finset.card_image_of_injective A e1.injective
  have hrc1 : rectCross A1 = rectCross A := rectCross_image_affineEquiv A e1
  have he1p : e1 p = mkP 0 0 := p_ext
    (by rw [mkAffEquiv_apply_zero, mkP_zero]; ring)
    (by rw [mkAffEquiv_apply_one, mkP_one]; ring)
  let A1' := A1.erase (mkP 0 0)
  have hA1_ins : insert (mkP 0 0) A1' = A1 :=
    Finset.insert_erase (he1p ▸ Finset.mem_image_of_mem e1 hp_ext.1)
  have hA1'_pos : ∀ q ∈ A1', 0 < q 1 := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hq0, hq1⟩
    rcases Finset.mem_image.mp hq1 with ⟨x, hxA, rfl⟩
    have hxp : x ≠ p := fun h => hq0 (by rw [h, he1p])
    have hlt := hsupp x (Finset.mem_erase.mpr ⟨hxp, hxA⟩)
    rw [mkAffEquiv_apply_one]; linarith
  have hA1'_card : 3 ≤ A1'.card := by
    have : A1'.card = A1.card - 1 := Finset.card_erase_of_mem (he1p ▸ Finset.mem_image_of_mem e1 hp_ext.1)
    omega
  let S1 := A1'.image (fun q => q 0 / q 1)
  have hS1_inj : Set.InjOn (fun q : P => q 0 / q 1) (A1' : Set P) := by
    intro u hu v hv heq
    by_contra huv
    have hu1 := hA1'_pos u hu; have hv1 := hA1'_pos v hv
    have hside0 : side (mkP 0 0) u v = 0 := by
      unfold side; simp only [mkP_zero, mkP_one, sub_zero]
      have h1 : u 0 * v 1 = v 0 * u 1 := by
        have := (div_eq_div_iff hu1.ne' hv1.ne').mp heq; linarith
      linarith
    exact side_ne_zero_of_gp (hA1_ins ▸ hGP1) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv)
      (fun h => by have := hA1'_pos u hu; rw [← h] at this; simp at this)
      (fun h => by have := hA1'_pos v hv; rw [← h] at this; simp at this) huv hside0
  have hS1_card : 3 ≤ S1.card := by
    rw [Finset.card_image_of_injOn hS1_inj]; exact hA1'_card
  rcases exists_balanced_gap hS1_card with ⟨r1, r2, hr12, hr12_split, hr12_bal1, hr12_bal2⟩
  rcases exists_good_shear_in_Ioo (hA1_ins ▸ hGP1) hA1'_pos hr12 with
    ⟨α1, ⟨hα1_lo, hα1_hi⟩, hα1_nonvert, hα1_dist⟩
  have hdet2 : (1 : ℝ) * 1 - (-α1) * 0 ≠ 0 := by norm_num
  let e2 : P ≃ᵃ[ℝ] P := mkAffEquiv 1 (-α1) 0 1 0 0 hdet2
  let A2 := A1.image e2
  have hGP2 : GeneralPosition A2 := gp_image_mkAffEquiv hGP1 _ _ _ _ _ _ hdet2
  have hcard2 : A2.card = A.card := by rw [Finset.card_image_of_injective A1 e2.injective, hcard1]
  have hrc2 : rectCross A2 = rectCross A := by rw [rectCross_image_affineEquiv A1 e2, hrc1]
  have he2_apply : ∀ x : P, e2 x = mkP (x 0 - α1 * x 1) (x 1) := fun x =>
    p_ext (by rw [mkAffEquiv_apply_zero]; simp; ring) (by rw [mkAffEquiv_apply_one]; simp)
  have he20 : e2 (mkP 0 0) = mkP 0 0 := by rw [he2_apply]; simp
  let A2' := A1'.image e2
  have hA2_ins : insert (mkP 0 0) A2' = A2 := by
    rw [← he20, ← Finset.image_insert, hA1_ins]
  have hA2'_pos : ∀ q ∈ A2', 0 < q 1 := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rw [he2_apply, mkP_one]; exact hA1'_pos x hx
  have hA2'_nz : ∀ q ∈ A2', q 0 ≠ 0 := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rw [he2_apply, mkP_zero]
    have hx1 := hA1'_pos x hx
    intro h0
    have hratio : x 0 / x 1 = α1 := by rw [div_eq_iff hx1.ne']; linarith
    rcases hr12_split (x 0 / x 1) (Finset.mem_image_of_mem _ hx) with hle | hge <;> linarith
  have hA2'_bal :
      ((A2'.filter (fun q => q 0 < 0)).card : ℤ) ≤ ((A2'.filter (fun q => 0 < q 0)).card : ℤ) + 1 ∧
      ((A2'.filter (fun q => 0 < q 0)).card : ℤ) ≤ ((A2'.filter (fun q => q 0 < 0)).card : ℤ) + 1 := by
    have hL : (A2'.filter (fun q => q 0 < 0)).card = (S1.filter (fun x => x ≤ r1)).card := by
      refine Finset.card_bij (fun q _ => (e2.symm q) 0 / (e2.symm q) 1) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, A2', Finset.mem_image] at hq
        rcases hq with ⟨⟨x, hx, rfl⟩, hqneg⟩
        rw [AffineEquiv.symm_apply_apply]
        rw [he2_apply, mkP_zero] at hqneg
        have hx1 := hA1'_pos x hx
        have hlt : x 0 / x 1 < α1 := (div_lt_iff₀ hx1).mpr (by linarith)
        have hmemS : x 0 / x 1 ∈ S1 := Finset.mem_image_of_mem _ hx
        refine Finset.mem_filter.mpr ⟨hmemS, ?_⟩
        rcases hr12_split _ hmemS with hle | hge
        · exact hle
        · linarith
      · intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_filter, A2', Finset.mem_image] at hq1 hq2
        rcases hq1.1 with ⟨x1, hx1, rfl⟩; rcases hq2.1 with ⟨x2, hx2, rfl⟩
        simp only [AffineEquiv.symm_apply_apply] at heq
        exact congrArg e2 (hS1_inj hx1 hx2 heq)
      · intro s hs
        simp only [Finset.mem_filter, S1, Finset.mem_image] at hs
        rcases hs with ⟨⟨x, hx, rfl⟩, hle⟩
        refine ⟨e2 x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e2 hx, ?_⟩, by simp⟩
        rw [he2_apply, mkP_zero]
        have hx1 := hA1'_pos x hx
        have : x 0 / x 1 < α1 := lt_of_le_of_lt hle hα1_lo
        have := (div_lt_iff₀ hx1).mp this; linarith
    have hR : (A2'.filter (fun q => 0 < q 0)).card = (S1.filter (fun x => r2 ≤ x)).card := by
      refine Finset.card_bij (fun q _ => (e2.symm q) 0 / (e2.symm q) 1) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, A2', Finset.mem_image] at hq
        rcases hq with ⟨⟨x, hx, rfl⟩, hqpos⟩
        rw [AffineEquiv.symm_apply_apply]
        rw [he2_apply, mkP_zero] at hqpos
        have hx1 := hA1'_pos x hx
        have hgt : α1 < x 0 / x 1 := (lt_div_iff₀ hx1).mpr (by linarith)
        have hmemS : x 0 / x 1 ∈ S1 := Finset.mem_image_of_mem _ hx
        refine Finset.mem_filter.mpr ⟨hmemS, ?_⟩
        rcases hr12_split _ hmemS with hle | hge
        · linarith
        · exact hge
      · intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_filter, A2', Finset.mem_image] at hq1 hq2
        rcases hq1.1 with ⟨x1, hx1, rfl⟩; rcases hq2.1 with ⟨x2, hx2, rfl⟩
        simp only [AffineEquiv.symm_apply_apply] at heq
        exact congrArg e2 (hS1_inj hx1 hx2 heq)
      · intro s hs
        simp only [Finset.mem_filter, S1, Finset.mem_image] at hs
        rcases hs with ⟨⟨x, hx, rfl⟩, hge⟩
        refine ⟨e2 x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e2 hx, ?_⟩, by simp⟩
        rw [he2_apply, mkP_zero]
        have hx1 := hA1'_pos x hx
        have : α1 < x 0 / x 1 := lt_of_lt_of_le hα1_hi hge
        have := (lt_div_iff₀ hx1).mp this; linarith
    rw [hL, hR]; exact ⟨hr12_bal1, hr12_bal2⟩
  have hA2'_nonvert : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → a 0 ≠ b 0 := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rw [he2_apply, he2_apply, mkP_zero, mkP_zero]
    exact hα1_nonvert x hx y hy (fun h => hab (congrArg e2 h))
  have hA2'_dist : ∀ a ∈ A2', ∀ b ∈ A2', ∀ c ∈ A2', ∀ d ∈ A2',
      a ≠ b → c ≠ d → ({a, b} : Finset P) ≠ {c, d} → yInt a b ≠ yInt c d := by
    intro a ha b hb c hc d hd hab hcd hne
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
    rw [he2_apply, he2_apply, he2_apply, he2_apply]
    apply hα1_dist x hx y hy z hz w hw (fun h => hab (congrArg e2 h)) (fun h => hcd (congrArg e2 h))
    intro hpair; apply hne
    have : ({x, y} : Finset P).image e2 = ({z, w} : Finset P).image e2 := congrArg (·.image e2) hpair
    simpa using this
  by_cases hNeg : ∃ a ∈ A2', ∃ b ∈ A2', a ≠ b ∧ yInt a b < 0
  · let M1 : ℝ := (A2'.offDiag.image (fun pq => |yInt pq.1 pq.2|)).sup' (by
      rcases hNeg with ⟨a, ha, b, hb, hab, _⟩
      exact ⟨|yInt a b|, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩) id + 1
    have hM1_pos : 0 < M1 := by
      dsimp only [M1]
      rcases hNeg with ⟨a, ha, b, hb, hab, _⟩
      have hmem : |yInt a b| ∈ A2'.offDiag.image (fun pq => |yInt pq.1 pq.2|) :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
      have hle := Finset.le_sup' id hmem
      dsimp only [id] at hle
      linarith [abs_nonneg (yInt a b)]
    have hM1_big : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → -yInt a b < M1 := by
      intro a ha b hb hab
      have hmem : |yInt a b| ∈ A2'.offDiag.image (fun pq => |yInt pq.1 pq.2|) :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
      have hle := Finset.le_sup' id hmem
      dsimp only [M1, id] at hle ⊢
      linarith [neg_le_abs (yInt a b)]
    have hout1 := outward_halving_bound (hA2_ins ▸ hGP2) hA2'_pos hA2'_nz hA2'_bal
      hA2'_nonvert hA2'_dist hM1_pos hM1_big
    have hBcard : (insert (mkP 0 (-M1)) A2').card = A.card := by
      rw [Finset.card_insert_of_notMem hout1.1, ← hcard2, ← hA2_ins,
          Finset.card_insert_of_notMem (fun h => by have := hA2'_pos _ h; simp at this)]
    have hlt := hout1.2.2.2.2 hNeg
    rw [hA2_ins, hrc2] at hlt
    have hle := hmin (insert (mkP 0 (-M1)) A2') hout1.2.1 hBcard
    omega
  · push Not at hNeg
    have hall_yInt_pos : ∀ a ∈ A2', ∀ b ∈ A2', a ≠ b → 0 < yInt a b := by
      intro a ha b hb hab
      have hge := hNeg a ha b hb hab
      have hne : yInt a b ≠ 0 := by
        intro hy0
        have hside0 : side a b (mkP 0 0) = 0 := by
          have := side_on_neg_yaxis a b (hA2'_nonvert a ha b hb hab) 0
          simp only [neg_zero, zero_add] at this; rw [this, hy0, mul_zero]
        exact side_ne_zero_of_gp (hA2_ins ▸ hGP2) (Finset.mem_insert_of_mem ha)
          (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hab
          (fun h => by have := hA2'_pos a ha; rw [h] at this; simp at this)
          (fun h => by have := hA2'_pos b hb; rw [h] at this; simp at this) hside0
      exact lt_of_le_of_ne hge hne.symm
    have hA2'_card3 : 3 ≤ A2'.card := by rw [Finset.card_image_of_injective _ e2.injective]; omega
    let E2 := (E.image e1).image e2
    have hE2_card : 4 ≤ E2.card := by
      rw [Finset.card_image_of_injective _ e2.injective, Finset.card_image_of_injective _ e1.injective]
      exact hEcard4
    have hE2_ext : ∀ x ∈ E2, IsExtreme A2 x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact isExtreme_image_affineEquiv e2 (isExtreme_image_affineEquiv e1 (hEext z hz))
    have hmin2 : ∀ B : Finset P, GeneralPosition B → B.card = A2.card → rectCross A2 ≤ rectCross B := by
      intro B hGPB hcardB; rw [hrc2]; exact hmin B hGPB (by omega)
    exact solve_H2_all_pos hGP2 hmin2 hA2_ins hA2'_pos hA2'_nz hA2'_bal
      hA2'_nonvert hA2'_dist hall_yInt_pos hA2'_card3 hE2_card hE2_ext

end WpCrossingNumberH2

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H2 := WpCrossingNumberH2.solve_H2
