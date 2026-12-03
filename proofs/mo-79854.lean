import OMAStatements.S_mo_79854

open OMA.S_mo_79854 MeasureTheory Filter
open scoped Topology

private lemma pow_entry_bounds {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b : X, dist a b ≤ D) (m : ℕ) (hm : 0 < m) :
    ∀ k : ℕ, ∀ i j : Fin m,
      0 ≤ ((scaled x m) ^ (k + 1)) i j ∧
      ((scaled x m) ^ (k + 1)) i j ≤ D ^ (k + 1) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ∀ i j : Fin m, 0 ≤ scaled x m i j ∧ scaled x m i j ≤ D / (m : ℝ) := fun i j =>
    ⟨div_nonneg dist_nonneg hm_pos.le, div_le_div_of_nonneg_right (diam _ _) hm_pos.le⟩
  intro k
  induction k with
  | zero =>
    intro i j
    simpa [pow_one] using h1 i j
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg (ih i r).1 (h1 r j).1, ?_⟩
    calc ∑ r : Fin m, ((scaled x m) ^ (k + 1)) i r * scaled x m r j
        ≤ ∑ _r : Fin m, (D ^ (k + 1) / (m : ℝ)) * (D / (m : ℝ)) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul (ih i r).2 (h1 r j).2 (h1 r j).1 (div_nonneg (pow_nonneg hD _) hm_pos.le)
      _ = (m : ℝ) * ((D ^ (k + 1) / (m : ℝ)) * (D / (m : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = D ^ (k + 2) / (m : ℝ) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne', ← mul_div_assoc, ← pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have hpoint : ∀ n : ℕ, ∀ ω : Ω,
      0 ≤ ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∧
      ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n ω
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hb := pow_entry_bounds (sample ω) hD diam (n + 1) (Nat.succ_pos n) p
    have htr_nonneg : 0 ≤ ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace :=
      Finset.sum_nonneg fun i _ => (hb i i).1
    have htr_le : ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
      calc ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace
          = ∑ i : Fin (n + 1), ((scaled (sample ω) (n + 1)) ^ (p + 1)) i i := rfl
        _ ≤ ∑ _i : Fin (n + 1), D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ => (hb i i).2
        _ = ((n + 1 : ℕ) : ℝ) * (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = D ^ (p + 1) := mul_div_cancel₀ _ hm_pos.ne'
    exact ⟨div_nonneg htr_nonneg hm_pos.le, div_le_div_of_nonneg_right htr_le hm_pos.le⟩
  have hlo : ∀ n : ℕ, 0 ≤ ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace /
      ((n + 1 : ℕ) : ℝ) ∂μ := fun n =>
    integral_nonneg fun ω => (hpoint n ω).1
  have hhi : ∀ n : ℕ, (∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace /
      ((n + 1 : ℕ) : ℝ) ∂μ) ≤ D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := fun n => by
    calc ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∂μ
        ≤ ∫ _ω, D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) ∂μ :=
          integral_mono (hint n) (integrable_const _) fun ω => (hpoint n ω).2
      _ = D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
          simp [integral_const]
  have hupper : Tendsto (fun n : ℕ => D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlo hhi
