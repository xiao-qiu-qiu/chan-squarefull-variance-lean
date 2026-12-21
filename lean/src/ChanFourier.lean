import ChanFourierPairs

/-!
# The Fourier contribution of the small squarefree bases

The only inputs to the main theorem are the spacing sum and uniqueness of
a positive frequency. All constants are uniform for T ≥ R^120.
-/

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Real Topology

namespace Chan.SmallFourier

theorem diag_upper {R : ℝ} (hR : 0 ≤ R) : diag R ≤ R^41 := by
  calc
    diag R ≤ ∑ _b ∈ bases R, (1:ℝ) := by
      apply sum_le_sum
      intro b _
      have h (x : ℝ) : F x ≤ 1 := by
        unfold F
        nlinarith only [sq_nonneg (Int.fract x - 1/2)]
      exact h _
    _ ≤ R^41 := by simpa using base_card hR

theorem truncation_bound {R : ℝ} (hR : 2 ≤ R) :
    |truncDiag R - diag R| ≤ 4 * R^39 := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hm, hm'⟩ := cutoff_bound hR
  have hp : (0:ℝ) < cutoff R := by exact_mod_cast hm
  have hterm : (2:ℝ) / cutoff R ≤ 4 / R^2 := by
    rw [div_le_div_iff₀ hp (by positivity : 0 < R^2)]
    linarith [pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 46)]
  rw [abs_sub_comm, truncDiag, sum_comm]
  change |(∑ b ∈ bases R, F (R^60 / p32 b)) - _| ≤ _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _b ∈ bases R, 4/R^2 := sum_le_sum (fun b _ =>
      (diagonal_tail hm (R^60 / p32 b)).trans hterm)
    _ ≤ R^41 * (4/R^2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (base_card hR0.le) (by positivity)
    _ = 4 * R^39 := by field_simp

private theorem transfer {R T : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T) :
    |energy T (small R) - diag R| ≤
      2 * |energy T (approx R) - diag R| + 129 * R^39 := by
  have hr : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have h2 : 1 ≤ R^2 := one_le_pow₀ h1
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hRT
  have hi := ((continuous_approx R).pow 2).intervalIntegrable T (T*√2) (μ := volume)
  have hc := avg_square_change hT (by positivity : 0 < R^2) (small R) (approx R)
    (small_int R _ _) hi (error_int R _ _)
  have he : (R^2+1) * energy T (fun t => small R t - approx R t) ≤ 128*R^39 := by
    calc
      _ ≤ (R^2+1)*(64*R^36) :=
        mul_le_mul_of_nonneg_left (error_cost hR hRT) (by positivity)
      _ ≤ (2*R^2)*(64*R^36) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 128 * R^38 := by ring
      _ ≤ _ := by gcongr; norm_num
  have ha : 1/R^2 * energy T (approx R) ≤
      |energy T (approx R) - diag R| + R^39 := by
    calc
      _ ≤ 1/R^2 * (|energy T (approx R) - diag R| + R^41) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [diag_upper hr.le, le_abs_self (energy T (approx R) - diag R)]
      _ ≤ _ := by
        rw [mul_add, show 1/R^2 * R^41 = R^39 by field_simp]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by
          rw [div_le_iff₀ (by positivity : 0 < R^2), one_mul]
          exact h2)) le_rfl
  refine (abs_sub_le (energy T (small R)) (energy T (approx R)) (diag R)).trans ?_
  linarith only [hc, ha, he]

theorem explicit_small_bound (hs : SpacingBound)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n) :
    ∃ A : ℝ, 0 < A ∧ ∀ R T : ℝ, 2 ≤ R → R^120 ≤ T →
      |energy T (small R) - diag R| ≤ (2*A*(1+46*Real.log R)^2 + 137)*R^39 := by
  obtain ⟨A, hA, h⟩ := approximation_bound hs hi
  refine ⟨A, hA, ?_⟩
  intro R T hR hRT
  apply (transfer hR hRT).trans
  have hb := (abs_sub_le (energy T (approx R)) (truncDiag R) (diag R)).trans
    (add_le_add (h R T hR hRT) (truncation_bound hR))
  linarith only [hb]

theorem log_weight {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 2*A*(1+46*Real.log R)^2 + 137 ≤ ε*R := by
  let B := 2*A*47^2 + 137
  have hB : 0 < B := by unfold B; positivity
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).def
    (div_pos hε hB)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), h] with R hR hlog hb
  have hR0 : 0 < R := by linarith
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hR0,
    abs_of_nonneg (sq_nonneg (Real.log R))] at hb
  calc
    _ ≤ 2*A*(47*Real.log R)^2 + 137*(Real.log R)^2 := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hlog)
    _ = B * (Real.log R)^2 := by unfold B; ring
    _ ≤ B * (ε/B * R) := mul_le_mul_of_nonneg_left hb hB.le
    _ = ε * R := by field_simp

end Chan.SmallFourier

namespace Chan

open SmallFourier

/-- The small-kernel error is uniform on the whole root range. -/
theorem small_kernel (hs : SpacingBound)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ T : ℝ, R^120 ≤ T →
    |energy T (small R) - diag R| ≤ ε * R^40 := by
  obtain ⟨A, hA, h⟩ := explicit_small_bound hs hi
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℝ), log_weight hA hε] with R hR hlog
  intro T hRT
  refine (h R T hR hRT).trans ?_
  refine (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ R^39)).trans_eq ?_
  ring

end Chan
