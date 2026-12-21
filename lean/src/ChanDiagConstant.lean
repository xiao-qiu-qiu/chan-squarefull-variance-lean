import ChanDiagKernel
import ChanDiagFourier

/-! Identification of the positive diagonal constant by two substitutions. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Diagonal

private def sincWeight (u : ℝ) : ℝ :=
  Real.sinc (Real.pi * u) ^ 2 * u ^ ((1 : ℝ) / 3)

private def mode (n : ℕ) (x : ℝ) : ℝ :=
  wave (↑n + 1) (x ^ ((-3 : ℝ) / 2))

private lemma mode_substitution {m y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    (|(-2 : ℝ)/3| * y ^ ((-2 : ℝ)/3 - 1)) •
      wave m ((y ^ ((-2 : ℝ)/3)) ^ ((-3 : ℝ)/2)) =
      (4/3 / m ^ ((1 : ℝ)/3)) * sincWeight (m * y) := by
  have hp := Real.pi_pos
  have hpow : y ^ ((-2 : ℝ)/3 - 1) = y ^ ((1 : ℝ)/3) / y ^ 2 := by
    rw [show (-2 : ℝ)/3 - 1 = 1/3 - 2 by norm_num, Real.rpow_sub hy, Real.rpow_two]
  rw [smul_eq_mul, abs_of_neg (by norm_num : (-2 : ℝ)/3 < 0),
    ← Real.rpow_mul hy.le, show (-2 : ℝ)/3 * (-3/2) = 1 by norm_num, Real.rpow_one,
    hpow, wave, sincWeight, Real.sinc_of_ne_zero (by positivity), Real.mul_rpow hm.le hy.le]
  have hm' := Real.rpow_pos_of_pos hm ((1 : ℝ)/3)
  field_simp
  ring_nf

private lemma mode_integral (n : ℕ) :
    (∫ x in Ioi 0, mode n x) = 1 / ((n : ℝ) + 1) ^ ((4 : ℝ)/3) *
      (4/3 * ∫ u in Ioi 0, sincWeight u) := by
  let m : ℝ := n + 1
  have hm : 0 < m := by unfold m; positivity
  rw [← integral_comp_rpow_Ioi (mode n) (by norm_num : (-2 : ℝ)/3 ≠ 0)]
  calc
    _ = ∫ y in Ioi 0, (4/3 / m ^ ((1 : ℝ)/3)) * sincWeight (m * y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact mode_substitution hm hy
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi sincWeight 0 hm, mul_zero, smul_eq_mul]
      have hpow : m ^ ((4 : ℝ)/3) = m ^ ((1 : ℝ)/3) * m := by
        rw [show (4 : ℝ)/3 = 1/3 + 1 by norm_num, Real.rpow_add hm, Real.rpow_one]
      change _ = 1 / m ^ ((4 : ℝ)/3) * _
      rw [hpow]
      ring_nf

private lemma hasSum_mode_integrals :
    HasSum (fun n : ℕ => ∫ x in Ioi 0, mode n x) (∫ x in Ioi 0, kernel x) := by
  have hsum (x : ℝ) : HasSum (fun n => mode n x) (kernel x) := hasSum_wave _
  refine hasSum_integral_of_dominated_convergence (F := mode) mode ?_ ?_ ?_ ?_ ?_
  · intro n
    have hm : Measurable (mode n) := by unfold mode wave; fun_prop
    exact hm.aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun _ => (Real.norm_of_nonneg (wave_nonneg _ _)).le
  · exact Eventually.of_forall fun x => (hsum x).summable
  · simp_rw [(hsum _).tsum_eq]
    exact kernel_integrable
  · exact Eventually.of_forall hsum

lemma integral_div_zeta_eq_V : (∫ x in Ioi 0, kernel x) / zeta 2 = V := by
  have h := hasSum_mode_integrals.tsum_eq
  simp_rw [mode_integral] at h
  rw [tsum_mul_right] at h
  rw [← h, V]
  unfold zeta sincWeight
  ring_nf

end Chan.Diagonal

namespace Chan

theorem variance_constant_pos : 0 < V := by
  rw [← Diagonal.integral_div_zeta_eq_V]
  exact div_pos Diagonal.kernel_integral_pos (Diagonal.zeta_pos (by norm_num))

end Chan
