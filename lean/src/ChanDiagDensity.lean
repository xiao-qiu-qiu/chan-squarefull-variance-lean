import ChanDiagKernel
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Evaluation of the sieve coefficient. We specialize the product identity
for absolutely convergent Dirichlet series at the real argument two. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Diagonal

open scoped ArithmeticFunction.Moebius

/-- In sums over naturals the index zero contributes zero. -/
def weight (d : ℕ) : ℝ := (μ d : ℝ) / (d : ℝ)^2

lemma weight_bound (d : ℕ) : ‖weight d‖ ≤ 1 / (d : ℝ)^2 := by
  have h : |(μ d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [weight, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma summable_sq : Summable (fun d : ℕ => 1 / (d : ℝ)^2) := by
  simpa only [Real.rpow_two] using
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2))

private lemma zeta_two_zero_index : zeta 2 = ∑' d : ℕ, 1 / (d : ℝ)^2 := by
  rw [summable_sq.tsum_eq_zero_add]
  simp [zeta]

private lemma inverse_identity : zeta 2 * (∑' d, weight d) = 1 := by
  have hz : (↑(zeta 2) : ℂ) = LSeries 1 2 := by
    rw [zeta_two_zero_index, Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro d
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two]
    simp
  have hw : (↑(∑' d, weight d) : ℂ) = LSeries (fun d => (μ d : ℂ)) 2 := by
    rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro d
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two]
    simp [weight]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_one, hz, hw]
  exact LSeries_one_mul_Lseries_moebius (by norm_num)

lemma tsum_weight : (∑' d, weight d) = 1 / zeta 2 := by
  rw [eq_div_iff (zeta_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_comm]
  exact inverse_identity

end Chan.Diagonal
