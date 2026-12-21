import ChanDiagConstant
import ChanDiagSieve
import ChanDiagGrid
import ChanDiagDensity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limit of the squarefree diagonal

For a square divisor d² the mesh is d²/R^40 and the endpoint is R.
The two dominated convergence arguments are in the continuous coordinate
and the divisor index, respectively.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ArithmeticFunction.Moebius

namespace Chan.Diagonal

private lemma kernel_scaled {R : ℝ} (hR : 0 < R) (b : ℕ) :
    kernel ((b : ℝ) / R^40) = F (R^60 / p32 b) := by
  have hpow : (R ^ 40) ^ ((3 : ℝ)/2) = R ^ 60 := by
    rw [← Real.rpow_natCast_mul hR.le, show (↑(40 : ℕ) : ℝ) * (3/2) =
      (↑(60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [kernel, show (-3 : ℝ)/2 = -(3/2) by norm_num, Real.rpow_neg (by positivity),
    Real.div_rpow (by positivity) (by positivity), hpow, inv_div, p32]

private def contribution (R : ℝ) (d : ℕ) : ℝ :=
  weight d * ∫ x in Ioi 0, grid (R^40 / (d : ℝ)^2) R x

private lemma contribution_eq {R : ℝ} (hR : 0 < R) {d : ℕ} (hd : 0 < d) :
    contribution R d =
      (μ d : ℝ) * (∑ k ∈ Finset.Icc 1 (⌊R^41⌋₊ / d^2), F (R^60 / p32 (↑(d^2*k)))) /
        R^40 := by
  have hcut : ⌊R * (R^40 / (d : ℝ)^2)⌋₊ = ⌊R^41⌋₊ / d^2 := by
    rw [← mul_div_assoc, show R * R^40 = R^41 by ring,
      ← Nat.cast_pow, Nat.floor_div_natCast]
  have he (k : ℕ) : kernel ((k : ℝ) / (R^40 / (d : ℝ)^2)) =
      F (R^60 / p32 (↑(d^2*k))) := by
    rw [← kernel_scaled hR (d^2*k), div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow, mul_comm]
  rw [contribution, weight, grid_integral (by positivity) hR, hcut]
  simp_rw [he]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp

lemma diag_eq_tsum {R : ℝ} (hR : 0 < R) :
    diag R / R^40 = ∑' d, contribution R d := by
  have htail (d : ℕ) (hd : d ∉ Finset.Icc 1 ⌊R^41⌋₊) : contribution R d = 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · simp [contribution, weight]
    have hlt : ⌊R^41⌋₊ < d := lt_of_not_ge fun h => hd (Finset.mem_Icc.mpr ⟨hp, h⟩)
    have hd2 : d ≤ d^2 := Nat.le_of_dvd (pow_pos hp 2) (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [contribution_eq hR hp, Nat.div_eq_of_lt (hlt.trans_le hd2)]
    simp
  rw [tsum_eq_sum htail, diag, sum_sf_eq, Finset.sum_div]
  exact Finset.sum_congr rfl fun d hd => (contribution_eq hR (Finset.mem_Icc.mp hd).1).symm

private lemma contribution_limit (d : ℕ) :
    Tendsto (fun R => contribution R d) atTop
      (𝓝 (weight d * ∫ x in Ioi 0, kernel x)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [contribution, weight]
  have ht : Tendsto (fun R : ℝ => R^40 / (d : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 40 ≠ 0)).atTop_div_const (by positivity)
  exact (grid_limit ht).const_mul _

private lemma contribution_bound {R : ℝ} (hR : 0 < R) (d : ℕ) :
    ‖contribution R d‖ ≤ 1 / (d : ℝ)^2 * ∫ x in Ioi 0, envelope x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [contribution, weight]
  rw [contribution, norm_mul]
  exact mul_le_mul (weight_bound d) (grid_integral_bound (by positivity) R)
    (norm_nonneg _) (by positivity)

lemma sum_limit : Tendsto (fun R => ∑' d, contribution R d) atTop
    (𝓝 (∑' d, weight d * ∫ x in Ioi 0, kernel x)) := by
  refine tendsto_tsum_of_dominated_convergence
    (summable_sq.mul_right (∫ x in Ioi 0, envelope x)) contribution_limit ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact contribution_bound hR

end Chan.Diagonal

namespace Chan
open Diagonal

/-- The actual diagonal uses all squarefree bases through the cutoff R^41. -/
theorem diagonal_limit : Tendsto (fun R : ℝ => diag R / R^40) atTop (𝓝 V) := by
  have h := sum_limit
  rw [tsum_mul_right, tsum_weight, one_div, inv_mul_eq_div, integral_div_zeta_eq_V] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (diag_eq_tsum hR).symm

end Chan
