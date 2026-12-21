import ChanDefs
import Mathlib.NumberTheory.ZetaValues

/-! The quadratic Bernoulli series, in the real normalization of the diagonal. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Diagonal

open Real

private lemma bernoulli_two (x : ℝ) :
    Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)) =
      x ^ 2 - x + 1/6 := by
  rw [Polynomial.bernoulli, Polynomial.map_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.map_monomial, Polynomial.eval_monomial, bernoulli_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  norm_num [Nat.choose]
  ring

private lemma hasSum_cos_sq (x : ℝ) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x))
      (π ^ 2 * (1/6 - F x)) := by
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  rw [Nat.mul_one, bernoulli_two] at h
  have he (n : ℕ) : cos (2 * π * n * Int.fract x) = cos (2 * π * n * x) := by
    rw [Int.fract, show 2 * π * n * (x - ↑⌊x⌋) =
      2 * π * n * x - (↑((n : ℤ) * ⌊x⌋) : ℝ) * (2 * π) by push_cast; ring,
      cos_sub_int_mul_two_pi]
  simp_rw [he] at h
  convert h using 1
  unfold F
  norm_num [Nat.factorial]
  ring

def wave (m x : ℝ) : ℝ := 2 * (sin (π * (m * x)) / (π * m)) ^ 2

lemma wave_nonneg (m x : ℝ) : 0 ≤ wave m x := by
  unfold wave
  positivity

/-- Nonnegative Fourier expansion with the constant mode already cancelled. -/
theorem hasSum_wave (x : ℝ) :
    HasSum (fun n : ℕ => wave (↑n + 1) x) (F x) := by
  have h := (hasSum_zeta_two.sub (hasSum_cos_sq x)).div_const (π ^ 2)
  have hp := Real.pi_pos.ne'
  have he : (π ^ 2 / 6 - π ^ 2 * (1/6 - F x)) / π ^ 2 = F x := by
    field_simp
    ring
  rw [he] at h
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    div_zero, zero_mul, sub_zero, zero_div] at h'
  apply h'.congr_fun
  intro n
  simp only [Nat.cast_add, Nat.cast_one, wave]
  rw [show 2 * π * ((n : ℝ) + 1) * x = 2 * (π * (((n : ℝ) + 1) * x)) by ring,
    cos_two_mul_eq_one_sub]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end Chan.Diagonal
