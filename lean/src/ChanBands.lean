import ChanArithmetic
import ChanDiagSieve
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Exact squarefree expansion on a dyadic band. All cutoffs may be real. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Chan

def part (H B t : ℝ) : ℝ := ∑ b ∈ sf ⌊B⌋₊, df H b t

def band (H B t : ℝ) : ℝ := part H (2*B) t - part H B t

def levels (B : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*B⌋₊).filter fun d => d^2 ≤ ⌊2*B⌋₊

def width (B : ℝ) (d : ℕ) : ℝ := B / (d:ℝ)^2

lemma level_one {B : ℝ} {d : ℕ} (hd : d ∈ levels B) : (1:ℝ) ≤ d :=
  Nat.one_le_cast.mpr (mem_Icc.mp (mem_filter.mp hd).1).1

lemma level_width {B : ℝ} (hB : 0 < B) {d : ℕ} (hd : d ∈ levels B) :
    1/2 ≤ width B d ∧ width B d ≤ B ∧ (d:ℝ)^2 * width B d = B := by
  have ho := level_one hd
  have hp : 0 < (d:ℝ) := lt_of_lt_of_le zero_lt_one ho
  have hsq : (d:ℝ)^2 ≤ 2*B := by
    exact_mod_cast (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 2*B)).mp (mem_filter.mp hd).2
  unfold width
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    div_le_self hB.le (one_le_pow₀ ho), mul_div_cancel₀ _ (by positivity)⟩

lemma level_harmonic {B : ℝ} (hB : 1 ≤ B) :
    ∑ d ∈ levels B, (d:ℝ)⁻¹ ≤ 1 + Real.log (2*B) := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_floor_le_one_add_log (2*B) (by linarith)

private lemma sum_tail_zero {N d : ℕ} (hd : N < d^2) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 (N / d^2), f k) = 0 := by
  rw [Nat.div_eq_of_lt hd]
  simp

private lemma extend_sum {N M : ℕ} (h : N ≤ M) (f : ℕ → ℝ) :
    (∑ b ∈ sf N, f b) =
    ∑ d ∈ Icc 1 M, (μ d : ℝ) * ∑ k ∈ Icc 1 (N / d^2), f (d^2 * k) := by
  rw [Diagonal.sum_sf_eq]
  apply sum_subset (Icc_subset_Icc le_rfl h)
  intro d hd hn
  have ho := (mem_Icc.mp hd).1
  have ht : N < d := lt_of_not_ge fun hu => hn (mem_Icc.mpr ⟨ho,hu⟩)
  have he : N < d^2 := ht.trans_le (Nat.le_self_pow (by decide) d)
  rw [sum_tail_zero he, mul_zero]

private lemma rows_sub {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 b, f k) - (∑ k ∈ Icc 1 a, f k) = ∑ k ∈ Ioc a b, f k := by
  have hs : Icc 1 b \ Icc 1 a = Ioc a b := by
    ext i
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  rw [← hs, sum_sdiff_eq_sub (Icc_subset_Icc le_rfl h)]

theorem band_eq {B : ℝ} (hB : 0 < B) (H t : ℝ) :
    band H B t =
    ∑ d ∈ levels B, (μ d : ℝ) *
      ∑ k ∈ Ioc ⌊width B d⌋₊ ⌊2 * width B d⌋₊, df H ((d:ℝ)^2 * k) t := by
  have hle : ⌊B⌋₊ ≤ ⌊2*B⌋₊ := Nat.floor_mono (by linarith)
  unfold band part
  rw [extend_sum (le_refl ⌊2*B⌋₊), extend_sum hle, ← sum_sub_distrib, levels, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d^2 ≤ ⌊2*B⌋₊
  · rw [ite_eq_left h, ← mul_sub, rows_sub (Nat.div_le_div_right hle)]
    unfold width
    rw [← mul_div_assoc, ← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_div_natCast]
    push_cast
    rfl
  · have hn := lt_of_not_ge h
    rw [ite_eq_right h, sum_tail_zero hn, sum_tail_zero (hle.trans_lt hn), sub_self]

end Chan
