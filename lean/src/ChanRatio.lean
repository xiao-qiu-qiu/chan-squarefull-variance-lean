import ChanRatioDiscrete

/-!
# From a maximal prefix estimate to the ratio correlation

The three contributions are a contiguous sum, the crossings of the two
clipping endpoints, and the continuous part of the outer discrepancy.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory

namespace Chan
namespace Ratio

private abbrev sample := Set.Ioc (1/1024 : ℝ) 1024

private lemma max_integrable (N : ℕ) (q : ℝ) :
    Integrable (fun x => maxPrefix N q x ^ 2) (volume.restrict sample) := by
  have hc : IntegrableOn (fun _ : ℝ => (2 * (N : ℝ))^2) sample :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine Integrable.mono' hc ((max_measurable N q).pow_const (2 : ℕ)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (max_nonneg N q x) (max_le N q x) 2

private lemma band_integrable (c q : ℝ) (n : ℕ) :
    Integrable (band c q n) (volume.restrict sample) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) sample :=
    integrableOn_const measure_Ioc_lt_top.ne
  exact h.indicator measurableSet_Ioc

private lemma band_integral_le (c : ℝ) {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    (∫ x in sample, band c q n x) ≤ 1024*(q-1) := by
  rw [band, setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  refine (measureReal_mono Set.inter_subset_right measure_Ioc_lt_top.ne).trans ?_
  rw [Real.volume_real_Ioc_of_le (by linarith)]
  linarith

private lemma boundaries_integrable (a b q : ℝ) :
    Integrable (boundaries a b q) (volume.restrict sample) := by
  exact integrable_finsetSum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
    (f := fun n x => band a q n x + band b q n x)
    fun n _ => (band_integrable a q n).add (band_integrable b q n)

private lemma boundaries_integral_le (a : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (∫ x in sample, boundaries a b q x) ≤ b * (2048*(q-1)) := by
  unfold boundaries
  rw [integral_finsetSum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
    (f := fun n x => band a q n x + band b q n x)
    (fun n _ => (band_integrable a q n).add (band_integrable b q n))]
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (2048*(q-1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [integral_add (band_integrable a q n) (band_integrable b q n)]
      linarith only [band_integral_le a hq n, band_integral_le b hq n]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (grid_card_le hb a) (by linarith)

private lemma integral_estimate {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : 1 ≤ q) (hq' : q ≤ 2) :
    (∫ x in sample, (ratio a b q x)^2) ≤
      12 * (∫ x in sample, (maxPrefix ⌊b⌋₊ q x)^2) + 52224*(q-1)*b^2 := by
  let major := fun x => 12 * (maxPrefix ⌊b⌋₊ q x)^2 + (12*b) * boundaries a b q x +
    27*(q-1)*b^2
  have hm := (max_integrable ⌊b⌋₊ q).const_mul 12
  have he := (boundaries_integrable a b q).const_mul (12*b)
  have hc : Integrable (fun _ : ℝ => 27*(q-1)*b^2) (volume.restrict sample) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hsum : Integrable (fun x => 12 * (maxPrefix ⌊b⌋₊ q x)^2 +
      (12*b) * boundaries a b q x) (volume.restrict sample) := hm.add he
  have hmajor : Integrable major (volume.restrict sample) := hsum.add hc
  have hxpos (x : ℝ) (hx : x ∈ sample) : 0 < x := lt_trans (by norm_num) hx.1
  have hle (x : ℝ) (hx : x ∈ sample) :
      (D a b (swing a b q x))^2 ≤ major x :=
    model_sq_le ha hab hq hq' (hxpos x hx) hx.2
  have hi : IntegrableOn (fun x => (D a b (swing a b q x))^2) sample := by
    refine hmajor.mono' ((model_measurable a b q).pow_const (2 : ℕ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet sample from measurableSet_Ioc)]
      with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle x hx
  have hvol : volume.real sample ≤ 1024 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num : (1/1024 : ℝ) ≤ 1024)]
    norm_num
  calc
    _ = ∫ x in sample, (D a b (swing a b q x))^2 :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        congrArg (fun z : ℝ => z^2) (ratio_eq ha hab hq (hxpos x hx).le)
    _ ≤ ∫ x in sample, major x := setIntegral_mono_on hi hmajor measurableSet_Ioc hle
    _ ≤ _ := by
      unfold major
      rw [integral_add hsum hc, integral_add hm he, integral_const_mul,
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have hb := ha.trans hab
      have hterm := mul_le_mul_of_nonneg_left (boundaries_integral_le a hb hq)
        (show 0 ≤ 12*b by positivity)
      have hcst := mul_le_mul_of_nonneg_right hvol
        (show 0 ≤ 27*(q-1)*b^2 by
          exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hq)) (sq_nonneg _))
      linarith only [hterm, hcst]

private lemma prefix_integral_le {C b q : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (hq : 1 ≤ q)
    (h : 1 ≤ ⌊b⌋₊ → (∫ x in sample, (maxPrefix ⌊b⌋₊ q x)^2) ≤
      C * (q-1) * (⌊b⌋₊ : ℝ)^2 * (1 + Real.log (2+(⌊b⌋₊ : ℝ)))^3) :
    (∫ x in sample, (maxPrefix ⌊b⌋₊ q x)^2) ≤
      C * (q-1) * b^2 * (1 + Real.log (2+b))^3 := by
  have hq0 := sub_nonneg.mpr hq
  have hfloor := Nat.floor_le hb
  have hn := Nat.cast_nonneg (α := ℝ) ⌊b⌋₊
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (⌊b⌋₊ : ℝ) by linarith)
  by_cases hN : 1 ≤ ⌊b⌋₊
  · have hmono := Real.log_le_log (by positivity : (0 : ℝ) < 2 + (⌊b⌋₊ : ℝ))
      (add_le_add_right hfloor 2)
    exact (h hN).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hfloor 2) (by positivity))
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hmono 1) 3)
      (by positivity) (by positivity))
  · have hzero : ⌊b⌋₊ = 0 := by omega
    have hmax (x : ℝ) : maxPrefix 0 q x = 0 := by
      exact le_antisymm (by simpa using max_le 0 q x) (max_nonneg _ _ _)
    simp only [hzero, hmax, zero_pow (by decide : 2 ≠ 0), integral_zero]
    have hlogb := Real.log_nonneg (show (1 : ℝ) ≤ 2 + b by linarith)
    positivity

end Ratio

/-- The ratio correlation estimate for the discrepancy of an integer interval. -/
theorem ratio_bound (hm : MaxBound) : RatioBound := by
  obtain ⟨C, hC, hmax⟩ := hm
  refine ⟨12*C + 52224, by positivity, ?_⟩
  intro a b q ha hab _ _ hq hq'
  have hb := ha.le.trans hab
  have hp := Ratio.prefix_integral_le hC hb hq fun hn => hmax ⌊b⌋₊ hn q hq hq'
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2+b by linarith)
  have hlog3 : (1 : ℝ) ≤ (1 + Real.log (2+b))^3 := one_le_pow₀ (by linarith)
  have hq0 := sub_nonneg.mpr hq
  refine (Ratio.integral_estimate ha.le hab hq hq').trans ?_
  linarith only [hp, mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ (q-1)*b^2 by positivity)]

end Chan
