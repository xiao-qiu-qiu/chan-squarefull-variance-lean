import ChanDiagKernel
import Mathlib.Algebra.Order.Floor.Semifield

/-! Right-endpoint Riemann sums with a growing cutoff.
The envelope handles both the singular endpoint and the unbounded tail. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chan.Diagonal

/-- Keep a cell if its right endpoint is at most R. -/
def grid (S R x : ℝ) : ℝ :=
  if (⌈x * S⌉₊ : ℝ) ≤ R * S then kernel ((⌈x * S⌉₊ : ℝ) / S) else 0

private def cell (S : ℝ) (n : ℕ) : Set ℝ := Ioc ((↑(n-1) : ℝ) / S) ((n : ℝ) / S)

private lemma cell_measurable (S : ℝ) (n : ℕ) : MeasurableSet (cell S n) :=
  measurableSet_Ioc

private lemma grid_cell {S R x : ℝ} (hS : 0 < S) (hR : 0 < R) (hx : 0 < x) :
    grid S R x = ∑ n ∈ Finset.Icc 1 ⌊R * S⌋₊,
      (cell S n).indicator (fun _ => kernel (n / S)) x := by
  have hmem (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊R * S⌋₊) :
      x ∈ cell S n ↔ ⌈x*S⌉₊ = n := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [cell, mem_Ioc, div_lt_iff₀ hS, le_div_iff₀ hS, Nat.ceil_eq_iff hn0]
  have hceil : ⌈x*S⌉₊ ∈ Finset.Icc 1 ⌊R*S⌋₊ ↔ (⌈x*S⌉₊ : ℝ) ≤ R*S := by
    have hc : 1 ≤ ⌈x*S⌉₊ := Nat.ceil_pos.mpr (mul_pos hx hS)
    rw [Finset.mem_Icc, and_iff_right hc, Nat.le_floor_iff (mul_pos hR hS).le]
  unfold grid
  split_ifs with he
  · have hm := hceil.mpr he
    rw [Finset.sum_eq_single_of_mem _ hm, indicator_of_mem ((hmem _ hm).mpr rfl)]
    intro n hn hne
    exact indicator_of_notMem (mt (hmem n hn).mp (Ne.symm hne)) _
  · symm
    apply Finset.sum_eq_zero
    intro n hn
    exact indicator_of_notMem (fun h => he (hceil.mp (((hmem _ hn).mp h).symm ▸ hn))) _

private lemma grid_measurable (S R : ℝ) : Measurable (grid S R) := by
  have hk : Measurable kernel := continuous_F.measurable.comp (by fun_prop :
    Measurable (fun x : ℝ => x ^ ((-3 : ℝ) / 2)))
  have hceil : Monotone (fun x : ℝ => (⌈x⌉₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.ceil_mono h)
  have hc : Measurable (fun x : ℝ => (⌈x*S⌉₊ : ℝ)) :=
    hceil.measurable.comp (measurable_id.mul_const S)
  unfold grid
  apply Measurable.ite (measurableSet_le hc measurable_const)
  · exact hk.comp (hc.div_const S)
  · exact measurable_const

lemma grid_integral {S R : ℝ} (hS : 0 < S) (hR : 0 < R) :
    (∫ x in Ioi 0, grid S R x) =
      (∑ n ∈ Finset.Icc 1 ⌊R * S⌋₊, kernel (n / S)) / S := by
  have hi (n : ℕ) : Integrable
      ((cell S n).indicator (fun _ => kernel (n / S))) volume := by
    apply (integrable_indicator_iff (cell_measurable S n)).mpr
    exact integrableOn_const (by simp [cell, Real.volume_Ioc])
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => grid_cell hS hR hx)]
  rw [integral_finsetSum _ (fun n _ => (hi n).integrableOn), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 := (Finset.mem_Icc.mp hn).1
  have hs : cell S n ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt (by positivity) h.1
  rw [setIntegral_indicator (cell_measurable S n), inter_eq_self_of_subset_right hs,
    setIntegral_const, cell, Real.volume_real_Ioc_of_le
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hS.le),
    smul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
  ring

lemma grid_bound {S : ℝ} (hS : 0 < S) (R : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), ‖grid S R x‖ ≤ envelope x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold grid
  split_ifs
  · rw [Real.norm_of_nonneg (kernel_nonneg _)]
    exact kernel_le_envelope hx ((le_div_iff₀ hS).mpr (Nat.le_ceil _))
  · rw [norm_zero]
    exact envelope_nonneg hx

lemma grid_integral_bound {S : ℝ} (hS : 0 < S) (R : ℝ) :
    ‖∫ x in Ioi 0, grid S R x‖ ≤ ∫ x in Ioi 0, envelope x :=
  norm_integral_le_of_norm_le envelope_integrable (grid_bound hS R)

private lemma grid_pointwise {S : ℝ → ℝ} (hS : Tendsto S atTop atTop)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R => grid (S R) R x) atTop (𝓝 (kernel x)) := by
  let y := fun R => (⌈x * S R⌉₊ : ℝ) / S R
  have hy : Tendsto y atTop (𝓝 x) := by
    have hup : Tendsto (fun R => x + (S R)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add hS.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hS.eventually (eventually_gt_atTop 0)] with R h
      exact (le_div_iff₀ h).mpr (Nat.le_ceil _)
    · filter_upwards [hS.eventually (eventually_gt_atTop 0)] with R h
      have he := Nat.ceil_lt_add_one (mul_pos hx h).le
      apply (div_le_iff₀ h).mpr
      rw [add_mul, inv_mul_cancel₀ h.ne']
      exact he.le
  apply ((kernel_continuousAt hx).tendsto.comp hy).congr'
  filter_upwards [hS.eventually (eventually_gt_atTop 0), eventually_ge_atTop (x + 1),
    hy.eventually (gt_mem_nhds (show x < x + 1 by linarith))] with R h hR hbound
  have hc : (⌈x*S R⌉₊ : ℝ) ≤ R*S R := (div_le_iff₀ h).mp (le_trans hbound.le hR)
  simp only [Function.comp_apply, grid, ite_eq_left hc, y]

lemma grid_limit {S : ℝ → ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun R => ∫ x in Ioi 0, grid (S R) R x) atTop
      (𝓝 (∫ x in Ioi 0, kernel x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F := fun R => grid (S R) R)
    envelope (Eventually.of_forall fun R => (grid_measurable _ _).aestronglyMeasurable)
    ?_ envelope_integrable ?_
  · filter_upwards [hS.eventually (eventually_gt_atTop 0)] with R h
    exact grid_bound h R
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact grid_pointwise hS hx

end Chan.Diagonal
