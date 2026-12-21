import ChanFold
import ChanParameters
import ChanSpacing
import ChanFourier
import ChanDiagonal
import ChanMaximal
import ChanRatio
import ChanBlock

/-!
# The real variance asymptotic of Chan

All windows in the specified range are covered for the same threshold X.
The ratio estimate and the Fourier spacing estimates enter through their
proved theorems below.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open Filter
open scoped Topology
namespace Chan

theorem large_kernel : BlockBound := block_bound (ratio_bound max_bound)

theorem small_asymptotic {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ T : ℝ, R^120 ≤ T →
      |energy T (small R) - V*R^40| ≤ η*R^40 := by
  have hd := Metric.tendsto_nhds.mp diagonal_limit (η/2) (half_pos hη)
  filter_upwards [hd, small_kernel spacing_bound freq_inj _ (half_pos hη),
    eventually_gt_atTop (0:ℝ)] with R h₁ h₂ hR
  intro T hT
  rw [Real.dist_eq,div_sub' (by positivity : R^40 ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < R^40), div_lt_iff₀ (by positivity)] at h₁
  rw [mul_comm (R^40) V] at h₁
  refine (abs_sub_le _ (diag R) _).trans ?_
  linarith only [h₂ T hT,h₁]

theorem large_asymptotic {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X^ε ≤ H → H ≤ X^((1:ℝ)/4-ε) →
      ∃ R B : ℝ, X^(ε/120) ≤ R ∧ R^60 = H ∧ R^120 ≤ Real.sqrt X ∧
        3*Real.sqrt X ≤ p32 ⌊B⌋₊ ∧
        energy (Real.sqrt X) (remainder R B) ≤ η*R^40 := by
  obtain ⟨C,hC,h⟩ := full_remainder large_kernel
  have hm := tendsto_rpow_atTop (by positivity : 0 < ε/120)
  filter_upwards [hm.eventually_ge_atTop 2, eventually_ge_atTop (1:ℝ),
    (budget_absorb hε).eventually_lt_const (by positivity : 0 < η/(2*C))] with X hM hx hsmall
  intro H hlo hhi
  obtain ⟨R,hmr,rfl,hr,hs⟩ := parameters hx hM hlo hhi
  have hR := hM.trans hmr
  have ht : 0 < Real.sqrt X := Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)
  have hp : 0 < budget (Real.sqrt X) := zero_lt_one.trans_le (budget_one ht)
  obtain ⟨B,hb,he⟩ := h R (Real.sqrt X) hR hr
  refine ⟨R,B,hmr,rfl,hr,hb,he.trans ?_⟩
  have hle := (lt_div_iff₀' (by positivity : 0 < 2*C)).mp hsmall
  calc
    _ ≤ C * budget (Real.sqrt X)^7 * (2*R^40 / X^(ε/120)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (2*C * (budget (Real.sqrt X)^7 / X^(ε/120))) * R^40 := by ring
    _ ≤ η * R^40 := mul_le_mul_of_nonneg_right hle.le (by positivity)

private lemma perturb_ratio {D x y z a : ℝ} (hD : 0 < D) (ha : 0 < a) (ha' : a ≤ 1)
    (hx : |x-D| ≤ a*D) (hy : y ≤ a*D / (1+1/a))
    (hz : |z-x| ≤ a*x + (1+1/a)*y) :
    |z/D - 1| ≤ 4*a := by
  have hx' : x ≤ 2*D := by
    linarith only [(abs_le.mp hx).2,mul_le_of_le_one_left hD.le ha']
  have hy' := (le_div_iff₀' (by positivity : 0 < 1+1/a)).mp hy
  have h₁ := (abs_sub_le z x D).trans (add_le_add hz hx)
  rw [div_sub_one hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
  linarith only [h₁,hy',mul_le_mul_of_nonneg_left hx' ha.le]

set_option maxRecDepth 6000 in
theorem chan_one (ε : ℝ) (hε : 0 < ε) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      X^ε ≤ H → H ≤ X ^ ((1:ℝ)/4 - ε) →
      |variance X H / (V * H^((2:ℝ)/3)) - 1| < δ := by
  intro δ hδ
  let a := min 1 (δ/5)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  have hδ' : 4*a < δ := by
    have hu : a ≤ δ/5 := min_le_right _ _
    linarith
  have hv := variance_constant_pos
  have hp : 0 < a * V := mul_pos ha hv
  obtain ⟨R₀,h0⟩ := eventually_atTop.1 (small_asymptotic hp)
  have hlarge := large_asymptotic hε (by positivity : 0 < a*V/(1+1/a))
  filter_upwards [hlarge, (tendsto_rpow_atTop (by positivity : 0 < ε/120)).eventually_ge_atTop R₀,
    eventually_gt_atTop (1:ℝ)] with X hX hx h1
  have hx' := zero_lt_one.trans h1
  intro H hlo hhi
  obtain ⟨R,B,hm,rfl,hr,hb,he⟩ := hX H hlo hhi
  have hh : 0 < R := lt_of_lt_of_le (by positivity) hm
  have ht := Real.sqrt_pos.mpr hx'
  have hs := h0 R (hx.trans hm) _ hr
  have h1r : 1 ≤ R := (Real.one_le_rpow h1.le (by positivity : 0 ≤ ε/120)).trans hm
  have hT : R^60 ≤ Real.sqrt X := (pow_le_pow_right₀ h1r (by decide : 60 ≤ 120)).trans hr
  have hvx := variance_identity hh ht hT hb
  rw [Real.sq_sqrt hx'.le] at hvx
  have heq : (R^60)^((2:ℝ)/3) = R^40 := by
    rw [← Real.rpow_natCast_mul hh.le]
    norm_num
  rw [hvx,heq]
  refine lt_of_le_of_lt ?_ hδ'
  apply perturb_ratio (by positivity : 0 < V*R^40) ha ha'
    (x := energy (Real.sqrt X) (small R))
    (y := energy (Real.sqrt X) (remainder R B))
  · exact hs.trans_eq (by ring)
  · exact he.trans_eq (by ring)
  · exact energy_perturb ht (reg_small R) (reg_remainder R B) ha

end Chan
