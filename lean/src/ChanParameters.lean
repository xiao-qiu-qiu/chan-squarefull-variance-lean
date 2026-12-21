import ChanChoice

/-!
# Uniformity in the range of Chan's first conjecture

Set X = T², H = R⁶⁰. Use the same growing quantity X^(ε/120)
to absorb the logarithms at both ends of the window range.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Filter
open scoped Topology
noncomputable section

namespace Chan

private lemma small_size {R T M : ℝ} (hm : 1 ≤ M) (hr : M^2 ≤ R) (ht : 0 < T)
    (hu : R^240 * M^3 ≤ T^2) :
    size R T ≤ 2*R^40 / M := by
  have hm0 : 0 < M := by linarith
  have hr0 : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hroot := root3_pos ht
  have h₁ : R^60 / Real.sqrt (R^41) ≤ R^40 / M := by
    have hlow : M * R^20 ≤ Real.sqrt (R^41) := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, ← pow_mul]
      exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^(20*2))).trans_eq (by ring)
    rw [div_le_div_iff₀ (by positivity) hm0]
    exact le_trans (le_of_eq (by ring : R^60*M = R^40*(M*R^20)))
      (mul_le_mul_of_nonneg_left hlow (by positivity))
  have h₂ : (R^60 / root3 T)^2 ≤ R^40 / M := by
    rw [div_pow,div_le_div_iff₀ (by positivity) hm0]
    refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) ?_
    calc
      _ = R^120 * (R^240 * M^3) := by ring
      _ ≤ R^120 * T^2 := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (R^40 * root3 T^2)^3 := by
        rw [mul_pow, show (root3 T^2)^3 = (root3 T^3)^2 by ring, cube_root3 ht.le]
        ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

set_option maxRecDepth 6000 in
lemma parameters {X H ε : ℝ} (hx : 1 ≤ X) (hm : 2 ≤ X^(ε/120))
    (hl : X^ε ≤ H) (hu : H ≤ X ^ ((1:ℝ)/4 - ε)) :
    ∃ R : ℝ, X^(ε/120) ≤ R ∧ R^60 = H ∧ R^120 ≤ Real.sqrt X ∧
      size R (Real.sqrt X) ≤ 2*R^40 / X^(ε/120) := by
  let M := X^(ε/120)
  let R := H^((1:ℝ)/60)
  have hx' : 0 < X := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hl
  have hr : 0 < R := Real.rpow_pos_of_pos hH _
  have he : R^60 = H := by
    unfold R
    rw [← Real.rpow_mul_natCast hH.le]
    norm_num
  have he' : M^120 = X^ε := by
    unfold M
    rw [← Real.rpow_mul_natCast hx'.le]
    apply congrArg (fun e : ℝ => X^e)
    push_cast
    ring
  have hmr : M^2 ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide : (60:ℕ) ≠ 0) hr.le
    rw [he,← pow_mul]
    exact he'.le.trans hl
  have hM : 1 ≤ M := one_le_two.trans hm
  have hupper : (H * M^120)^4 ≤ X := by
    rw [he']
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ X^ε)) 4).trans_eq ?_
    rw [← Real.rpow_add hx', sub_add_cancel, ← Real.rpow_mul_natCast hx'.le]
    norm_num
  have hproduct : R^240 * M^3 ≤ X := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide : 3 ≤ 480))
      (by positivity : 0 ≤ R^240)).trans ?_
    rw [← he] at hupper
    exact (le_of_eq (by ring : R^240 * M^480 = (R^60 * M^120)^4)).trans hupper
  have tr : R^120 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) hx'.le, ← pow_mul]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)).trans hproduct
  exact ⟨R,(le_self_pow₀ hM (by decide : 2 ≠ 0)).trans hmr,he,tr,
    small_size hM hmr (Real.sqrt_pos.mpr hx') (hproduct.trans_eq (Real.sq_sqrt hx'.le).symm)⟩

lemma budget_absorb {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℝ => budget (Real.sqrt X)^7 / X^(ε/120)) atTop (𝓝 0) := by
  let a := ε / (120*7)
  have ha : 0 < a := by unfold a; positivity
  have hl := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hc := (tendsto_rpow_atTop ha).inv_tendsto_atTop.const_mul (1 + Real.log 34)
  have h := (hc.add hl).pow 7
  rw [mul_zero,zero_add,zero_pow (by decide : 7 ≠ 0)] at h
  refine tendsto_const_nhds.squeeze' h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    have hp := budget_one (Real.sqrt_pos.mpr hX)
    exact div_nonneg (pow_nonneg (zero_le_one.trans hp) _) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hx : 0 < X := by linarith
  have hlog : budget (Real.sqrt X) ≤ 1 + Real.log 34 + Real.log X := by
    rw [add_assoc, ← Real.log_mul (by norm_num) hx.ne']
    exact add_le_add le_rfl (Real.log_le_log (by positivity)
      (by have hs := Real.sqrt_le_iff.mpr ⟨hx.le,le_self_pow₀ hX (by decide : 2 ≠ 0)⟩
          linarith only [hs,hX]))
  change _ ≤ ((1 + Real.log 34) * (X^a)⁻¹ + Real.log X / X^a)^7
  rw [← div_eq_mul_inv, ← add_div,div_pow,← Real.rpow_mul_natCast hx.le]
  have he : a * (↑(7:ℕ):ℝ) = ε/120 := by unfold a; push_cast; ring
  rw [he]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (budget_one (Real.sqrt_pos.mpr hx))) hlog 7)
    (by positivity)

end Chan
