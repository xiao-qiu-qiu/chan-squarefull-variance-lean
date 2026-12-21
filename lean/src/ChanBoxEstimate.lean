import ChanContinuous
import ChanBands

/-!
# Summing the squarefree sieve in one band

The continuous terms cost only the change of scale between the two
endpoints. For the discrepancy terms we use Cauchy with weights 1/d.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open MeasureTheory Finset
open scoped ArithmeticFunction.Moebius
namespace Chan

def budget (T : ℝ) := 1 + Real.log (2 + 32*T)

lemma budget_one {T : ℝ} (hT : 0 < T) : 1 ≤ budget T :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

lemma p32_root {B : ℝ} (hB : 0 < B) : p32 B = Real.sqrt B * B := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hB.ne']
  unfold p32
  norm_num

lemma base_le_p32 {B : ℝ} (hB : 1 ≤ B) : B ≤ p32 B := by
  have hp : 0 < B := by linarith
  rw [p32_root hp]
  exact le_mul_of_one_le_left hp.le (Real.one_le_sqrt.mpr hB)

def fluct (H B t : ℝ) : ℝ :=
  ∑ d ∈ levels B, (μ d : ℝ) * diffBox H (width B d) ((d:ℝ)^2) t

def drift (H B t : ℝ) : ℝ :=
  ∑ d ∈ levels B, (μ d : ℝ) * fill H (width B d) ((d:ℝ)^2) t

lemma reg_fluct (H B : ℝ) : Regular (fluct H B) :=
  Regular.sum (levels B)
    (u := fun d t => (μ d : ℝ) * diffBox H (width B d) ((d:ℝ)^2) t)
    (fun _ _ => (reg_box ..).scale _)

lemma reg_drift (H B : ℝ) : Regular (drift H B) :=
  Regular.sum (levels B)
    (u := fun d t => (μ d : ℝ) * fill H (width B d) ((d:ℝ)^2) t)
    (fun _ _ => (reg_fill ..).scale _)

lemma split_band {B : ℝ} (hB : 0 < B) (H : ℝ) :
    band H B = fun t => fluct H B t + drift H B t := by
  funext t
  rw [band_eq hB,fluct,drift,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [diffBox,D,fill,← mul_add,sub_add_cancel]

private lemma mu_le (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma cost_le {T B : ℝ} (_hT : 0 < T) (hB : 1 ≤ B) (hh : p32 B ≤ 16*T) :
    ∑ d ∈ levels B, (d:ℝ)⁻¹ ≤ budget T := by
  have h : B ≤ 16*T := (base_le_p32 hB).trans hh
  exact (level_harmonic hB).trans
    (add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith)))

private lemma drift_le {T H B : ℝ} (hT : 0 < T) (hH : 0 < H)
    (hB : 1 ≤ B) (hh : p32 B ≤ 16*T) :
    energy T (drift H B) ≤ 64 * (H/T*B)^2 * (budget T)^2 := by
  have hB' : 0 < B := by linarith
  refine (energy_le_of_bound hT (reg_drift H B)
    (A := 4*(H/T)*B*budget T) ?_).trans_eq (by ring)
  intro t ht
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_le hT hB hh) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := level_one hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hL : 0 < width B d := by unfold width; positivity
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans ?_
  refine (fill_bound hT hH hL (by positivity) ht.1.le).trans ?_
  rw [mul_assoc (4*(H/T)),width,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hB'.le hd' (by nlinarith)) (by positivity)

def BoxEstimate (C : ℝ) : Prop :=
  ∀ T H L W : ℝ,
    1 ≤ T → 0 < H → 16*H ≤ T → 1/2 ≤ L → 1 ≤ W → p32 (W*L) ≤ 16*T →
    energy T (diffBox H L W) ≤
      C * (H/T) * (T / p32 (W*L)) * L * (1 + Real.log (2+T+L))^3

private lemma one_box {T H B C : ℝ} (hC : 0 < C) (est : BoxEstimate C)
    (hT : 1 ≤ T) (hH : 0 < H) (hHT : 16*H ≤ T) (hB : 1 ≤ B)
    (hh : p32 B ≤ 16*T) {d : ℕ} (hd : d ∈ levels B) :
    ((d:ℝ)⁻¹)⁻¹ * energy T
      (fun t => (μ d : ℝ) * diffBox H (width B d) ((d:ℝ)^2) t) ≤
        C * (H / Real.sqrt B) * budget T^3 * (d:ℝ)⁻¹ := by
  have ht : 0 < T := by linarith
  have hb : 0 < B := by linarith
  have hd1 := level_one hd
  have hd' : 0 < (d:ℝ) := by linarith
  obtain ⟨hl,hl',he⟩ := level_width hb hd
  have hlp : 0 < width B d := by linarith
  have hp : 0 < p32 B := p32_pos hb
  have h := est T H (width B d) ((d:ℝ)^2) hT hH hHT hl
    (one_le_pow₀ hd1) (by rwa [he])
  rw [he] at h
  have hu : B ≤ 16*T := (base_le_p32 hB).trans hh
  have hlog : 1 + Real.log (2+T+width B d) ≤ budget T :=
    add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))
  have hl0 : 0 ≤ 1 + Real.log (2+T+width B d) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hμ : (μ d:ℝ)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (mu_le d)
  rw [inv_inv, energy_scale]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (energy_nonneg ht _) hμ).trans h) hd'.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlog 3) (by positivity)) hd'.le).trans ?_
  rw [p32_root hb, width]
  apply le_of_eq
  field_simp

private lemma fluct_le {T H B C : ℝ} (hC : 0 < C) (est : BoxEstimate C)
    (hT : 1 ≤ T) (hH : 0 < H) (hHT : 16*H ≤ T) (hB : 1 ≤ B)
    (hh : p32 B ≤ 16*T) :
    energy T (fluct H B) ≤ C * (H / Real.sqrt B) * budget T^5 := by
  have ht : 0 < T := by linarith
  have hb : 0 < B := by linarith
  have hp : 0 < budget T := lt_of_lt_of_le zero_lt_one (budget_one ht)
  have hbnd := cost_le ht hB hh
  let u (d : ℕ) (t : ℝ) := (μ d:ℝ) * diffBox H (width B d) ((d:ℝ)^2) t
  have hw (d : ℕ) (hd : d ∈ levels B) : 0 < (d:ℝ)⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one (level_one hd))
  have hs := energy_sum ht (levels B) (fun d => (d:ℝ)⁻¹)
    (u := u) (fun _ _ => (reg_box ..).scale _) hw
  refine hs.trans ?_
  have hm := sum_le_sum fun d hd => one_box hC est hT hH hHT hB hh (d := d) hd
  rw [← mul_sum] at hm
  refine (mul_le_mul_of_nonneg_left hm (sum_nonneg fun d hd => (hw d hd).le)).trans ?_
  refine (mul_le_mul hbnd (mul_le_mul_of_nonneg_left hbnd (by positivity))
    (by positivity) hp.le).trans_eq ?_
  ring

theorem band_bound (hb : BlockBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ T H B : ℝ, 1 ≤ T → 0 < H → 16*H ≤ T →
      1 ≤ B → p32 B ≤ 16*T →
      energy T (band H B) ≤ C * budget T^5 * (H / Real.sqrt B + (H/T*B)^2) := by
  obtain ⟨C,hC,h⟩ := hb
  refine ⟨2*C+128,by positivity,?_⟩
  intro T H B hT hH hHT hB hh
  have ht : 0 < T := by linarith
  have hp := budget_one ht
  have hlog : 0 < budget T := zero_lt_one.trans_le hp
  have hf := fluct_le hC h hT hH hHT hB hh
  have hd := drift_le ht hH hB hh
  have ha := energy_perturb ht (reg_fluct H B) (reg_drift H B) zero_lt_one
  rw [split_band (by linarith : 0 < B)]
  have hl : (budget T)^2 ≤ (budget T)^5 := pow_le_pow_right₀ hp (by decide)
  have h1 : 0 ≤ (budget T)^5 * (H / Real.sqrt B) := by positivity
  have h2 : 0 ≤ C * (budget T)^5 * (H/T*B)^2 := by positivity
  linarith only [(le_abs_self _).trans ha, hf, hd,
    mul_le_mul_of_nonneg_left hl (sq_nonneg (H/T*B)), h1,h2]

end Chan
