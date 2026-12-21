import ChanWindow
import ChanChoice

/-!
# The whole contribution above the Fourier cutoff

The logarithm in the number of bands is harmless in the polynomial
window range. The second term in the bound is where the upper endpoint
of the conjecture enters the argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open Finset
namespace Chan

lemma reg_band (H B : ℝ) : Regular (band H B) :=
  (reg_part H (2*B)).sub (reg_part H B)

private lemma telescope (R t : ℝ) (k : ℕ) :
    ∑ i ∈ range k, band (R^60) (edge R i) t =
      part (R^60) (edge R k) t - small R t := by
  have key : ∀ i, band (R^60) (edge R i) t =
      part (R^60) (edge R (i+1)) t - part (R^60) (edge R i) t := by
    intro i
    rw [edge_succ,band]
  simp_rw [key]
  rw [sum_range_sub (fun i => part (R^60) (edge R i) t)]
  simp only [edge, pow_zero,mul_one,part,small]

private lemma size_bound {R T : ℝ} (hR : 1 ≤ R) (hT : 0 < T)
    {i : ℕ} (hi : p32 (edge R i) ≤ 16*T) :
    R^60 / Real.sqrt (edge R i) + (R^60/T * edge R i)^2 ≤
      256 * size R T := by
  have he := edge_one hR i
  have h0 := root3_pos hT
  have h : R^60/T * edge R i ≤ 16 * (R^60/root3 T) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hT h0]
    have h' := base_ratio hT he hi
    linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ R^60)]
  have hs : R^60 / Real.sqrt (edge R i) ≤ R^60 / Real.sqrt (R^41) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt (edge_base hR i))
  have he0 : 0 < edge R i := by linarith
  unfold size
  linarith only [hs,pow_le_pow_left₀ (by positivity) h 2,
    show 0 ≤ R^60 / Real.sqrt (R^41) by positivity]

private lemma bias_bound {R T B : ℝ} (hr : 1 ≤ R) (ht : 0 < T) (hb : 1 ≤ B)
    (h : 3*T ≤ p32 ⌊B⌋₊) :
    energy T (fun _ => bias (R^60) B) ≤ 144 * size R T := by
  have hN : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by simpa using hb)
  have hq := root3_pos ht
  have hb' : |bias (R^60) B| ≤ 6 * (R^60/root3 T) := by
    rw [bias, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R^60), abs_sub_comm]
    have hle : 6 / Real.sqrt ((⌊B⌋₊:ℝ)+1) ≤ 6 / root3 T :=
      div_le_div_of_nonneg_left (by norm_num) hq
        (final_root ht h)
    exact (mul_le_mul_of_nonneg_left ((K_tail hN).trans hle) (by positivity : 0 ≤ R^60)).trans_eq
      (by ring)
  refine (energy_le_of_bound ht (Regular.const _) (fun _ _ => hb')).trans ?_
  unfold size
  linarith only [show 0 ≤ R^60 / Real.sqrt (R^41) by positivity]

private lemma finite_fold {R T C : ℝ} (hC : 0 < C) (hT : 0 < T)
    {k : ℕ} (hk : (k:ℝ) ≤ 3*budget T)
    (h : ∀ i ∈ range k, energy T (band (R^60) (edge R i)) ≤
      256*C*budget T^5 * size R T) :
    energy T (fun t => part (R^60) (edge R k) t - small R t) ≤
      2304*C*budget T^7 * size R T := by
  have hl : 0 < budget T := zero_lt_one.trans_le (budget_one hT)
  have hp : 0 ≤ size R T := by unfold size; positivity
  have hu := energy_sum hT (range k) (fun _ => (1:ℝ))
    (u := fun i => band (R^60) (edge R i))
    (fun _ _ => reg_band _ _) (fun _ _ => zero_lt_one)
  simp only [telescope, sum_const, card_range, nsmul_eq_mul, mul_one, inv_one, one_mul] at hu
  have hs := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  refine hu.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)).trans ?_)
  rw [← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
    (by positivity)).trans_eq (by ring)

theorem full_remainder (b : BlockBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ R T : ℝ, 2 ≤ R → R^120 ≤ T →
      ∃ B : ℝ, 3*T ≤ p32 ⌊B⌋₊ ∧
        energy T (remainder R B) ≤ C * budget T^7 * size R T := by
  obtain ⟨C,hC,h⟩ := band_bound b
  refine ⟨4608*C+288,by positivity,?_⟩
  intro R T hR hRT
  have hr : 1 ≤ R := by linarith
  have ht : 1 ≤ T := (one_le_pow₀ hr).trans hRT
  have ht' : 0 < T := by linarith
  have hH : 16*R^60 ≤ T := by
    have h16 : 16 ≤ R^60 := by
      have h4 := pow_le_pow_left₀ (by norm_num) hR 4
      exact (show (16:ℝ) ≤ R^4 by norm_num at h4; exact h4).trans
        (pow_le_pow_right₀ hr (by decide))
    apply le_trans _ hRT
    rw [show 120 = 60+60 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h16 (by positivity)
  obtain ⟨k,hk,hcut,hprev⟩ := choose_cutoff hR hRT
  refine ⟨edge R k,hcut,?_⟩
  have hlog := budget_one ht'
  have hp : 0 < budget T := zero_lt_one.trans_le hlog
  have hs : 0 ≤ size R T := by unfold size; positivity
  have hf : energy T (fun t => part (R^60) (edge R k) t - small R t) ≤
      2304*C*budget T^7*size R T := by
    refine finite_fold hC ht' hk fun i hi => ?_
    have hpi := hprev i (mem_range.mp hi)
    refine (h T (R^60) _ ht (by positivity) hH (edge_one hr i) hpi).trans ?_
    exact (mul_le_mul_of_nonneg_left (size_bound hr ht' hpi) (by positivity)).trans_eq (by ring)
  have hd := bias_bound hr ht' (edge_one hr k) hcut
  have hadd := energy_perturb ht' ((reg_part (R^60) (edge R k)).sub (reg_small R))
    (Regular.const (bias (R^60) (edge R k))) zero_lt_one
  have hq := le_mul_of_one_le_left hs (one_le_pow₀ (n := 7) hlog)
  unfold remainder
  linarith only [(le_abs_self _).trans hadd,hf,hd,hq]

end Chan
