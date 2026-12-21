import ChanFourierApprox
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Expand the weighted square of the finite approximation. Only the difference
of the two positive frequencies can vanish. The sum of the frequencies
has a uniform lower bound and contributes a smaller error.
-/

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Real Topology

namespace Chan.SmallFourier

def gapCost (T : ℝ) (b d m n : ℕ) : ℝ :=
  if b = d ∧ m = n then 0 else min 1 (1 / (T * |freq b m - freq d n|))

def pairMain (R : ℝ) (b d m n : ℕ) : ℝ :=
  if b = d ∧ m = n then amplitude (R^60 / p32 b) m ^ 2 / 2 else 0

def pairAvg (R T : ℝ) (b d m n : ℕ) : ℝ :=
  avg T fun t => atom (R^60) b m t * atom (R^60) d n t

theorem freq_sum_bound {R T : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T)
    {b d m n : ℕ} (hb : b ∈ bases R) (hd : d ∈ bases R)
    (hm : 1 ≤ m) (H : ℝ) :
    |avg T (wave H (freq b m + freq d n))| ≤ 8 * (1/R^58) := by
  have hR0 : 0 < R := by linarith
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hRT
  obtain ⟨hp, hb'⟩ := period_bounds hR hb
  have hd' := (period_bounds hR hd).1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < freq b m := by unfold freq; positivity
  have hc : 0 ≤ freq d n := by unfold freq; positivity
  have hs : 0 < freq b m + freq d n := by positivity
  refine (avg_wave_decay hT hs.ne' H).trans ?_
  rw [abs_of_pos hs, mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    R^58 ≤ R^120 * freq b m := by
      unfold freq
      rw [← mul_div_assoc, le_div_iff₀ hp]
      calc
        R^58 * p32 b ≤ R^58 * R^62 := by gcongr
        _ = R^120 := by ring
        _ ≤ R^120 * m := le_mul_of_one_le_right (by positivity) hm'
    _ ≤ T * (freq b m + freq d n) := by gcongr; exact le_add_of_nonneg_right hc

theorem freq_diff_bound {R T : ℝ} (hT : 0 < T)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n)
    {b d m n : ℕ} (hb : b ∈ bases R) (hd : d ∈ bases R)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (H : ℝ) :
    |avg T (wave H (freq b m - freq d n)) - (if b = d ∧ m = n then 1 else 0)| ≤
      8 * gapCost T b d m n := by
  unfold gapCost
  split_ifs with he
  · obtain ⟨rfl, rfl⟩ := he
    rw [sub_self, avg_wave_zero hT, sub_self, abs_zero, mul_zero]
  · rw [sub_zero]
    exact avg_wave_min hT (sub_ne_zero.mpr (fun eq => he (hi hb hd hm hn eq))) _

theorem pair_identity (R T : ℝ) (b d m n : ℕ) :
    pairAvg R T b d m n - pairMain R b d m n =
      amplitude (R^60 / p32 b) m * amplitude (R^60 / p32 d) n / 2 *
        ((avg T (wave (R^60) (freq b m - freq d n)) -
          (if b = d ∧ m = n then 1 else 0)) +
        avg T (wave (R^60) (freq b m + freq d n))) := by
  have hp : (fun t => atom (R^60) b m t * atom (R^60) d n t) =
      (fun t => (amplitude (R^60 / p32 b) m * amplitude (R^60 / p32 d) n) *
        (wave (R^60) (freq b m) t * wave (R^60) (freq d n) t)) := by
    funext t
    unfold atom
    ring
  rw [pairAvg, hp, avg_mul, avg_wave_pair]
  unfold pairMain
  split_ifs with he
  · obtain ⟨rfl, rfl⟩ := he
    ring
  · ring

theorem pair_estimate {R T : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n)
    {b d m n : ℕ} (hb : b ∈ bases R) (hd : d ∈ bases R)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |pairAvg R T b d m n - pairMain R b d m n| ≤
      (16 * (1 / (m:ℝ)) * (1 / (n:ℝ))) * (gapCost T b d m n + 1 / R^58) := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hRT
  rw [pair_identity, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hdif := freq_diff_bound hT hi hb hd hm hn (R^60)
  have hsum := freq_sum_bound (n := n) hR hRT hb hd hm (R^60)
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul (abs_amplitude hm _) (abs_amplitude hn _) (abs_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))
    ((abs_add_le _ _).trans (add_le_add hdif hsum)) (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem pair_main_sum (R : ℝ) :
    (∑ m ∈ modes R, ∑ n ∈ modes R, ∑ b ∈ bases R, ∑ d ∈ bases R,
      pairMain R b d m n) = truncDiag R := by
  apply sum_congr rfl
  intro m hm
  rw [sum_eq_single_of_mem m hm]
  · apply sum_congr rfl
    intro b hb
    rw [sum_eq_single_of_mem b hb]
    · simp [pairMain]
    · intro d _ hd
      simp [pairMain, Ne.symm hd]
  · intro n _ hn
    simp [pairMain, Ne.symm hn]

private theorem square_expansion {ι κ : Type} (s : Finset ι) (u : Finset κ) (f : ι → κ → ℝ) :
    (∑ m ∈ s, ∑ b ∈ u, f m b) ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, ∑ b ∈ u, ∑ d ∈ u, f m b * f n d := by
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  simp_rw [sum_mul, mul_sum]

theorem pair_avg_sum {R T : ℝ} (hT : 0 < T) :
    energy T (approx R) =
      ∑ m ∈ modes R, ∑ n ∈ modes R, ∑ b ∈ bases R, ∑ d ∈ bases R,
        pairAvg R T b d m n := by
  rw [energy_avg hT]
  unfold approx pairAvg
  simp_rw [square_expansion]
  have distribute {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
      avg T (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avg T (f i) :=
    avg_sum _ _ (fun i _ => (hf i).intervalIntegrable _ _)
  unfold atom wave
  rw [distribute _ _ (by intro; fun_prop)]
  apply sum_congr rfl
  intro m _
  rw [distribute _ _ (by intro; fun_prop)]
  apply sum_congr rfl
  intro n _
  rw [distribute _ _ (by intro; fun_prop)]
  apply sum_congr rfl
  intro b _
  rw [distribute _ _ (by intro; fun_prop)]

private theorem sum_frequency_cost {R : ℝ} (hR : 2 ≤ R) :
    (∑ _b ∈ bases R, ∑ _d ∈ bases R, 1 / R^58) ≤ R^39 := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hc := base_card hR0.le
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ R^41 * (R^41 * (1 / R^58)) := by gcongr
    _ = R^24 := by field_simp
    _ ≤ R^39 := pow_le_pow_right₀ hR1 (by norm_num)

theorem pair_cost {R T C : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : (∑ b ∈ bases R, ∑ d ∈ bases R, gapCost T b d m n) ≤ C * R^39) :
    |(∑ b ∈ bases R, ∑ d ∈ bases R, pairAvg R T b d m n) -
      ∑ b ∈ bases R, ∑ d ∈ bases R, pairMain R b d m n| ≤
    (16*(C+1)*R^39) * ((1 / (m:ℝ)) * (1 / (n:ℝ))) := by
  simp only [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ b ∈ bases R, ∑ d ∈ bases R, (16 * (1 / (m:ℝ)) * (1 / (n:ℝ))) *
        (gapCost T b d m n + 1/R^58) := by
      apply sum_le_sum
      intro b hb
      apply (abs_sum_le_sum_abs ..).trans
      exact sum_le_sum (fun d hd => pair_estimate hR hRT hi hb hd hm hn)
    _ ≤ _ := by
      simp only [← mul_sum, sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add hs (sum_frequency_cost hR))
        (by positivity : 0 ≤ 16 * (1 / (m:ℝ)) * (1 / (n:ℝ)))).trans_eq ?_
      ring

theorem log_modes {R : ℝ} (hR : 2 ≤ R) :
    (∑ m ∈ modes R, 1 / (m:ℝ)) ≤ 1 + 46 * Real.log R := by
  have h := harmonic_floor_le_one_add_log (R^46) (one_le_pow₀ (by linarith))
  rw [Real.log_pow] at h
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div,
    modes, cutoff, Nat.cast_ofNat] using h

theorem approximation_bound (hs : SpacingBound)
    (hi : ∀ {N b d m n : ℕ}, b ∈ sf N → d ∈ sf N → 1 ≤ m → 1 ≤ n →
      (m:ℝ) / p32 b = (n:ℝ) / p32 d → b = d ∧ m = n) :
    ∃ A : ℝ, 0 < A ∧ ∀ R T : ℝ, 2 ≤ R → R^120 ≤ T →
      |energy T (approx R) - truncDiag R| ≤ A * R^39 * (1+46*Real.log R)^2 := by
  obtain ⟨C,hC,hspace⟩ := hs
  refine ⟨16*(C+1), by positivity, ?_⟩
  intro R T hR hRT
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hRT
  rw [pair_avg_sum hT, ← pair_main_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ m ∈ modes R, ∑ n ∈ modes R,
        (16*(C+1)*R^39) * ((1 / (m:ℝ)) * (1 / (n:ℝ))) := by
      apply sum_le_sum
      intro m hm
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro n hn
      obtain ⟨hm₁,hm₂⟩ := mode_bounds hm
      obtain ⟨hn₁,hn₂⟩ := mode_bounds hn
      exact pair_cost hR hRT hi hm₁ hn₁ (hspace R T hR hRT m n hm₁ hn₁ hm₂ hn₂)
    _ = (16*(C+1)*R^39) * (∑ m ∈ modes R, 1 / (m:ℝ)) ^ 2 := by
      simp only [sq, ← mul_sum, ← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (log_modes hR) _) (by positivity)

end Chan.SmallFourier
