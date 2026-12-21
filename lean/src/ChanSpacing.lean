import ChanSpacingPack
import ChanSpacingSum

/-!
# Weighted spacing on the small squarefree bases

Fix the two positive harmonics. A small difference of frequencies confines
the ratio of the bases to a short interval. The integer determinant bounds
their gcd. The slope packing lemma then counts the close pairs, including all
multiplicities. A finite dyadic sum covers the whole integration kernel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Finset

namespace Chan
namespace Spacing

/-- The center of the interval of slopes is the square of this root. -/
private theorem center {m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ a : ℝ, 0 ≤ a ∧ m * a^3 = n ∧ 1 ≤ m * a := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  let a := (n / m) ^ ((1:ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have he : m * a^3 = n := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast (div_nonneg hn0.le hm0.le),
      show (1:ℝ) / 3 * ↑(3:ℕ) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hm0.ne']
  refine ⟨a, ha, he, ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (mul_nonneg hm0.le ha)
  calc
    (1:ℝ)^3 = 1 := one_pow _
    _ ≤ m^2 * n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hn
    _ = (m * a)^3 := by rw [← he]; ring

private theorem square_gap {z a m n : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (he : m * a^3 = n) (hma : 1 ≤ m * a) :
    |z^2 - a^2| ≤ |m * z^3 - n| := by
  have h : z + a ≤ m * (z^2 + z*a + a^2) := by
    apply (le_mul_of_one_le_left (add_nonneg hz ha) hma).trans
    linarith only [mul_nonneg hm (sq_nonneg z)]
  calc
    _ = |z - a| * (z + a) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hz ha), mul_comm]
    _ ≤ |z - a| * (m * (z^2 + z*a + a^2)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by
      rw [← he, show m*z^3 - m*a^3 = (z-a) * (m * (z^2 + z*a + a^2)) by ring,
        abs_mul, abs_of_nonneg (show 0 ≤ m * (z^2 + z*a + a^2) by positivity)]

private theorem slope_gap {a b d m n : ℝ} (hb : 0 < b) (hd : 0 < d)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (he : m * a^3 = n) (hma : 1 ≤ m * a) :
    |d / b - a^2| ≤ |m / p32 b - n / p32 d| * p32 d := by
  have hp : 0 < p32 d := Real.rpow_pos_of_pos hd _
  have hz : (Real.sqrt (d / b))^3 = p32 d / p32 b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (div_nonneg hd.le hb.le),
      show (1:ℝ) / 2 * ↑(3:ℕ) = 3 / 2 by norm_num]
    exact Real.div_rpow hd.le hb.le _
  have h := square_gap (Real.sqrt_nonneg (d / b)) ha hm he hma
  rw [Real.sq_sqrt (div_nonneg hd.le hb.le), hz] at h
  refine h.trans (le_of_eq ?_)
  conv_rhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ n hp.ne']
  congr 1
  ring

private theorem det_identity {b d m n : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : 0 ≤ m) (hn : 0 ≤ n) :
    |m^2*d^3 - n^2*b^3| =
      |m / p32 b - n / p32 d| * (m * p32 b * d^3 + n * p32 d * b^3) := by
  have hp : 0 < p32 b := Real.rpow_pos_of_pos hb _
  have hq : 0 < p32 d := Real.rpow_pos_of_pos hd _
  have gap : (m / p32 b - n / p32 d) * (p32 b * p32 d) = m * p32 d - n * p32 b := by
    rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_comm (p32 b) (p32 d),
      ← mul_assoc, div_mul_cancel₀ _ hq.ne']
  have factor : (p32 b * p32 d) * (m * p32 d + n * p32 b) =
      m * p32 b * d^3 + n * p32 d * b^3 := by
    rw [← p32_sq hd.le, ← p32_sq hb.le]
    ring
  have he : m^2*d^3 - n^2*b^3 =
      (m / p32 b - n / p32 d) * (m * p32 b * d^3 + n * p32 d * b^3) := by
    rw [← factor, ← mul_assoc, gap, ← p32_sq hd.le, ← p32_sq hb.le]
    ring
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ m * p32 b * d^3 + n * p32 d * b^3 by positivity)]

private theorem period_le {R b : ℝ} (hr : 1 ≤ R) (hb : 0 ≤ b) (hB : b ≤ R^41) :
    p32 b ≤ R^62 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  rw [p32_sq hb]
  calc
    _ ≤ (R^41)^3 := pow_le_pow_left₀ hb hB 3
    _ = R^123 := by ring
    _ ≤ R^124 := pow_le_pow_right₀ hr (by decide)
    _ = _ := by ring

private theorem det_term {R b d m : ℝ} (hr : 1 ≤ R) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 ≤ m) (hB : b ≤ R^41) (hD : d ≤ R^41) (hM : m ≤ R^46) :
    m * p32 b * d^3 ≤ R^231 := by
  have hp : 0 < p32 b := Real.rpow_pos_of_pos hb _
  calc
    _ ≤ R^46 * R^62 * (R^41)^3 :=
      mul_le_mul (mul_le_mul hM (period_le hr hb.le hB) hp.le (hm.trans hM))
        (pow_le_pow_left₀ hd.le hD 3) (by positivity) (by positivity)
    _ = _ := by ring

private theorem gcd_le {R u : ℝ} {b d m n : ℕ}
    (hr : 1 ≤ R) (hu : 1 ≤ u) (hb : Squarefree b) (hd : Squarefree d)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hB : (b:ℝ) ≤ R^41) (hD : (d:ℝ) ≤ R^41)
    (hM : (m:ℝ) ≤ R^46) (hN : (n:ℝ) ≤ R^46) (hne : ¬ (b = d ∧ m = n))
    (hgap : |(m:ℝ) / p32 b - (n:ℝ) / p32 d| ≤ u / R^120) :
    (↑(b.gcd d) : ℝ) ≤ 2 * u * R^37 := by
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb.ne_zero
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  have hdet := gcdCube hb hd hm hn hne
  rw [det_identity hb0 hd0 (Nat.cast_nonneg m) (Nat.cast_nonneg n)] at hdet
  have hterm := add_le_add (det_term hr hb0 hd0 (Nat.cast_nonneg m) hB hD hM)
    (det_term hr hd0 hb0 (Nat.cast_nonneg n) hD hB hN)
  have h2u : 1 ≤ 2 * u := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
  refine hdet.trans ?_
  calc
    _ ≤ u / R^120 * (R^231 + R^231) :=
      mul_le_mul_of_nonneg hgap hterm (abs_nonneg _) (by positivity)
    _ = 2 * u * R^111 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    _ ≤ (2 * u)^3 * R^111 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_right₀ h2u (by decide : 1 ≤ 3)
    _ = _ := by ring

def offPairs (R : ℝ) (m n : ℕ) : Finset (ℕ × ℕ) :=
  ((sf ⌊R^41⌋₊) ×ˢ (sf ⌊R^41⌋₊)).filter (fun x => ¬ (x.1 = x.2 ∧ m = n))

def separation (T : ℝ) (m n : ℕ) (x : ℕ × ℕ) : ℝ :=
  T * |(m:ℝ) / p32 x.1 - (n:ℝ) / p32 x.2|

private theorem off_size {R : ℝ} (hr : 1 ≤ R) (m n : ℕ) :
    ((offPairs R m n).card : ℝ) ≤ R^82 := by
  have hbase : ((sf ⌊R^41⌋₊).card : ℝ) ≤ R^41 := by
    have hc := card_le_card (filter_subset Squarefree (Icc 1 ⌊R^41⌋₊))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  unfold offPairs
  apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
  rw [card_product, Nat.cast_mul]
  exact (mul_le_mul hbase hbase (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-- At the rescaled distance u, a linear estimate suffices for the dyadic sum. -/
theorem near_column {R T : ℝ} (hr : 1 ≤ R) (hT : R^120 ≤ T)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hM : (m:ℝ) ≤ R^46) (hN : (n:ℝ) ≤ R^46)
    (u : ℝ) (hu : 1 ≤ u) :
    (((offPairs R m n).filter (fun x => separation T m n x ≤ u)).card : ℝ)
      ≤ 4 * R^37 * u := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, ha, he, hma⟩ := center hm' hn'
  have hw : 0 ≤ u / R^58 := by positivity
  apply le_trans (b := (R^41)^2 * ((a^2 + u / R^58) - (a^2 - u / R^58)) + 2 * u * R^37)
  · apply slope_gcd_pack _ (by linarith only [hw]) (by positivity)
    rintro ⟨b, d⟩ hx
    obtain ⟨hoff, hclose⟩ := mem_filter.mp hx
    obtain ⟨hpair, hne⟩ := mem_filter.mp hoff
    obtain ⟨hb, hd⟩ := mem_product.mp hpair
    obtain ⟨hb0, hbn, hbs⟩ := baseInfo hb
    obtain ⟨hd0, hdn, hds⟩ := baseInfo hd
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb0
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
    have hB : (b:ℝ) ≤ R^41 := (Nat.cast_le.mpr hbn).trans (Nat.floor_le (by positivity))
    have hD : (d:ℝ) ≤ R^41 := (Nat.cast_le.mpr hdn).trans (Nat.floor_le (by positivity))
    have hgap : |(m:ℝ) / p32 b - (n:ℝ) / p32 d| ≤ u / R^120 := by
      apply (le_div_iff₀ (by positivity : 0 < R^120)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hT (abs_nonneg _)).trans hclose
    have hs : |(d:ℝ) / b - a^2| ≤ u / R^58 := by
      calc
        _ ≤ _ := slope_gap hb' hd' ha (Nat.cast_nonneg m) he hma
        _ ≤ (u / R^120) * R^62 :=
          mul_le_mul_of_nonneg hgap (period_le hr hd'.le hD) (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
    obtain ⟨hlo, hhi⟩ := abs_le.mp hs
    refine ⟨hb0, hB, ?_, ?_, gcd_le hr hu hbs hds hm hn hB hD hM hN hne hgap⟩
    · change a^2 - u / R^58 ≤ (d:ℝ) / b
      linarith only [hlo]
    · change (d:ℝ) / b ≤ a^2 + u / R^58
      linarith only [hhi]
  · have hwidth : (R^41)^2 * ((a^2 + u / R^58) - (a^2 - u / R^58)) = 2 * u * R^24 := by
      rw [show a^2 + u / R^58 - (a^2 - u / R^58) = 2 * u / R^58 by ring,
        ← mul_div_assoc, div_eq_iff (by positivity)]
      ring
    rw [hwidth]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 24 ≤ 37))
      (by positivity : 0 ≤ 2 * u)
    linarith only [hh]

end Spacing

/-- The bound includes all non-diagonal pairs with the full integral weight. -/
theorem spacing_bound : SpacingBound := by
  refine ⟨1320, by norm_num, ?_⟩
  intro R T hR hT m n hm hn hM hN
  have hr : 1 ≤ R := by linarith
  have h := Spacing.rootBound (Spacing.offPairs R m n) (Spacing.separation T m n) hR
    (Spacing.off_size hr m n) (Spacing.near_column hr hT hm hn hM hN)
  rw [Spacing.offPairs, sum_filter, sum_product] at h
  simpa only [Spacing.separation, ite_not] using h

end Chan
