import ChanSpacingFreq
import Mathlib.Tactic.FieldSimp

/-!
# A packing bound for integral points in a narrow cone

The integer part of the scaled slope plus the gcd distinguishes all points.
The gcd only occurs once in the bound, even for repeated slopes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Finset

namespace Chan.Spacing

private theorem dvdGap {f a b : ℕ} (ha : f ∣ a) (hb : f ∣ b) (h : a < b) :
    (f : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
  have hnat := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  rw [← Nat.cast_sub h.le]
  exact_mod_cast hnat

/-- The nonzero integer determinant contains the cube of the common factor. -/
theorem gcdCube {b d m n : ℕ} (hb : Squarefree b) (hd : Squarefree d)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : ¬ (b = d ∧ m = n)) :
    (↑(b.gcd d) : ℝ)^3 ≤ |(m:ℝ)^2 * (d:ℝ)^3 - (n:ℝ)^2 * (b:ℝ)^3| := by
  have h : m^2 * d^3 ≠ n^2 * b^3 := fun he => hne (natDiagonal hb hd hm hn he)
  have hl : b.gcd d ^ 3 ∣ m^2 * d^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right b d) 3) _
  have hr : b.gcd d ^ 3 ∣ n^2 * b^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left b d) 3) _
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hgap := dvdGap hl hr hlt
    rw [abs_sub_comm]
    push_cast at hgap
    exact hgap.trans (le_abs_self _)
  · have hgap := dvdGap hr hl hgt
    push_cast at hgap
    exact hgap.trans (le_abs_self _)

private def pointCode (L l : ℝ) (x : ℕ × ℕ) : ℕ :=
  ⌊L^2 * ((x.2 : ℝ) / x.1 - l)⌋₊ + x.1.gcd x.2

private theorem code_lt {L l : ℝ} {b d c e : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hbL : (b:ℝ) ≤ L) (hcL : (c:ℝ) ≤ L) (hl : l ≤ (d:ℝ) / b)
    (hs : (d:ℝ) / b < (e:ℝ) / c) :
    pointCode L l (b, d) < pointCode L l (c, e) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hcross : d * c < e * b := by
    exact_mod_cast (div_lt_div_iff₀ hb' hc').mp hs
  have hgap := dvdGap (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b d) c)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b d) e) hcross
  push_cast at hgap
  have hscaled : (↑(b.gcd d) : ℝ) ≤ L^2 * ((e:ℝ) / c - (d:ℝ) / b) := by
    calc
      _ ≤ (e:ℝ) * b - (d:ℝ) * c := hgap
      _ = ((b:ℝ) * c) * ((e:ℝ) / c - (d:ℝ) / b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul hbL hcL hc'.le (hb'.le.trans hbL))
        (sub_nonneg.mpr hs.le)
  have hstep : L^2 * ((d:ℝ) / b - l) + ↑(b.gcd d) ≤ L^2 * ((e:ℝ) / c - l) := by
    linarith only [hscaled]
  have hfloor := Nat.floor_mono hstep
  rw [Nat.floor_add_natCast (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hl))] at hfloor
  exact lt_of_le_of_lt hfloor (Nat.lt_add_of_pos_right (Nat.gcd_pos_of_pos_left e hc))

private theorem same_slope {b d c e : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hs : (d:ℝ) / b = (e:ℝ) / c) (hg : b.gcd d = c.gcd e) :
    (b, d) = (c, e) := by
  have he : d * c = e * b := by
    exact_mod_cast (div_eq_div_iff (by positivity : (b:ℝ) ≠ 0)
      (by positivity : (c:ℝ) ≠ 0)).mp hs
  have hbc : b * (c.gcd e) = c * (b.gcd d) := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, mul_comm b c, mul_comm b e, ← he, mul_comm d c]
  rw [← hg] at hbc
  have h := Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left d hb) hbc
  subst c
  exact Prod.ext rfl (Nat.mul_right_cancel hb he)

/-- A uniform count in a slope interval, without primitive representatives. -/
theorem slope_gcd_pack (S : Finset (ℕ × ℕ)) {L l v F : ℝ}
    (hlv : l ≤ v) (hF : 0 ≤ F)
    (hs : ∀ x ∈ S, 0 < x.1 ∧ (x.1:ℝ) ≤ L ∧ l ≤ (x.2:ℝ) / x.1 ∧
      (x.2:ℝ) / x.1 ≤ v ∧ (↑(x.1.gcd x.2) : ℝ) ≤ F) :
    (S.card:ℝ) ≤ L^2 * (v - l) + F := by
  have hcard : S.card ≤ (Icc 1 ⌊L^2 * (v - l) + F⌋₊).card := by
    apply card_le_card_of_injOn (pointCode L l)
    · intro x hx
      obtain ⟨hb, _, hlo, hhi, hg⟩ := hs x hx
      apply mem_Icc.mpr
      constructor
      · exact le_trans (Nat.gcd_pos_of_pos_left x.2 hb) (Nat.le_add_left _ _)
      · apply Nat.le_floor
        rw [pointCode, Nat.cast_add]
        exact add_le_add ((Nat.floor_le
          (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hlo))).trans
            (mul_le_mul_of_nonneg_left (sub_le_sub hhi le_rfl) (sq_nonneg L))) hg
    · rintro ⟨b, d⟩ hx ⟨c, e⟩ hy he
      obtain ⟨hb, hbL, hl, _, _⟩ := hs (b, d) hx
      obtain ⟨hc, hcL, hl', _, _⟩ := hs (c, e) hy
      rcases lt_trichotomy ((d:ℝ) / b) ((e:ℝ) / c) with h | h | h
      · exact False.elim ((code_lt hb hc hbL hcL hl h).ne he)
      · apply same_slope hb hc h
        simp only [pointCode, h, Nat.add_right_inj] at he
        exact he
      · exact False.elim ((code_lt hc hb hcL hbL hl' h).ne he.symm)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans
    (Nat.floor_le (add_nonneg (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hlv)) hF))

end Chan.Spacing
