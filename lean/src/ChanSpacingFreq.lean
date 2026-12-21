import ChanDefs

/-!
# Uniqueness of the positive Fourier frequencies

The parity of each prime valuation recovers the squarefree base from the
squared frequency. The integer version is also used for the spacing bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Chan

namespace Spacing

theorem p32_sq {x : ℝ} (hx : 0 ≤ x) : (p32 x)^2 = x^3 := by
  rw [p32, ← Real.rpow_mul_natCast hx,
    show (3:ℝ) / 2 * ↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]

theorem baseInfo {N b : ℕ} (hb : b ∈ sf N) :
    0 < b ∧ b ≤ N ∧ Squarefree b := by
  obtain ⟨h, hs⟩ := Finset.mem_filter.mp hb
  exact ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2, hs⟩

theorem natDiagonal {b d m n : ℕ} (hb : Squarefree b) (hd : Squarefree d)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (he : m^2 * d^3 = n^2 * b^3) :
    b = d ∧ m = n := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have h : ∀ p : ℕ, 2 * m.factorization p + 3 * d.factorization p =
      2 * n.factorization p + 3 * b.factorization p := by
    intro p
    have hh := congrArg (fun x : ℕ => x.factorization p) he
    rw [Nat.factorization_mul (pow_ne_zero _ hm0) (pow_ne_zero _ hd.ne_zero),
        Nat.factorization_mul (pow_ne_zero _ hn0) (pow_ne_zero _ hb.ne_zero)] at hh
    simpa only [Nat.factorization_pow, Finsupp.smul_apply, Finsupp.add_apply,
      smul_eq_mul] using hh
  have hbd : b = d := by
    apply Nat.factorization_inj hb.ne_zero hd.ne_zero
    ext p
    have := h p
    have h₁ := hb.natFactorization_le_one p
    have h₂ := hd.natFactorization_le_one p
    omega
  refine ⟨hbd, Nat.factorization_inj hm0 hn0 ?_⟩
  ext p
  rw [hbd] at h
  have := h p
  omega

end Spacing

/-- Distinct positive modes on squarefree bases have distinct frequencies. -/
theorem freq_inj {N b d m n : ℕ} (hb : b ∈ sf N) (hd : d ∈ sf N)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : (m:ℝ) / p32 b = (n:ℝ) / p32 d) : b = d ∧ m = n := by
  obtain ⟨hb0, _, hbs⟩ := Spacing.baseInfo hb
  obtain ⟨hd0, _, hds⟩ := Spacing.baseInfo hd
  have hp : 0 < p32 b := Real.rpow_pos_of_pos (by positivity) _
  have hq : 0 < p32 d := Real.rpow_pos_of_pos (by positivity) _
  have h := congrArg (fun x : ℝ => x^2) ((div_eq_div_iff hp.ne' hq.ne').mp he)
  rw [mul_pow, mul_pow, Spacing.p32_sq (Nat.cast_nonneg d),
    Spacing.p32_sq (Nat.cast_nonneg b)] at h
  apply Spacing.natDiagonal hbs hds hm hn
  exact_mod_cast h

end Chan
