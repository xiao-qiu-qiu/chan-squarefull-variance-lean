import ChanDefs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Finite Möbius inversion for sums over the squarefree bases.
All divisibility statements below have positive arguments. -/

noncomputable section
open scoped ArithmeticFunction.Moebius

namespace Chan.Diagonal

private lemma square_dvd_iff {d a b : ℕ} (hd : d ≠ 0) (ha : a ≠ 0)
    (hb : Squarefree b) : d ^ 2 ∣ a ^ 2 * b ↔ d ∣ a := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) b⟩
  rw [← Nat.factorization_le_iff_dvd hd ha]
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd)
    (mul_ne_zero (pow_ne_zero _ ha) hb.ne_zero), Nat.factorization_mul
      (pow_ne_zero _ ha) hb.ne_zero, Nat.factorization_pow, Nat.factorization_pow] at h
  intro p
  have h₁ := h p
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h₁
  have h₂ := hb.natFactorization_le_one p
  omega

private lemma squarefree_weight {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (∑ d ∈ Finset.Icc 1 N with d ^ 2 ∣ n, (μ d : ℝ)) =
      if Squarefree n then 1 else 0 := by
  obtain ⟨b, a, hb, ha, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hdvd : a ^ 2 ∣ n := ⟨b, he.symm⟩
  have haN : a ≤ N :=
    (Nat.le_of_dvd hn (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdvd)).trans hN
  have hset : (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ n) = a.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, h⟩
      rw [← he] at h
      exact ⟨(square_dvd_iff (Nat.ne_of_gt hd) ha.ne' hsf).mp h, ha.ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h ha, (Nat.le_of_dvd ha h).trans haN⟩,
        dvd_trans (pow_dvd_pow_of_dvd h 2) hdvd⟩
  have hiff : Squarefree n ↔ a = 1 := by
    refine ⟨fun h => Nat.isUnit_iff.mp (h a (by simpa only [sq] using hdvd)), ?_⟩
    rintro rfl
    simpa only [← he, one_pow, one_mul] using hsf
  have hsum : ∑ d ∈ a.divisors, μ d = if a = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [hset, ← Int.cast_sum, hsum]
  simp [hiff]

private lemma sum_multiples (N D : ℕ) (hD : 0 < D) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (N / D), f (D * k)) =
      ∑ n ∈ Finset.Icc 1 N with D ∣ n, f n := by
  refine Finset.sum_bij (fun k _ => D * k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have h := (Nat.le_div_iff_mul_le hD).mp hk₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hD hk₁,
      by rwa [Nat.mul_comm]⟩, dvd_mul_right D k⟩
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hD he
  · intro n hn
    obtain ⟨hm, k, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    have hk : 0 < k := Nat.pos_of_mul_pos_left hlo
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hD).mpr
      (by rwa [Nat.mul_comm])⟩, rfl⟩

/-- Invert the squarefree sieve without changing the original integer cutoff. -/
lemma sum_sf_eq (N : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ sf N, f b) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ∑ k ∈ Finset.Icc 1 (N / d^2), f (d^2 * k) := by
  rw [sf, Finset.sum_filter]
  calc
    _ = ∑ b ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d^2 ∣ b then (μ d : ℝ) * f b else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hb
      rw [← Finset.sum_filter, ← Finset.sum_mul, squarefree_weight h₁ h₂]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have h : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [sum_multiples N _ (pow_pos h 2) f, Finset.mul_sum, Finset.sum_filter]

end Chan.Diagonal
