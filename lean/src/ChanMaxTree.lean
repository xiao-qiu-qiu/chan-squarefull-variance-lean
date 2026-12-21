import ChanMaxMass
import Mathlib.MeasureTheory.Order.Lattice

/-!
# A dyadic maximal inequality for multiplicatively shifted sawtooths

Each prefix meets at most one selected block at each level. The sum of
the squares of all blocks is used as a common pointwise majorant after
paying one extra factor for the tree depth.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Finset
namespace Chan.Maximal

def tree (q x : ℝ) : ℕ → ℕ → ℝ
  | 0, a => (inc (Ioc a (a+1)) x (q*x))^2
  | k+1, a => (inc (Ioc a (a+2^(k+1))) x (q*x))^2 +
      (tree q x k a + tree q x k (a + 2^k))

theorem tree_nonneg (q x : ℝ) (k a : ℕ) : 0 ≤ tree q x k a := by
  induction k generalizing a with
  | zero => rw [tree]; exact sq_nonneg _
  | succ k ih =>
    rw [tree]
    exact add_nonneg (sq_nonneg _) (add_nonneg (ih _) (ih _))

theorem tree_full (q x : ℝ) (k a : ℕ) :
    (inc (Ioc a (a+2^k)) x (q*x))^2 ≤ tree q x k a := by
  cases k with
  | zero => simp only [tree, pow_zero, le_refl]
  | succ k =>
    rw [tree]
    exact le_add_of_nonneg_right (add_nonneg (tree_nonneg _ _ _ _) (tree_nonneg _ _ _ _))

private theorem cauchy_step {A B u v r : ℝ} (hr : 0 < r) (ha : A^2 ≤ u) (hb : B^2 ≤ r*v) :
    (A+B)^2 ≤ (r+1)*(u+v) := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [sq_nonneg (r*A-B),
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ r*(r+1)),
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r+1)]

private theorem dyadic_end (a k : ℕ) : a + 2^(k+1) = a + 2^k + 2^k := by
  rw [pow_succ, Nat.mul_two, Nat.add_assoc]

theorem tree_prefix (q x : ℝ) (k a j : ℕ) (ha : a ≤ j) (hj : j ≤ a + 2^k) :
    (inc (Ioc a j) x (q*x))^2 ≤ ((k:ℝ)+1)*tree q x k a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hj
    rcases (show j = a ∨ j = a+1 by omega) with h|h
    · rw [h]
      simpa [inc] using tree_nonneg q x 0 a
    · rw [h]
      simp [tree]
  | succ k ih =>
    let b := a + 2^k
    have hab : a ≤ b := Nat.le_add_right _ _
    rw [dyadic_end] at hj
    rw [tree, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
    rcases le_total j b with h|h
    · exact (ih a ha h).trans (mul_le_mul
        (by linarith) (le_add_of_nonneg_right (tree_nonneg _ _ _ _))
        (tree_nonneg _ _ _ _) (by positivity))
    · have he : inc (Ioc a j) x (q*x) =
          inc (Ioc a b) x (q*x) + inc (Ioc b j) x (q*x) :=
        (sum_Ioc_consecutive _ hab h).symm
      rw [he]
      exact cauchy_step (by positivity : (0:ℝ) < k+1) (tree_full q x k a) (ih b h hj)

theorem tree_int (q : ℝ) (k a : ℕ) :
    Integrable (fun x => tree q x k a) (volume.restrict domain) := by
  induction k generalizing a with
  | zero =>
    simp only [tree]
    exact inc_sq_integrable _ measurable_id (measurable_id.const_mul q)
  | succ k ih =>
    simp only [tree]
    exact (inc_sq_integrable _ measurable_id (measurable_id.const_mul q)).add ((ih _).add (ih _))

theorem tree_integral {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) (k a : ℕ) :
    (∫ x in domain, tree q x k a) ≤
      ((k:ℝ)+1) * (67108864 * (q-1)) * mass (Ioc a (a + 2^k)) := by
  have hblock (u v : ℕ) : (∫ x in domain, (inc (Ioc u v) x (q*x))^2) ≤
      67108864 * (q-1) * mass (Ioc u v) :=
    block_bound _ (fun n hn => (Nat.zero_le u).trans_lt (mem_Ioc.mp hn).1) hq hq'
  induction k generalizing a with
  | zero =>
    simpa only [tree, pow_zero, Nat.cast_zero, zero_add, one_mul] using hblock a (a+1)
  | succ k ih =>
    let b := a + 2^k
    let c := a + 2^(k+1)
    have hab : a ≤ b := Nat.le_add_right _ _
    have he : c = b + 2^k := dyadic_end a k
    have hbc : b ≤ c := by rw [he]; exact Nat.le_add_right _ _
    have hn : 0 ≤ q-1 := sub_nonneg.mpr hq
    have hi : Integrable (fun x => (inc (Ioc a c) x (q*x))^2) (volume.restrict domain) :=
      inc_sq_integrable _ measurable_id (measurable_id.const_mul q)
    have ihr := ih b
    rw [← he] at ihr
    have hit : Integrable (fun x => tree q x k a + tree q x k b) (volume.restrict domain) :=
      (tree_int q k a).add (tree_int q k b)
    rw [Nat.cast_succ]
    change (∫ x in domain, (inc (Ioc a c) x (q*x))^2 + (tree q x k a + tree q x k b)) ≤
      ((k:ℝ)+1+1) * (67108864 * (q-1)) * mass (Ioc a c)
    rw [integral_add hi hit, integral_add (tree_int q k a) (tree_int q k b)]
    have hmass := mul_le_mul_of_nonneg_left (mass_join hab hbc)
      (by positivity : (0:ℝ) ≤ ((k:ℝ)+1) * (67108864 * (q-1)))
    linarith only [hblock a c, ih a, ihr, hmass]

end Chan.Maximal
