import ChanConjecture
import ChanNative

/-!
# Chan's first conjecture on the variance of squarefull numbers

Theorem 2 of the second paper of T. H. Chan proves a subrange
unconditionally. The present argument covers Conjecture 1 of the first
paper, arXiv:2205.12108v2, page 2, over the entire stated range.
The theorem below uses only standard Lean and Mathlib constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Chan

theorem constant_positive :
    let Z := fun s : ℝ => (riemannZeta (s : ℂ)).re
    0 < 4 * Z (4/3) / (3 * Z 2) *
      ∫ u in Set.Ioi (0:ℝ), Real.sinc (Real.pi * u)^2 * u ^ ((1:ℝ)/3) := by
  simpa only [V, zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 4/3),
    zeta_eq_riemannZeta_re (by norm_num : (1:ℝ) < 2)] using variance_constant_pos

/-- Uniformity means that the threshold in X is independent of the real parameter H. -/
theorem solution :
    let count := fun y : ℝ => (((Finset.Icc 1 ⌊y⌋₊).filter fun n =>
      ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n).card : ℝ)
    let Z := fun s : ℝ => (riemannZeta (s : ℂ)).re
    ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
        X^ε ≤ H → H ≤ X ^ ((1:ℝ)/4 - ε) →
        |((∫ x in Set.Ioc X (2 * X),
            (count (x + 2 * Real.sqrt x * H + H^2) - count x -
              Z (3/2) / Z 3 * H)^2) / X) /
          ((4 * Z (4/3) / (3 * Z 2) *
            (∫ u in Set.Ioi (0:ℝ), Real.sinc (Real.pi * u)^2 * u ^ ((1:ℝ)/3))) *
            H^((2:ℝ)/3)) - 1| < δ :=
  native_of_core chan_one

end Chan
