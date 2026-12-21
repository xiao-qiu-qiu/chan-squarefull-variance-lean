import ChanDensity
import ChanBands
import ChanContinuous
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The exact change from Lebesgue measure on x to the weighted measure on t. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

open Finset MeasureTheory
namespace Chan

def bias (H B : ℝ) : ℝ := H * ((∑ b ∈ sf ⌊B⌋₊, 1 / p32 b) - K)

def remainder (R B t : ℝ) : ℝ :=
  part (R^60) B t - small R t + bias (R^60) B

lemma reg_part (H B : ℝ) : Regular (part H B) :=
  Regular.sum (sf ⌊B⌋₊) (u := fun b => df H b) (fun b _ => reg_df H b)

lemma reg_remainder (R B : ℝ) : Regular (remainder R B) :=
  ((reg_part (R^60) B).sub (reg_small R)).add (Regular.const _)

private lemma saw_nat {x : ℝ} (hx : 0 ≤ x) :
    saw x = (⌊x⌋₊:ℝ) - x := by
  rw [saw, ← Int.natCast_floor_eq_floor hx, Int.cast_natCast]

theorem root_expansion {t H B : ℝ} (ht : 0 ≤ t) (hH : 0 ≤ H)
    (hB : t + H ≤ p32 ⌊B⌋₊) :
    Q ((t+H)^2) - Q (t^2) - K*H = part H B t + bias H B := by
  rw [count_formula (add_nonneg ht hH) hB, count_formula ht
    ((le_add_of_nonneg_right hH).trans hB), part, bias, mul_sub, mul_comm H K,
    ← add_sub_assoc, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  have hp : 0 < p32 b := p32_pos (Nat.cast_pos.mpr (mem_sf.mp hb).1)
  rw [df,saw_nat (div_nonneg (add_nonneg ht hH) hp.le),
    saw_nat (div_nonneg ht hp.le),add_div]
  ring

private lemma root_integral {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    (∫ x in Set.Ioc (T^2) (2 * T^2), g x) =
      ∫ t in Set.Ioc T (T * Real.sqrt 2), 2*t*g (t^2) := by
  let s := Set.Ioc T (T * Real.sqrt 2)
  have hu : (T * Real.sqrt 2)^2 = 2 * T^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm]
  have im : (fun t : ℝ => t^2) '' s = Set.Ioc (T^2) (2*T^2) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' := hT.trans ht.1
      exact ⟨(sq_lt_sq₀ hT.le ht'.le).mpr ht.1,
        ((sq_le_sq₀ ht'.le (by positivity : 0 ≤ T*Real.sqrt 2)).mpr ht.2).trans_eq hu⟩
    · intro hx
      have hx' : 0 ≤ x := (sq_nonneg T).trans hx.1.le
      refine ⟨Real.sqrt x, ⟨(Real.lt_sqrt hT.le).mpr hx.1, ?_⟩,Real.sq_sqrt hx'⟩
      exact Real.sqrt_le_iff.mpr ⟨by positivity,hx.2.trans_eq hu.symm⟩
  have inj : Set.InjOn (fun t : ℝ => t^2) s := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (hT.le.trans hx.1.le) (hT.le.trans hy.1.le)).mp he
  have hd (t : ℝ) (_ : t ∈ s) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*t) s t := by
    simpa using ((hasDerivAt_pow 2 t).hasDerivWithinAt (s := s))
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd inj g]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hT.le.trans ht.1.le)), smul_eq_mul]

set_option maxRecDepth 5000 in
theorem variance_identity {R T B : ℝ} (hR : 0 < R) (hT : 0 < T) (ht : R^60 ≤ T)
    (hB : 3*T ≤ p32 ⌊B⌋₊) :
    variance (T^2) (R^60) = energy T (fun t => small R t + remainder R B t) := by
  rw [variance, energy, root_integral hT]
  refine congrArg (fun z : ℝ => z / T^2) ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t hmem => ?_
  have hpos := hT.trans hmem.1
  have hhi : t ≤ 2*T := by
    apply hmem.2.trans
    rw [mul_comm]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb : t + R^60 ≤ p32 ⌊B⌋₊ := by linarith
  have he : t^2 + 2*t*R^60 + (R^60)^2 = (t+R^60)^2 := by ring
  rw [Real.sqrt_sq hpos.le, he, root_expansion hpos.le (by positivity) hb, remainder]
  ring

end Chan
