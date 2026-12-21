import ChanDefs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The inner discrepancy and the continuous part of the ratio correlation

The endpoints are clipped before the floor is taken. For the outer integral
we dilate the integration variable, keeping the parameter x fixed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory

namespace Chan.Ratio

def clip (a b y : ℝ) : ℝ := max a (min b y)

def swing (a b q x u : ℝ) : ℝ :=
  saw (clip a b (q*x*u)) - saw (clip a b (x*u))

lemma abs_saw (y : ℝ) : |saw y| ≤ 1 := by
  unfold saw
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y], by linarith [Int.floor_le y]⟩

lemma saw_measurable : Measurable saw := by
  have h : saw = fun y : ℝ => -Int.fract y := by
    ext y
    rw [saw, Int.fract, neg_sub]
  rw [h]
  exact measurable_fract.neg

lemma clip_measurable (a b : ℝ) : Measurable (clip a b) := by
  unfold clip
  fun_prop

lemma mem_grid {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ (n : ℝ) ∈ Set.Ioc a b := by
  rw [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb, Set.mem_Ioc]

private lemma clipped_inter (a b y z : ℝ) :
    Set.Ioc a b ∩ Set.Ioc y z = Set.Ioc (clip a b y) (clip a b z) := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_Ioc, clip, max_lt_iff, min_lt_iff,
    le_max_iff, le_min_iff]
  grind

lemma discrepancy_window {a b y z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hyz : y ≤ z) :
    D a b (Set.indicator (Set.Ioc y z) (fun _ => (1 : ℝ))) =
      saw (clip a b z) - saw (clip a b y) := by
  classical
  have hl : 0 ≤ clip a b y := ha.trans (le_max_left _ _)
  have hr : 0 ≤ clip a b z := ha.trans (le_max_left _ _)
  have hle : clip a b y ≤ clip a b z := max_le_max le_rfl (min_le_min le_rfl hyz)
  have hfilter :
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc y z) =
        Finset.Ioc ⌊clip a b y⌋₊ ⌊clip a b z⌋₊ := by
    ext n
    rw [Finset.mem_filter, mem_grid ha (ha.trans hab), mem_grid hl hr]
    exact Set.ext_iff.mp (clipped_inter a b y z) n
  have hcount :
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        (Set.Ioc y z).indicator (fun _ => (1 : ℝ)) (n : ℝ)) =
        (⌊clip a b z⌋ : ℝ) - (⌊clip a b y⌋ : ℝ) := by
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hle),
      natCast_floor_eq_intCast_floor hr, natCast_floor_eq_intCast_floor hl]
  rw [D, hcount, setIntegral_indicator measurableSet_Ioc, clipped_inter, setIntegral_const,
    Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_one, saw, saw]
  ring

lemma ratio_eq {a b q x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 1 ≤ q) (hx : 0 ≤ x) :
    ratio a b q x = D a b (swing a b q x) := by
  have point (u : ℝ) (hu : u ∈ Set.Ioc a b) :
      D a b (Set.indicator (Set.Ioc (x*u) (q*x*u)) (fun _ => (1 : ℝ))) =
        swing a b q x u := by
    have hxu : x*u ≤ q*x*u :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx hq) (ha.trans hu.1.le)
    exact discrepancy_window ha hab hxu
  unfold ratio
  exact congrArg₂ (fun t u : ℝ => t - u)
    (Finset.sum_congr rfl fun n hn => point n ((mem_grid ha (ha.trans hab) n).mp hn))
    (setIntegral_congr_fun measurableSet_Ioc point)

lemma model_measurable (a b q : ℝ) :
    Measurable (fun x => D a b (swing a b q x)) := by
  have hm : Measurable (fun p : ℝ × ℝ => swing a b q p.1 p.2) := by
    unfold swing
    exact ((saw_measurable.comp (clip_measurable a b)).comp
      ((measurable_const.mul measurable_fst).mul measurable_snd)).sub
      ((saw_measurable.comp (clip_measurable a b)).comp (measurable_fst.mul measurable_snd))
  have hsec (n : ℕ) : Measurable (fun x : ℝ => swing a b q x n) := by
    have hq : Measurable (fun x : ℝ => q*x*n) := by fun_prop
    have hid : Measurable (fun x : ℝ => x*n) := by fun_prop
    exact ((saw_measurable.comp (clip_measurable a b)).comp hq).sub
      ((saw_measurable.comp (clip_measurable a b)).comp hid)
  have hs := Finset.measurable_sum (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)
    (f := fun (n : ℕ) x => swing a b q x n) fun n _ => hsec n
  have hi : Measurable (fun x => ∫ u in Set.Ioc a b, swing a b q x u) :=
    (StronglyMeasurable.integral_prod_right (f := swing a b q)
      (ν := volume.restrict (Set.Ioc a b)) hm.stronglyMeasurable).measurable
  exact hs.sub hi

private lemma integral_unit_bound {g : ℝ → ℝ} (hg : ∀ u, |g u| ≤ 1)
    {a b : ℝ} (hab : a ≤ b) : |∫ u in a..b, g u| ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := g) (C := 1)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg u)
  rwa [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h

/-- The cost of a dilation comes from two moving endpoints and its Jacobian. -/
private lemma integral_dilation {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ u, |g u| ≤ 1)
    {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 1 ≤ q) :
    |∫ u in Set.Ioc a b, g (q*u) - g u| ≤ 3 * (q-1) * b := by
  have hi (c d : ℝ) : IntervalIntegrable g volume c d := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hg u
  have hiq : IntervalIntegrable (fun u => g (q*u)) volume a b := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hg (q*u)
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub hiq (hi a b)]
  have change := intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b) g q
  rw [smul_eq_mul] at change
  have shift :
      (∫ u in a..b, g (q*u)) - (∫ u in a..b, g u) =
        (∫ u in b..q*b, g u) - (∫ u in a..q*a, g u) -
          (q-1) * (∫ u in a..b, g (q*u)) := by
    linarith only [change,
      intervalIntegral.integral_add_adjacent_intervals (hi a (q*a)) (hi (q*a) (q*b)),
      intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (q*b))]
  have hb := ha.trans hab
  have hbound : |∫ u in a..b, g (q*u)| ≤ b - a :=
    integral_unit_bound (g := fun u => g (q*u)) (fun u => hg (q*u)) hab
  rw [shift]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq)]
  have hends := (abs_sub _ _).trans
    (add_le_add (integral_unit_bound hg (le_mul_of_one_le_left hb hq))
      (integral_unit_bound hg (le_mul_of_one_le_left ha hq)))
  refine (add_le_add hends (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hq))).trans ?_
  nlinarith

lemma continuous_part_le {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 1 ≤ q) (x : ℝ) :
    |∫ u in Set.Ioc a b, swing a b q x u| ≤ 3 * (q-1) * b := by
  let g := fun u : ℝ => saw (clip a b (x*u))
  have hm : Measurable g :=
    (saw_measurable.comp (clip_measurable a b)).comp (measurable_const.mul measurable_id)
  have h : swing a b q x = fun u => g (q*u) - g u := by
    ext u
    unfold swing g
    rw [show q*x*u = x*(q*u) by ring]
  rw [h]
  exact integral_dilation hm (fun _ => abs_saw _) ha hab hq

end Chan.Ratio
