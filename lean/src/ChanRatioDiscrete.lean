import ChanRatioIntegral
import Mathlib.Algebra.Order.Chebyshev

/-!
# Contiguous prefixes and endpoint crossings

For an integer in the outer sum, the only obstruction to using the original
sawtooth increment is crossing one of the two clipping endpoints. Each
crossing is supported on an interval of length at most 1024 * (q - 1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory

namespace Chan.Ratio

lemma prefix_le {j N : ℕ} (hj : j ≤ N) (q x : ℝ) :
    |initialSum q x j| ≤ maxPrefix N q x :=
  Finset.le_sup' (fun i => |initialSum q x i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma max_nonneg (N : ℕ) (q x : ℝ) : 0 ≤ maxPrefix N q x :=
  (abs_nonneg _).trans (prefix_le le_rfl q x)

lemma max_le (N : ℕ) (q x : ℝ) : maxPrefix N q x ≤ 2 * (N : ℝ) := by
  unfold maxPrefix
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hjN : (j : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  unfold initialSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 j, (2 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => (abs_sub _ _).trans ?_
      exact (add_le_add (abs_saw _) (abs_saw _)).trans (by norm_num)
    _ = (j : ℝ) * 2 := by simp [Nat.card_Icc]
    _ ≤ 2 * (N : ℝ) := by linarith

lemma max_measurable (N : ℕ) (q : ℝ) : Measurable (maxPrefix N q) := by
  refine Finset.measurable_range_sup'' (n := N)
    (f := fun j x => |initialSum q x j|) fun j _ => ?_
  have hi : Measurable (initialSum q · j) := by
    refine Finset.measurable_sum (Finset.Icc 1 j)
      (f := fun (n : ℕ) x => saw (q*x*n) - saw (x*n)) fun n _ => ?_
    exact (saw_measurable.comp ((measurable_const.mul measurable_id).mul measurable_const)).sub
      (saw_measurable.comp (measurable_id.mul measurable_const))
  simpa only [Real.norm_eq_abs] using hi.norm

private lemma interval_sum_le {i j N : ℕ} (hj : j ≤ N) (q x : ℝ) :
    |∑ n ∈ Finset.Ioc i j, (saw (q*x*n) - saw (x*n))| ≤ 2 * maxPrefix N q x := by
  rcases le_total i j with hij | hji
  · have hgrid (k : ℕ) : Finset.Icc 1 k = Finset.Ioc 0 k := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have heq : initialSum q x i +
        (∑ n ∈ Finset.Ioc i j, (saw (q*x*n) - saw (x*n))) = initialSum q x j := by
      unfold initialSum
      rw [hgrid i, hgrid j, ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
        Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le i) hij]
    rw [← eq_sub_iff_add_eq'] at heq
    rw [heq, two_mul]
    exact (abs_sub _ _).trans (add_le_add (prefix_le hj q x) (prefix_le (hij.trans hj) q x))
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hji), Finset.sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (max_nonneg N q x)

private def interior (a b q x : ℝ) (n : ℕ) : ℝ :=
  if a < x*n ∧ x*n ≤ b then saw (q*x*n) - saw (x*n) else 0

private lemma interior_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (q : ℝ) :
    |∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, interior a b q x n| ≤ 2 * maxPrefix ⌊b⌋₊ q x := by
  have hf : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n : ℕ => a < x*n ∧ x*n ≤ b) =
      Finset.Ioc (max ⌊a⌋₊ ⌊a/x⌋₊) (min ⌊b⌋₊ ⌊b/x⌋₊) := by
    rw [← Finset.Ioc_inter_Ioc]
    ext n
    rw [Finset.mem_filter, Finset.mem_inter,
      mem_grid (div_nonneg ha hx.le) (div_nonneg hb hx.le), Set.mem_Ioc,
      div_lt_iff₀ hx, le_div_iff₀ hx, mul_comm (n : ℝ) x]
  unfold interior
  rw [← Finset.sum_filter, hf]
  exact interval_sum_le (min_le_left _ _) q x

def band (c q : ℝ) (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioc (c/n - 1024*(q-1)) (c/n)) (fun _ => 1)

def boundaries (a b q x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (band a q n x + band b q n x)

private lemma band_nonneg (c q : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ band c q n x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma band_eq_one {c q x : ℝ} {n : ℕ} (hn : 0 < n) (hx : x ≤ 1024)
    (hq : 1 ≤ q) (hl : x*n ≤ c) (hr : c < q*x*n) : band c q n x = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨?_, (le_div_iff₀ hn').mpr hl⟩) _
  have he := (div_lt_iff₀ hn').mpr hr
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq)]

private lemma clip_left {a b y : ℝ} (h : y ≤ a) : clip a b y = a :=
  max_eq_left ((min_le_right _ _).trans h)

private lemma clip_mid {a b y : ℝ} (h : a ≤ y) (h' : y ≤ b) : clip a b y = y := by
  rw [clip, min_eq_right h', max_eq_right h]

private lemma clip_right {a b y : ℝ} (hab : a ≤ b) (h : b ≤ y) : clip a b y = b := by
  rw [clip, min_eq_left h, max_eq_right hab]

private lemma saw_pair_sq (y z : ℝ) : (saw y - saw z)^2 ≤ 4 := by
  have h : |saw y - saw z| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_saw _) (abs_saw _)).trans (by norm_num))
  nlinarith [sq_abs (saw y - saw z), abs_nonneg (saw y - saw z)]

private lemma error_sq {a b q x : ℝ} (hab : a ≤ b) (hq : 1 ≤ q)
    (hx : 0 < x) (hX : x ≤ 1024) (n : ℕ) (hn : 0 < n) :
    (swing a b q x n - interior a b q x n)^2 ≤
      4 * (band a q n x + band b q n x) := by
  have ha' := band_nonneg a q n x
  have hb' := band_nonneg b q n x
  have hstep : x*n ≤ q*x*n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx.le hq) (Nat.cast_nonneg n)
  unfold swing interior
  rcases le_or_gt (x*n) a with hlow | hlow
  · rw [ite_eq_right (fun h => (not_lt.mpr hlow) h.1), sub_zero, clip_left hlow]
    rcases le_or_gt (q*x*n) a with hz | hz
    · rw [clip_left hz, sub_self]
      linarith only [ha', hb']
    · rw [band_eq_one hn hX hq hlow hz]
      linarith only [saw_pair_sq (clip a b (q*x*n)) a, hb']
  rcases le_or_gt (x*n) b with hhigh | hhigh
  · rw [ite_eq_left ⟨hlow, hhigh⟩, clip_mid hlow.le hhigh, sub_sub_sub_cancel_right]
    rcases le_or_gt (q*x*n) b with hz | hz
    · rw [clip_mid (hlow.le.trans hstep) hz, sub_self]
      linarith only [ha', hb']
    · rw [clip_right hab hz.le, band_eq_one hn hX hq hhigh hz]
      linarith only [saw_pair_sq b (q*x*n), ha']
  · rw [ite_eq_right (fun h => (not_le.mpr hhigh) h.2), clip_right hab hhigh.le,
      clip_right hab (hhigh.le.trans hstep), sub_self, sub_zero]
    linarith only [ha', hb']

lemma grid_card_le {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b := by
  rw [Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hb)

private lemma errors_le {a b q x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 1 ≤ q)
    (hx : 0 < x) (hX : x ≤ 1024) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (swing a b q x n - interior a b q x n))^2 ≤
      b * (4 * boundaries a b q x) := by
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine mul_le_mul (grid_card_le (ha.trans hab) a) ?_ (by positivity) (ha.trans hab)
  rw [boundaries, Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn =>
    error_sq hab hq hx hX n ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)

lemma model_sq_le {a b q x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 1 ≤ q) (hq' : q ≤ 2)
    (hx : 0 < x) (hX : x ≤ 1024) :
    (D a b (swing a b q x))^2 ≤
      12 * (maxPrefix ⌊b⌋₊ q x)^2 + (12*b) * boundaries a b q x + 27*(q-1)*b^2 := by
  let s := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  let p := ∑ n ∈ s, interior a b q x n
  let r := ∑ n ∈ s, (swing a b q x n - interior a b q x n)
  let v := ∫ u in Set.Ioc a b, swing a b q x u
  have hdec : D a b (swing a b q x) = p + r - v := by
    unfold D p r v s
    rw [Finset.sum_sub_distrib]
    ring
  have hp : p^2 ≤ (2 * maxPrefix ⌊b⌋₊ q x)^2 := by
    have h := interior_le ha (ha.trans hab) hx q
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hr : r^2 ≤ b * (4 * boundaries a b q x) := errors_le ha hab hq hx hX
  have hv : v^2 ≤ (3 * (q-1) * b)^2 := by
    have h := continuous_part_le ha hab hq x
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hcost : (q-1)^2 * b^2 ≤ (q-1) * b^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [hdec]
  linarith only [hp, hr, hv, hcost, sq_nonneg (p-r), sq_nonneg (p+v), sq_nonneg (r+v)]

end Chan.Ratio
