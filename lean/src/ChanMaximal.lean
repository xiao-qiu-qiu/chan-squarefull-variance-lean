import ChanMaxTree

/-!
# Maximal prefix estimate for Chan's squarefull variance problem

The domain and the real scale factor are exactly those of `Chan.MaxBound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open MeasureTheory Finset
namespace Chan.Maximal

private theorem prefix_choice (N : ℕ) (q x : ℝ) :
    ∃ j ≤ N, maxPrefix N q x = |inc (Ioc 0 j) x (q*x)| := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (s := range (N+1)) (by simp)
    (fun j => |initialSum q x j|)
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), he.trans ?_⟩
  have hset : Icc 1 j = Ioc 0 j := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold initialSum inc
  rw [hset]

theorem prefix_measurable (N : ℕ) (q : ℝ) : Measurable (maxPrefix N q) := by
  let f := fun (j : ℕ) (x : ℝ) => |initialSum q x j|
  have he : maxPrefix N q = (range (N+1)).sup' (by simp) f := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  exact Finset.measurable_sup' _ fun j _ =>
    habs.comp (inc_measurable (Icc 1 j) measurable_id (measurable_id.const_mul q))

theorem prefix_sq_integrable (N : ℕ) (q : ℝ) :
    IntegrableOn (fun x => (maxPrefix N q x)^2) domain := by
  refine Integrable.of_bound ((prefix_measurable N q).pow_const 2).aestronglyMeasurable
    ((N : ℝ)^2) (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨j, hj, h⟩ := prefix_choice N q x
  rw [h, Real.norm_eq_abs, abs_pow, abs_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (inc_bound _ _ _).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero]
  exact_mod_cast hj

theorem prefix_tree {N k : ℕ} (hN : N ≤ 2^k) (q x : ℝ) :
    (maxPrefix N q x)^2 ≤ ((k:ℝ)+1)*tree q x k 0 := by
  obtain ⟨j, hj, he⟩ := prefix_choice N q x
  rw [he, sq_abs]
  exact tree_prefix q x k 0 j (Nat.zero_le _) (by simpa only [zero_add] using hj.trans hN)

theorem prefix_dyadic {N k : ℕ} (hN : N ≤ 2^k) {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) :
    (∫ x in domain, (maxPrefix N q x)^2) ≤
      67108864 * (q-1) * ((2^k : ℕ) : ℝ)^2 * ((k:ℝ)+1)^3 := by
  have hpos : 0 ≤ q-1 := sub_nonneg.mpr hq
  have htree := tree_integral hq hq' k 0
  rw [zero_add] at htree
  calc
    _ ≤ ∫ x in domain, ((k:ℝ)+1)*tree q x k 0 :=
      integral_mono (prefix_sq_integrable N q) ((tree_int q k 0).const_mul _)
        (fun x => prefix_tree hN q x)
    _ = ((k:ℝ)+1) * ∫ x in domain, tree q x k 0 := integral_const_mul _ _
    _ ≤ ((k:ℝ)+1) * (((k:ℝ)+1) * (67108864 * (q-1)) *
          (((2^k : ℕ) : ℝ)^2 * ((k:ℝ)+1))) := by
      exact mul_le_mul_of_nonneg_left (htree.trans
        (mul_le_mul_of_nonneg_left (mass_dyadic k) (by positivity))) (by positivity)
    _ = _ := by ring

end Chan.Maximal

namespace Chan

/-- The squared maximal prefix on the prescribed real interval. -/
theorem max_bound : MaxBound := by
  refine ⟨2147483648, by norm_num, ?_⟩
  intro N hN q hq hq'
  obtain ⟨k, hk, hsize, hdepth⟩ := Chan.Maximal.dyadic_cover hN
  have hpos : 0 ≤ q-1 := sub_nonneg.mpr hq
  have hs := pow_le_pow_left₀ (by positivity) hsize 2
  have hd := pow_le_pow_left₀ (by positivity) hdepth 3
  calc
    _ ≤ _ := Chan.Maximal.prefix_dyadic hk hq hq'
    _ ≤ 67108864 * (q-1) * (2*(N:ℝ))^2 * (2*(1+Real.log (2+(N:ℝ))))^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hd (by positivity) (by positivity)
    _ = _ := by ring

end Chan
