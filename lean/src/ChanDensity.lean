import ChanArithmetic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The density in square root coordinates

We only need the elementary Dirichlet series of the squarefree integers.
A telescoping comparison gives the remainder uniformly, including small cutoffs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Finset Filter
open scoped Topology

noncomputable section
namespace Chan

theorem zeta_eq {s : ℝ} (hs : 1 < s) : zeta s = ∑' n : ℕ, 1 / (n:ℝ)^s := by
  rw [(Real.summable_one_div_nat_rpow.mpr hs).tsum_eq_zero_add]
  simp [zeta, Real.zero_rpow (by linarith : s ≠ 0)]

private def u (n : ℕ) : ℝ := 1 / (n:ℝ)^3

private def v (n : ℕ) : ℝ := if Squarefree n then 1 / p32 n else 0

private theorem u_sum : Summable u := by
  unfold u
  exact Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)

private theorem v_sum : Summable v := by
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => 1 / (n:ℝ)^((3:ℝ)/2))
  · intro n
    unfold v p32
    split <;> positivity
  · intro n
    unfold v p32
    split
    · exact le_rfl
    · positivity
  exact Real.summable_one_div_nat_rpow.mpr (by norm_num)

private lemma u_total : ∑' n, u n = zeta 3 := by
  rw [zeta_eq (by norm_num)]
  simp [u]

private lemma u_pos : 0 < ∑' n, u n :=
  u_sum.tsum_pos (fun _ => by unfold u; positivity) 1 (by simp [u])

private lemma v_total : ∑' n, v n = K := by
  unfold K
  rw [← u_total, eq_div_iff u_pos.ne', mul_comm, zeta_eq (by norm_num),
    tsum_mul_tsum_of_summable_norm u_sum.norm v_sum.norm]
  symm
  let g : ℕ × ℕ → ℝ := fun j => u j.1 * v j.2
  have aux (p : Function.support g) : 0 < p.val.1 ∧ Squarefree p.val.2 := by
    have h : u p.val.1 * v p.val.2 ≠ 0 := p.property
    constructor
    · exact Nat.pos_of_ne_zero fun hz => h (by simp [u,hz])
    · by_contra hf
      exact h (by simp [v,hf])
  apply tsum_eq_tsum_of_ne_zero_bij (g := g) (fun p => p.val.1^2 * p.val.2)
  · intro i j hij
    have h := unique_square_factor (aux i).1 (aux i).2 (aux j).1 (aux j).2 hij
    exact Subtype.ext (Prod.ext h.1 h.2)
  · intro n hn
    have hn' : n ≠ 0 := by
      intro h
      apply hn
      simp [h,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
    obtain ⟨a,b,rfl,hb⟩ := exists_sq_mul_squarefree n
    have ha : a ≠ 0 := fun h => hn' (by simp [h])
    have hp : 0 < p32 b := p32_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb.ne_zero))
    refine ⟨⟨(a,b),?_⟩,rfl⟩
    change u a * v b ≠ 0
    rw [v, ite_eq_left hb]
    unfold u
    positivity
  · intro p
    change 1 / ((↑(p.val.1^2 * p.val.2) : ℝ)^((3:ℝ)/2)) = u p.val.1 * v p.val.2
    rw [v, ite_eq_left (aux p).2]
    unfold u p32
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity) 2, div_mul_div_comm]
    norm_num

private lemma v_mass (N : ℕ) :
    ∑ b ∈ sf N, 1 / p32 b = ∑ i ∈ range (N+1), v i := by
  rw [sf, sum_filter]
  have he : Icc 1 N = (range (N+1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, mem_erase, mem_range]
    omega
  change ∑ i ∈ Icc 1 N, v i = _
  rw [he]
  have h0 : v 0 = 0 := by simp [v]
  simpa only [h0,add_zero] using sum_erase_add _ v (show 0 ∈ range (N+1) by simp)

private lemma v_drop {n : ℕ} (hn : 1 ≤ n) :
    v n ≤ 6 / Real.sqrt n - 6 / Real.sqrt (n + 1 : ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : Real.sqrt ((n:ℝ)+1) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt hn'.le]
    linarith
  have ht : p32 n = Real.sqrt n * n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn'.ne']
    unfold p32
    norm_num
  have hv : v n ≤ 1 / p32 n := by
    unfold v
    split
    · exact le_rfl
    · rw [ht]
      positivity
  refine hv.trans ?_
  rw [ht]
  have he : (Real.sqrt ((n:ℝ) + 1) - Real.sqrt n) *
      (Real.sqrt ((n:ℝ) + 1) + Real.sqrt n) = 1 := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
    ring
  have hp : 0 < Real.sqrt ((n:ℝ)+1) + Real.sqrt n := by positivity
  field_simp
  apply le_of_mul_le_mul_right _ hp
  have hb := mul_le_mul hd (add_le_add_left hd (Real.sqrt n)) hp.le (by positivity)
  linarith only [hb, congrArg (fun x : ℝ => (n:ℝ) * x) he, Real.sq_sqrt hn'.le]

theorem K_tail {N : ℕ} (hN : 1 ≤ N) :
    |K - ∑ b ∈ sf N, 1 / p32 b| ≤ 6 / Real.sqrt (N+1 : ℝ) := by
  rw [v_mass, ← v_total, ← v_sum.sum_add_tsum_nat_add (N+1), add_sub_cancel_left]
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    unfold v p32
    split <;> positivity
  rw [abs_of_nonneg (tsum_nonneg fun _ => hv _)]
  have hs := (summable_nat_add_iff (f := v) (N+1)).mpr v_sum
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun m => ?_)
  let f (j : ℕ) := 6 / Real.sqrt ((j+(N+1):ℕ):ℝ)
  calc
    _ ≤ ∑ i ∈ range m, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      simpa [f,add_assoc,add_comm,add_left_comm] using
        v_drop (show 1 ≤ i + (N+1) by omega)
    _ ≤ _ := by
      rw [sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

end Chan
