import ChanBoxEstimate

/-! Selecting a last dyadic band beyond every contributing base. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace Chan

def edge (R : ℝ) (i : ℕ) : ℝ := R^41 * 2^i

def root3 (T : ℝ) : ℝ := T ^ ((1:ℝ)/3)

def size (R T : ℝ) : ℝ := R^60 / Real.sqrt (R^41) + (R^60 / root3 T)^2

lemma root3_pos {T : ℝ} (hT : 0 < T) : 0 < root3 T := Real.rpow_pos_of_pos hT _

lemma cube_root3 {T : ℝ} (hT : 0 ≤ T) : (root3 T)^3 = T := by
  rw [root3, ← Real.rpow_mul_natCast hT]
  norm_num

lemma edge_succ (R : ℝ) (i : ℕ) : edge R (i+1) = 2 * edge R i := by
  rw [edge, edge, pow_succ]
  ring

lemma edge_base {R : ℝ} (hR : 1 ≤ R) (i : ℕ) : R^41 ≤ edge R i :=
  le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ R^41) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

lemma edge_one {R : ℝ} (hR : 1 ≤ R) (i : ℕ) : 1 ≤ edge R i :=
  (one_le_pow₀ hR).trans (edge_base hR i)

private lemma last_floor {B T : ℝ} (hb : 2 ≤ B) (ht : 12*T ≤ p32 B) :
    3*T ≤ p32 ⌊B⌋₊ := by
  have h : B ≤ 2 * (⌊B⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one B,hb]
  have hd : p32 2 ≤ 4 := by
    rw [p32_root (by norm_num)]
    have := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 2 ∧ 2 ≤ (2:ℝ)^2 by norm_num)
    linarith
  have hu := p32_mono (by linarith : 0 ≤ B) h
  rw [show p32 (2 * (⌊B⌋₊:ℝ)) = p32 2 * p32 ⌊B⌋₊ from
    Real.mul_rpow (by norm_num) (by positivity)] at hu
  have hz : 0 ≤ p32 ⌊B⌋₊ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hd hz]

lemma choose_cutoff {R T : ℝ} (hR : 2 ≤ R) (hRT : R^120 ≤ T) :
    ∃ k : ℕ, (k:ℝ) ≤ 3 * budget T ∧ 3*T ≤ p32 ⌊edge R k⌋₊ ∧
      ∀ i : ℕ, i < k → p32 (edge R i) ≤ 16*T := by
  have hr : 1 ≤ R := by linarith
  have hT : 1 ≤ T := (one_le_pow₀ hr).trans hRT
  have ht : 0 < T := by linarith
  have up : ∃ i : ℕ, 12*T ≤ p32 (edge R i) := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (12*T) (by norm_num : (1:ℝ) < 2)
    exact ⟨i,hi.le.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr)).trans
      (base_le_p32 (edge_one hr i)))⟩
  let k := Nat.find up
  have hk : 12*T ≤ p32 (edge R k) := Nat.find_spec up
  have prev (i : ℕ) (hi : i < k) : p32 (edge R i) < 12*T :=
    lt_of_not_ge (Nat.find_min up hi)
  have hlo : 2 ≤ edge R k := hR.trans
    ((le_self_pow₀ hr (by decide : 41 ≠ 0)).trans (edge_base hr _))
  refine ⟨k,?_,last_floor hlo hk,fun i hi => (prev i hi).le.trans (by linarith)⟩
  have h1 := budget_one ht
  cases hkidx : k with
  | zero => norm_num; linarith
  | succ i =>
    have hi : i < k := by omega
    have hpow : (2:ℝ)^i ≤ 2+32*T := by
      apply (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr : 1 ≤ R^41)).trans
      exact (base_le_p32 (edge_one hr i)).trans ((prev i hi).le.trans (by linarith))
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h2 : 1/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    unfold budget at h1 ⊢
    push_cast
    linarith only [hlog,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) i)]

lemma base_ratio {T B : ℝ} (hT : 0 < T) (hB : 1 ≤ B) (h : p32 B ≤ 16*T) :
    B * root3 T ≤ 16 * T := by
  have hb : 0 < B := by linarith
  have hc := pow_le_pow_left₀ (p32_pos hb).le h 2
  rw [p32_sq hb.le] at hc
  have hu : (B * root3 T)^3 ≤ (16*T)^3 := by
    rw [mul_pow,cube_root3 hT.le]
    linarith only [mul_le_mul_of_nonneg_right hc hT.le,show 0 ≤ T^3 by positivity]
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) hu

lemma final_root {T : ℝ} (hT : 0 < T) {N : ℕ} (h : 3*T ≤ p32 N) :
    root3 T ≤ Real.sqrt ((N:ℝ)+1) := by
  have h1 := h.trans (p32_mono (Nat.cast_nonneg N) (le_add_of_nonneg_right zero_le_one))
  have he : (Real.sqrt ((N:ℝ)+1))^3 = p32 ((N:ℝ)+1) := by
    rw [pow_succ, Real.sq_sqrt (by positivity),p32_root (by positivity),mul_comm]
  refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) ?_
  rw [cube_root3 hT.le,he]
  linarith

end Chan
