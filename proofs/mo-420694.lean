import OMAStatements.S_mo_420694
import Mathlib

namespace OMA420694

lemma sin_bounds (x a b : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    a - b ^ 3 / 6 ≤ Real.sin x ∧ Real.sin x ≤ b - a ^ 3 / 6 + b ^ 5 / 100 := by
  have hx0 : 0 ≤ x := le_trans ha hax
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have h1 := Real.sin_ge_sub_cube hx0
  have h2 := Real.sin_bound hx1
  rw [abs_of_nonneg hx0] at h2
  have h3 : x ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 hxb 3
  have h4 : a ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ha hax 3
  have h5 : x ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hx0 hxb 5
  have h6 := (abs_le.mp h2).2
  constructor <;> linarith

lemma w_bounds (x a b lo hi : ℝ) (j : ℕ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1)
    (hpos : 0 ≤ a - b ^ 3 / 6)
    (hlo : lo ≤ (a - b ^ 3 / 6) ^ 2 * 2 ^ j)
    (hhi : (b - a ^ 3 / 6 + b ^ 5 / 100) ^ 2 * 2 ^ j ≤ hi) :
    lo ≤ Real.sin x ^ 2 * 2 ^ j ∧ Real.sin x ^ 2 * 2 ^ j ≤ hi := by
  obtain ⟨h1, h2⟩ := sin_bounds x a b ha hax hxb hb
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : (a - b ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ hpos h1 2
  have e2 : Real.sin x ^ 2 ≤ (b - a ^ 3 / 6 + b ^ 5 / 100) ^ 2 :=
    pow_le_pow_left₀ (le_trans hpos h1) h2 2
  constructor
  · exact le_trans hlo (mul_le_mul_of_nonneg_right e1 h2j.le)
  · exact le_trans (mul_le_mul_of_nonneg_right e2 h2j.le) hhi

lemma red (n m : ℤ) : Real.sin (n : ℝ) ^ 2 = Real.sin ((n : ℝ) - m * Real.pi) ^ 2 := by
  have h := Real.sin_add_int_mul_pi ((n : ℝ) - m * Real.pi) m
  rw [sub_add_cancel] at h
  rw [h, mul_pow, ← sq_abs ((-1 : ℝ) ^ m), abs_zpow, abs_neg, abs_one, one_zpow, one_pow,
    one_mul]

lemma red2 (n m : ℤ) : Real.sin (n : ℝ) ^ 2 = Real.sin (m * Real.pi - (n : ℝ)) ^ 2 := by
  rw [red n m, ← neg_sub, Real.sin_neg, neg_sq]

lemma redc (n m : ℤ) :
    Real.sin (n : ℝ) ^ 2 = Real.cos ((n : ℝ) - m * Real.pi + Real.pi / 2) ^ 2 := by
  rw [red n m, Real.cos_add_pi_div_two, neg_sq]

lemma scale (k n : ℤ) (j : ℕ) (hn : n = k + 1 - j) (s : ℝ) :
    s / (2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1) = s * 2 ^ j := by
  have h : (2 : ℝ) ^ n = 2 ^ (k + 1) / 2 ^ j := by
    rw [hn, zpow_sub₀ two_ne_zero, zpow_natCast]
  rw [h]
  have : (2 : ℝ) ^ (k + 1) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

lemma mem (k n : ℤ) (j : ℕ) (hn : n = k + 1 - j) (s : ℝ) (h1 : 1 ≤ s * 2 ^ j)
    (h2 : s * 2 ^ j ≤ 2) :
    s / (2 : ℝ) ^ n ∈ Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k) := by
  have hs := scale k n j hn s
  have hp : (0 : ℝ) < 2 ^ (k + 1) := zpow_pos two_pos _
  have hpk : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := zpow_add_one₀ two_ne_zero k
  have hv : s / (2 : ℝ) ^ n = s * 2 ^ j / 2 ^ (k + 1) := by
    rw [← hs]; field_simp
  rw [hv]
  constructor
  · exact div_le_div_of_nonneg_right h1 hp.le
  · have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
    rw [div_le_div_iff₀ hp hk, hpk]
    nlinarith

end OMA420694

open OMA420694 in
theorem OMA.solution : type_of% @OMA.S_mo_420694.main := by
  intro H
  have hk := H 823116029
  have hpl := Real.pi_gt_d20
  have hpu := Real.pi_lt_d20
  set v : ℤ → ℝ := fun n => Real.sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n with hvdef
  -- j = 1, n = 823116029
  have w1 : (1.99 : ℝ) ≤ Real.sin ((823116029 : ℤ) : ℝ) ^ 2 * 2 ^ 1 ∧
      Real.sin ((823116029 : ℤ) : ℝ) ^ 2 * 2 ^ 1 ≤ 2 := by
    rw [redc 823116029 262005970]
    set y : ℝ := ((823116029 : ℤ) : ℝ) - ((262005970 : ℤ) : ℝ) * Real.pi + Real.pi / 2
      with hy
    have hya : (0.02212856725 : ℝ) ≤ y := by push_cast at hy; rw [hy]; linarith
    have hyb : y ≤ (0.02212856726 : ℝ) := by push_cast at hy; rw [hy]; linarith
    have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    have hy2 : y ^ 2 ≤ (0.02212856726 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hyb 2
    have hc0 : (0.99 : ℝ) ≤ Real.cos y := by nlinarith
    have hsq : (0.99 : ℝ) ^ 2 ≤ Real.cos y ^ 2 := pow_le_pow_left₀ (by norm_num) hc0 2
    have hsq1 : Real.cos y ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one y
    constructor <;> nlinarith
  -- j = 2, n = 823116028
  have w2 : (1 : ℝ) ≤ Real.sin ((823116028 : ℤ) : ℝ) ^ 2 * 2 ^ 2 ∧
      Real.sin ((823116028 : ℤ) : ℝ) ^ 2 * 2 ^ 2 ≤ 1.2496 := by
    rw [red 823116028 262005969]
    apply w_bounds _ 0.592924894045 0.592924894048 <;> push_cast <;> norm_num <;> linarith
  -- j = 3, n = 823116027
  have w3 : (1.253 : ℝ) ≤ Real.sin ((823116027 : ℤ) : ℝ) ^ 2 * 2 ^ 3 ∧
      Real.sin ((823116027 : ℤ) : ℝ) ^ 2 * 2 ^ 3 ≤ 1.255 := by
    rw [red2 823116027 262005969]
    apply w_bounds _ 0.407075105952 0.407075105955 <;> push_cast <;> norm_num <;> linarith
  -- j = 12, n = 823116018
  have w12 : (1.28 : ℝ) ≤ Real.sin ((823116018 : ℤ) : ℝ) ^ 2 * 2 ^ 12 ∧
      Real.sin ((823116018 : ℤ) : ℝ) ^ 2 * 2 ^ 12 ≤ 1.29 := by
    rw [red 823116018 262005966]
    apply w_bounds _ 0.0177028548143 0.0177028548171 <;> push_cast <;> norm_num <;> linarith
  -- j = 56, n = 823115974
  have w56 : (1.85 : ℝ) ≤ Real.sin ((823115974 : ℤ) : ℝ) ^ 2 * 2 ^ 56 ∧
      Real.sin ((823115974 : ℤ) : ℝ) ^ 2 * 2 ^ 56 ≤ 1.86 := by
    rw [red 823115974 262005952]
    apply w_bounds _ 0.0000000050715 0.0000000050742 <;> push_cast <;> norm_num <;> linarith
  -- scaled values
  have s1 := scale 823116029 823116029 1 (by norm_num) (Real.sin ((823116029 : ℤ) : ℝ) ^ 2)
  have s2 := scale 823116029 823116028 2 (by norm_num) (Real.sin ((823116028 : ℤ) : ℝ) ^ 2)
  have s3 := scale 823116029 823116027 3 (by norm_num) (Real.sin ((823116027 : ℤ) : ℝ) ^ 2)
  have s12 := scale 823116029 823116018 12 (by norm_num) (Real.sin ((823116018 : ℤ) : ℝ) ^ 2)
  have s56 := scale 823116029 823115974 56 (by norm_num) (Real.sin ((823115974 : ℤ) : ℝ) ^ 2)
  have m1 := mem 823116029 823116029 1 (by norm_num) _ (le_trans (by norm_num) w1.1) w1.2
  have m2 := mem 823116029 823116028 2 (by norm_num) _ w2.1 (le_trans w2.2 (by norm_num))
  have m3 := mem 823116029 823116027 3 (by norm_num) _ (le_trans (by norm_num) w3.1)
    (le_trans w3.2 (by norm_num))
  have m12 := mem 823116029 823116018 12 (by norm_num) _ (le_trans (by norm_num) w12.1)
    (le_trans w12.2 (by norm_num))
  have m56 := mem 823116029 823115974 56 (by norm_num) _ (le_trans (by norm_num) w56.1)
    (le_trans w56.2 (by norm_num))
  have hsub : ({v 823116029, v 823116028, v 823116027, v 823116018, v 823115974} : Set ℝ) ⊆
      Set.range v ∩ Set.Icc (1 / (2 : ℝ) ^ ((823116029 : ℤ) + 1))
        (1 / (2 : ℝ) ^ (823116029 : ℤ)) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, rfl⟩, m1⟩
    · exact ⟨⟨_, rfl⟩, m2⟩
    · exact ⟨⟨_, rfl⟩, m3⟩
    · exact ⟨⟨_, rfl⟩, m12⟩
    · exact ⟨⟨_, rfl⟩, m56⟩
  have d12 : v 823116029 ≠ v 823116028 := by
    intro h; simp only [hvdef] at h; rw [h] at s1; linarith [w1.1, w2.2]
  have d13 : v 823116029 ≠ v 823116027 := by
    intro h; simp only [hvdef] at h; rw [h] at s1; linarith [w1.1, w3.2]
  have d1a : v 823116029 ≠ v 823116018 := by
    intro h; simp only [hvdef] at h; rw [h] at s1; linarith [w1.1, w12.2]
  have d1b : v 823116029 ≠ v 823115974 := by
    intro h; simp only [hvdef] at h; rw [h] at s1; linarith [w1.1, w56.2]
  have d23 : v 823116028 ≠ v 823116027 := by
    intro h; simp only [hvdef] at h; rw [h] at s2; linarith [w2.2, w3.1]
  have d2a : v 823116028 ≠ v 823116018 := by
    intro h; simp only [hvdef] at h; rw [h] at s2; linarith [w2.2, w12.1]
  have d2b : v 823116028 ≠ v 823115974 := by
    intro h; simp only [hvdef] at h; rw [h] at s2; linarith [w2.2, w56.1]
  have d3a : v 823116027 ≠ v 823116018 := by
    intro h; simp only [hvdef] at h; rw [h] at s3; linarith [w3.2, w12.1]
  have d3b : v 823116027 ≠ v 823115974 := by
    intro h; simp only [hvdef] at h; rw [h] at s3; linarith [w3.2, w56.1]
  have dab : v 823116018 ≠ v 823115974 := by
    intro h; simp only [hvdef] at h; rw [h] at s12; linarith [w12.2, w56.1]
  have hcard : ({v 823116029, v 823116028, v 823116027, v 823116018, v 823115974} :
      Set ℝ).encard = 5 := by
    rw [Set.encard_insert_of_notMem (by simp [d12, d13, d1a, d1b]),
      Set.encard_insert_of_notMem (by simp [d23, d2a, d2b]),
      Set.encard_insert_of_notMem (by simp [d3a, d3b]),
      Set.encard_insert_of_notMem (by simp [dab]), Set.encard_singleton]
    norm_num
  have := Set.encard_le_encard hsub
  rw [hcard] at this
  exact absurd hk (not_lt.mpr this)
