import OMAStatements.S_oeis_a076635
import Mathlib

namespace OMA.A076635Aux

open OMA.S_oeis_a076635

lemma b_succ3 (n m : ℕ) : b n (m + 3) = |b n (m + 2)| - b n (m + 1) ^ 2 := by
  rw [b]
  · rfl
  · omega
  · omega

lemma b_le (A : ℕ) (hA : ∀ k, A < k → 0 < b 1 k) :
    ∀ j : ℕ, b 1 (A + 2 + j) ≤ b 1 (A + 2) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : b 1 (A + 2 + (j + 1)) = |b 1 (A + j + 2)| - b 1 (A + j + 1) ^ 2 := by
      rw [show A + 2 + (j + 1) = (A + j) + 3 by ring, b_succ3]
    have h2 : 0 < b 1 (A + j + 2) := hA _ (by omega)
    have h3 : b 1 (A + j + 2) = b 1 (A + 2 + j) := by
      rw [show A + j + 2 = A + 2 + j by ring]
    rw [h1, abs_of_pos h2, h3]
    nlinarith [sq_nonneg (b 1 (A + j + 1))]

end OMA.A076635Aux

open OMA.S_oeis_a076635 OMA.A076635Aux Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨⟨A, hA⟩, L, hL⟩ := h 1 one_pos
  set M := b 1 (A + 2) with hM
  have hbd : ∀ k : ℕ, A + 2 ≤ k → b 1 k ≤ M := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact b_le A hA j
  have hev : ∀ᶠ k : ℕ in atTop, L - 1 < (b 1 k - k) / Real.log k :=
    hL.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  set C : ℝ := |1 - L| + 1 with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |M| + 2 * C * |Real.log (2 * C)| + K + A + 2 + 2 * C)
  have hk0 : (0 : ℝ) ≤ |M| := abs_nonneg _
  have hk1 : (0 : ℝ) ≤ C * |Real.log (2 * C)| := by positivity
  have hkK : K ≤ k := by
    have : (K : ℝ) < k := by linarith
    exact_mod_cast this.le
  have hkA : A + 2 ≤ k := by
    have : ((A + 2 : ℕ) : ℝ) < k := by push_cast; linarith
    exact_mod_cast this.le
  have hkpos : (1 : ℝ) < k := by
    have : ((A + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkA
    push_cast at this; linarith
  have hlog : 0 < Real.log k := Real.log_pos hkpos
  have h1 := hK k hkK
  rw [lt_div_iff₀ hlog] at h1
  have h2 := hbd k hkA
  -- k < M + (1 - L) log k
  have h3 : (1 - L) * Real.log k ≤ C * Real.log k := by
    apply mul_le_mul_of_nonneg_right _ hlog.le
    rw [hC]; linarith [le_abs_self (1 - L)]
  -- log bound
  have hx : 0 < (k : ℝ) / (2 * C) := by positivity
  have h4 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (by positivity) (by positivity)] at h4
  have h5 : C * Real.log k ≤ C * Real.log (2 * C) + (k : ℝ) / 2 := by
    have : C * (Real.log k - Real.log (2 * C)) ≤ C * ((k : ℝ) / (2 * C) - 1) :=
      mul_le_mul_of_nonneg_left h4 hCpos.le
    have e : C * ((k : ℝ) / (2 * C) - 1) = (k : ℝ) / 2 - C := by
      field_simp
    nlinarith
  have h6 : C * Real.log (2 * C) ≤ C * |Real.log (2 * C)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hCpos.le
  have h7 : M ≤ |M| := le_abs_self _
  nlinarith
