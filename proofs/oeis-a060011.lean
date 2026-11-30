import OMAStatements.S_oeis_a060011
import Mathlib

open Polynomial Finset

namespace OMA.Sol060011

lemma sq_zero_pow {R : Type*} [CommRing R] (A D : R) (hD : D ^ 2 = 0) (m : ℕ) :
    (A + D) ^ (m + 1) = A ^ (m + 1) + (m + 1 : R) * A ^ m * D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    have : D * D = 0 := by rw [← sq]; exact hD
    push_cast
    linear_combination (↑m + 1) * A ^ m * this

lemma babbage (k : ℕ) : (((6 * k).choose (3 * k) : ℕ) : ZMod 9) = (((2 * k).choose k : ℕ) : ZMod 9) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : ((X + 1 : (ZMod 9)[X]) ^ (6 * k)).coeff (3 * k) = (((6 * k).choose (3 * k) : ℕ) : ZMod 9) :=
    coeff_X_add_one_pow _ _ _
  rw [← h1]
  have hD : (C (3 : ZMod 9) * (X ^ 2 + X)) ^ 2 = 0 := by
    rw [mul_pow, ← C_pow]
    have : (3 : ZMod 9) ^ 2 = 0 := by decide
    rw [this]; simp
  have h3 : (X + 1 : (ZMod 9)[X]) ^ 3 = expand (ZMod 9) 3 (X + 1) + C (3 : ZMod 9) * (X ^ 2 + X) := by
    simp only [map_add, expand_X, map_one]
    rw [show (C (3 : ZMod 9)) = (3 : (ZMod 9)[X]) from rfl]
    ring
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rw [show 6 * k = 3 * (2 * k) by ring, pow_mul, h3, hm, sq_zero_pow _ _ hD, ← map_pow, ← map_pow]
  rw [coeff_add, coeff_expand (by norm_num)]
  simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  rw [← hm, coeff_X_add_one_pow]
  have h0 : (((m : (ZMod 9)[X]) + 1) * expand (ZMod 9) 3 ((X + 1) ^ m) * (C 3 * (X ^ 2 + X))).coeff (3 * k) = 0 := by
    have e : (((m : (ZMod 9)[X]) + 1) * expand (ZMod 9) 3 ((X + 1) ^ m) * (C 3 * (X ^ 2 + X)))
        = C ((m + 1 : ZMod 9) * 3) * (expand (ZMod 9) 3 ((X + 1) ^ m) * X ^ 2 + expand (ZMod 9) 3 ((X + 1) ^ m) * X ^ 1) := by
      simp only [map_mul, map_add, map_natCast, map_one, pow_one]; ring
    rw [e, coeff_C_mul, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow', coeff_expand (by norm_num),
      coeff_expand (by norm_num)]
    have a1 : ¬ (3 ∣ 3 * k - 2) := by omega
    have a2 : ¬ (3 ∣ 3 * k - 1) := by omega
    simp [a1, a2]
  rw [h0, add_zero]

lemma cb_rec (k : ℕ) : Nat.centralBinom (k + 1) + 2 * catalan k = 4 * Nat.centralBinom k := by
  have h1 := Nat.succ_mul_centralBinom_succ k
  have h2 := succ_mul_catalan_eq_centralBinom k
  have : (k + 1) * (Nat.centralBinom (k + 1) + 2 * catalan k) = (k + 1) * (4 * Nat.centralBinom k) := by
    rw [mul_add, h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma zsum (k : ℕ) : (1 : ZMod 9) - ∑ j ∈ range k, 2 * (catalan j : ZMod 9) * 7 ^ (j + 1)
    = ((Nat.centralBinom k : ℕ) : ZMod 9) * 7 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub, ih]
    have h := congrArg (fun z : ℕ => (z : ZMod 9)) (cb_rec k)
    push_cast at h
    have h28 : (28 : ZMod 9) = 1 := by decide
    have : ((Nat.centralBinom (k + 1) : ℕ) : ZMod 9) = 4 * (Nat.centralBinom k : ZMod 9) - 2 * catalan k := by
      linear_combination h
    rw [this]
    linear_combination -(Nat.centralBinom k : ZMod 9) * 7 ^ k * h28

lemma pow7 (k : ℕ) : (7 : ZMod 9) ^ k = 1 + 6 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]; push_cast
    have : (36 : ZMod 9) = 0 := by decide
    have h2 : (42 : ZMod 9) = 6 := by decide
    linear_combination (k : ZMod 9) * this + 0 * h2

lemma cat_part (k : ℕ) : OMA.S_oeis_a060011.blockDigit k = OMA.S_oeis_a060011.digitalRoot (catalan (3 * k)) := by
  unfold OMA.S_oeis_a060011.blockDigit OMA.S_oeis_a060011.digitalRoot
  have hpos1 : 0 < (2 * k).choose k * 7 ^ k := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hpos2 : 0 < catalan (3 * k) := Nat.pos_of_ne_zero (fun h => by
    have h2 := succ_mul_catalan_eq_centralBinom (3 * k)
    rw [h, mul_zero] at h2
    exact (Nat.centralBinom_ne_zero _) h2.symm)
  have key : ((catalan (3 * k) : ℕ) : ZMod 9) = (((2 * k).choose k * 7 ^ k : ℕ) : ZMod 9) := by
    have h2 := succ_mul_catalan_eq_centralBinom (3 * k)
    rw [Nat.centralBinom_eq_two_mul_choose] at h2
    have h3 := congrArg (fun z : ℕ => (z : ZMod 9)) h2
    rw [show 2 * (3 * k) = 6 * k by ring, babbage] at h3
    push_cast at h3 ⊢
    rw [pow7]
    have h9 : (9 : ZMod 9) = 0 := by decide
    have h18 : (18 : ZMod 9) = 0 := by decide
    linear_combination (1 + 6 * (k : ZMod 9)) * h3 - (catalan (3 * k) : ZMod 9) * ((k : ZMod 9) * h9 + (k : ZMod 9) ^ 2 * h18)
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [if_neg (by omega), if_neg (by omega)]
  omega


noncomputable def aa (i : ℕ) : ℝ := 2 * catalan i / 4 ^ (i + 1)

noncomputable def SP (k : ℕ) : ℝ[X] := ∑ i ∈ range k, C (aa i) * X ^ (i + 1)

noncomputable def FP (k : ℕ) : ℝ[X] := X - C 2 * SP k + SP k * SP k

lemma cat_pos (n : ℕ) : 0 < catalan n := Nat.pos_of_ne_zero (fun h => by
  have h2 := succ_mul_catalan_eq_centralBinom n
  rw [h, mul_zero] at h2
  exact (Nat.centralBinom_ne_zero _) h2.symm)

lemma aa_nonneg (i : ℕ) : 0 ≤ aa i := by unfold aa; positivity

lemma coeff_SP (k m : ℕ) : (SP k).coeff m = if 1 ≤ m ∧ m ≤ k then aa (m - 1) else 0 := by
  simp only [SP, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (by omega)]; simp
    · intro hj; simp at hj; omega
  · apply sum_eq_zero; intro i hi; simp at hi; rw [if_neg (by omega)]; simp

lemma coeff_SP_nonneg (k m : ℕ) : 0 ≤ (SP k).coeff m := by
  rw [coeff_SP]; split_ifs
  · exact aa_nonneg _
  · exact le_refl _

lemma coeff_FP (k m : ℕ) : (FP k).coeff m = (if 1 = m then 1 else 0) - 2 * (SP k).coeff m +
    ∑ p ∈ antidiagonal m, (SP k).coeff p.1 * (SP k).coeff p.2 := by
  rw [FP, coeff_add, coeff_sub, coeff_C_mul, coeff_mul, coeff_X]

lemma coeff_FP_low (k m : ℕ) (hm : m ≤ k) : (FP k).coeff m = 0 := by
  rw [coeff_FP]
  rcases m with _ | _ | M
  · simp [coeff_SP]
  · simp [coeff_SP, Nat.antidiagonal_succ, hm, aa]
    norm_num
  · rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    simp only [coeff_SP]
    simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ k) by omega, if_false, mul_zero, zero_mul, zero_add]
    rw [if_neg (by omega), if_pos (by omega)]
    have : ∀ p ∈ antidiagonal M, (if 1 ≤ p.1 + 1 ∧ p.1 + 1 ≤ k then aa (p.1 + 1 - 1) else 0) *
        (if 1 ≤ p.2 + 1 ∧ p.2 + 1 ≤ k then aa (p.2 + 1 - 1) else 0) =
        4 / 4 ^ (M + 2) * ((catalan p.1 : ℝ) * catalan p.2) := by
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [Nat.add_sub_cancel, aa]
      rw [div_mul_div_comm, show (4 : ℝ) ^ (p.1 + 1) * 4 ^ (p.2 + 1) = 4 ^ (M + 2) by
        rw [← pow_add]; congr 1; omega]
      ring
    rw [sum_congr rfl this, ← mul_sum]
    have hc := catalan_succ' M
    have hc' : ((catalan (M + 1) : ℕ) : ℝ) = ∑ p ∈ antidiagonal M, (catalan p.1 : ℝ) * catalan p.2 := by
      rw [hc]; push_cast; rfl
    rw [← hc']
    simp only [show M + 1 + 1 - 1 = M + 1 by omega, aa, show M + 1 + 1 = M + 2 by omega]
    ring

lemma coeff_FP_high (k m : ℕ) (hm : 2 * k + 1 < m) : (FP k).coeff m = 0 := by
  rw [coeff_FP, if_neg (by omega), coeff_SP, if_neg (by omega)]
  simp only [mul_zero, sub_zero, zero_add]
  apply sum_eq_zero
  intro p hp
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_SP, coeff_SP]
  by_cases h1 : p.1 ≤ k
  · rw [if_neg (show ¬ (1 ≤ p.2 ∧ p.2 ≤ k) by omega)]; simp
  · rw [if_neg (show ¬ (1 ≤ p.1 ∧ p.1 ≤ k) by omega)]; simp

lemma coeff_FP_nonneg (k m : ℕ) (hm : k < m) : 0 ≤ (FP k).coeff m := by
  rw [coeff_FP, coeff_SP, if_neg (show ¬ (1 ≤ m ∧ m ≤ k) by omega)]
  have : (if 1 = m then (1 : ℝ) else 0) ≥ 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ ∑ p ∈ antidiagonal m, (SP k).coeff p.1 * (SP k).coeff p.2 :=
    sum_nonneg fun p _ => mul_nonneg (coeff_SP_nonneg _ _) (coeff_SP_nonneg _ _)
  linarith

lemma coeff_FP_nonneg' (k m : ℕ) : 0 ≤ (FP k).coeff m := by
  by_cases h : m ≤ k
  · rw [coeff_FP_low k m h]
  · exact coeff_FP_nonneg k m (by omega)

lemma FP_natDegree (k : ℕ) : (FP k).natDegree < 2 * k + 2 := by
  apply Nat.lt_succ_of_le
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact coeff_FP_high k N (by exact_mod_cast hN)

noncomputable def Ck (k : ℕ) : ℝ := ∑ i ∈ range (2 * k + 2), (FP k).coeff i

noncomputable def S1 (k : ℕ) : ℝ := ∑ i ∈ range k, aa i

lemma FP_eval_le (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (FP k).eval x ≤ Ck k * x ^ (k + 1) := by
  rw [eval_eq_sum_range' (FP_natDegree k), Ck, sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : i ≤ k
  · rw [coeff_FP_low k i h]; simp
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (by omega)) (coeff_FP_nonneg' _ _)

lemma FP_eval_pos (k : ℕ) (x : ℝ) (h0 : 0 < x) : 0 < (FP k).eval x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [FP, SP]; exact h0
  rw [eval_eq_sum_range' (FP_natDegree k)]
  have hpos : 0 < (FP k).coeff (2 * k) := by
    rw [coeff_FP, if_neg (by omega), coeff_SP, if_neg (by omega)]
    have h3 : (SP k).coeff k * (SP k).coeff k ≤ ∑ p ∈ antidiagonal (2 * k), (SP k).coeff p.1 * (SP k).coeff p.2 := by
      apply single_le_sum (f := fun p : ℕ × ℕ => (SP k).coeff p.1 * (SP k).coeff p.2)
        (fun p _ => mul_nonneg (coeff_SP_nonneg _ _) (coeff_SP_nonneg _ _))
        (show (k, k) ∈ antidiagonal (2 * k) by rw [HasAntidiagonal.mem_antidiagonal]; ring)
    have h4 : 0 < (SP k).coeff k := by
      rw [coeff_SP, if_pos (by omega)]; unfold aa
      exact div_pos (mul_pos two_pos (Nat.cast_pos.mpr (cat_pos _))) (by positivity)
    nlinarith
  have := single_le_sum (f := fun i => (FP k).coeff i * x ^ i)
    (fun i _ => mul_nonneg (coeff_FP_nonneg' _ _) (pow_nonneg h0.le _)) (mem_range.2 (show 2 * k < 2 * k + 2 by omega))
  have : 0 < (FP k).coeff (2 * k) * x ^ (2 * k) := mul_pos hpos (pow_pos h0 _)
  linarith

lemma SP_eval (k : ℕ) (x : ℝ) : (SP k).eval x = ∑ i ∈ range k, aa i * x ^ (i + 1) := by
  simp [SP, eval_finset_sum]

lemma FP_eval (k : ℕ) (x : ℝ) : (FP k).eval x = x - 2 * (SP k).eval x + (SP k).eval x ^ 2 := by
  simp [FP]; ring

lemma SP_le (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (SP k).eval x ≤ S1 k * x := by
  rw [SP_eval, S1, sum_mul]
  apply sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (aa_nonneg i)
  calc x ^ (i + 1) ≤ x ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
    _ = x := pow_one x

lemma SP_nonneg (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) : 0 ≤ (SP k).eval x := by
  rw [SP_eval]; exact sum_nonneg fun i _ => mul_nonneg (aa_nonneg i) (pow_nonneg h0 _)

lemma nat_exp (k n r j : ℕ) (hj : j < k) (hr : 2 * k + 1 ≤ r) :
    10 ^ (k * n + r) = 4 ^ (j + 1) * 10 ^ (n * (j + 1)) * (25 ^ (j + 1) * 10 ^ ((k - (j + 1)) * n + (r - 2 * (j + 1)))) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 1 + t := ⟨k - (j + 1), by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, r = 2 * (j + 1) + u := ⟨r - 2 * (j + 1), by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have h : (4 : ℕ) ^ (j + 1) * 25 ^ (j + 1) = 10 ^ (2 * (j + 1)) := by
    rw [← mul_pow, pow_mul]; norm_num
  calc 10 ^ ((j + 1 + t) * n + (2 * (j + 1) + u))
      = 10 ^ (2 * (j + 1)) * 10 ^ (n * (j + 1)) * 10 ^ (t * n + u) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
    _ = _ := by rw [← h]; ring

lemma digit (k n r M : ℕ) (hr : 2 * k + 1 ≤ r) (hM : r + M ≤ n) (hC : 2 * Ck k < (10 : ℝ) ^ M)
    (hS : 2 * S1 k < (10 : ℝ) ^ M) :
    OMA.S_oeis_a060011.decimalDigit (OMA.S_oeis_a060011.bala n) (k * n + r) = OMA.S_oeis_a060011.blockDigit k := by
  unfold OMA.S_oeis_a060011.decimalDigit OMA.S_oeis_a060011.bala
  set x : ℝ := 1 / 10 ^ n with hxdef
  set D : ℝ := 10 ^ (k * n + r) with hD
  have h10n : (10 : ℝ) ^ M * 10 ^ r ≤ 10 ^ n := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hMpos : (0 : ℝ) < 10 ^ M := by positivity
  have hrpos : (0 : ℝ) < 10 ^ r := by positivity
  have hrge : (1 : ℝ) ≤ 10 ^ r := one_le_pow₀ (by norm_num)
  have hMge : (1 : ℝ) ≤ 10 ^ M := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by positivity
  have hxM : x * 10 ^ M ≤ 1 := by
    rw [hxdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
  have hx1 : x ≤ 1 := by nlinarith
  set S := (SP k).eval x with hSdef
  have hS0 : 0 ≤ S := SP_nonneg k x hx0.le
  have hS1 : S < 1 / 2 := by
    have := SP_le k x hx0.le hx1
    have hS1nn : 0 ≤ S1 k := sum_nonneg fun i _ => aa_nonneg i
    nlinarith
  set s := Real.sqrt (1 - x) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  set F := (FP k).eval x with hFdef
  have hF : F = x - 2 * S + S ^ 2 := FP_eval k x
  have hFpos : 0 < F := FP_eval_pos k x hx0
  have hFle : F ≤ Ck k * x ^ (k + 1) := FP_eval_le k x hx0.le hx1
  set P := 1 - S with hP
  have hPs : (P - s) * (P + s) = F := by nlinarith
  have hPs0 : 0 < P - s := by
    by_contra hc; push_neg at hc; nlinarith
  have hPs2 : P - s ≤ 2 * F := by nlinarith
  have hDx : D * x ^ (k + 1) * 10 ^ M ≤ 1 := by
    have e : (10 : ℝ) ^ (k * n + r) * 10 ^ (n * 1) = 10 ^ r * 10 ^ (n * (k + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have : D * x ^ (k + 1) = 10 ^ r * x := by
      rw [hD, hxdef, div_pow, one_pow, ← pow_mul, mul_one_div, mul_one_div,
        div_eq_div_iff (by positivity) (by positivity)]
      simp only [mul_one] at e
      linarith [e]
    rw [this, hxdef, show (10 : ℝ) ^ r * (1 / 10 ^ n) * 10 ^ M = (10 ^ M * 10 ^ r) / 10 ^ n by ring,
      div_le_one (by positivity)]
    exact h10n
  have hDpos : 0 < D := by positivity
  set ε := D * P - D * s with hε
  have hε0 : 0 < ε := by rw [hε, ← mul_sub]; positivity
  have hCk0 : 0 ≤ Ck k := sum_nonneg fun i _ => coeff_FP_nonneg' _ _
  have hε1 : ε < 1 := by
    have e1 : ε ≤ 2 * Ck k * (D * x ^ (k + 1)) := by
      rw [hε, ← mul_sub]
      calc D * (P - s) ≤ D * (2 * F) := mul_le_mul_of_nonneg_left hPs2 hDpos.le
        _ ≤ D * (2 * (Ck k * x ^ (k + 1))) := by gcongr
        _ = _ := by ring
    have e2 : 0 ≤ D * x ^ (k + 1) := by positivity
    nlinarith
  set Yz : ℤ := 10 ^ (k * n + r) - ∑ j ∈ range k, 2 * (catalan j : ℤ) * 25 ^ (j + 1) *
      10 ^ ((k - (j + 1)) * n + (r - 2 * (j + 1))) with hYz
  have hY : (Yz : ℝ) = D * P := by
    rw [hYz, hP, hSdef, SP_eval, mul_sub, mul_one, mul_sum]
    push_cast
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have hN : (10 : ℝ) ^ (k * n + r) = 4 ^ (j + 1) * 10 ^ (n * (j + 1)) *
        (25 ^ (j + 1) * 10 ^ ((k - (j + 1)) * n + (r - 2 * (j + 1)))) := by
      exact_mod_cast nat_exp k n r j hj hr
    rw [hD, hN, aa, hxdef, div_pow, one_pow, ← pow_mul]
    field_simp
  have hYpos : 0 < Yz := by
    have : (0 : ℝ) < Yz := by rw [hY]; apply mul_pos hDpos; linarith
    exact_mod_cast this
  have h10 : (10 : ℤ) ∣ Yz := by
    rw [hYz]
    apply dvd_sub (dvd_pow_self 10 (by omega))
    apply dvd_sum
    intro j hj
    rw [mem_range] at hj
    have : 0 < r - 2 * (j + 1) := by omega
    exact Dvd.dvd.mul_left (dvd_pow_self 10 (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le this (Nat.le_add_left _ _)))) _
  have h9 : (Yz : ZMod 9) = (((2 * k).choose k * 7 ^ k : ℕ) : ZMod 9) := by
    rw [hYz]
    push_cast
    have a10 : (10 : ZMod 9) = 1 := by decide
    have a25 : (25 : ZMod 9) = 7 := by decide
    simp only [a10, a25, one_pow, mul_one]
    rw [zsum k, Nat.centralBinom_eq_two_mul_choose]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, (Z : ℤ) = Yz := ⟨Yz.toNat, Int.toNat_of_nonneg hYpos.le⟩
  have hZ10 : Z % 10 = 0 := by omega
  have hZ9 : Z % 9 = ((2 * k).choose k * 7 ^ k) % 9 := by
    rw [← ZMod.natCast_eq_natCast_iff', ← h9, ← hZ]; push_cast; rfl
  have hZ1 : 1 ≤ Z := by omega
  have hZr : (Z : ℝ) = D * P := by rw [← hY, ← hZ]; push_cast; rfl
  have harg : (10 : ℝ) ^ (k * n + r) * (s / 9) = ((Z : ℝ) - ε) / 9 := by
    rw [hZr, hε, ← hD]; ring
  rw [harg]
  have hfl : ⌊((Z : ℝ) - ε) / 9⌋₊ = (Z - 1) / 9 := by
    have hdm := Nat.div_add_mod (Z - 1) 9
    have hu := Nat.mod_lt (Z - 1) (show 9 > 0 by norm_num)
    set m := (Z - 1) / 9
    set u := (Z - 1) % 9
    have hZc : (Z : ℝ) = 9 * m + u + 1 := by
      have : Z = 9 * m + u + 1 := by omega
      rw [this]; push_cast; ring
    have hu' : (u : ℝ) ≤ 8 := by exact_mod_cast (show u ≤ 8 by omega)
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [Nat.floor_eq_iff (by rw [hZc]; apply div_nonneg _ (by norm_num); linarith)]
    constructor
    · rw [le_div_iff₀ (by norm_num), hZc]; linarith
    · rw [div_lt_iff₀ (by norm_num), hZc]; linarith
  rw [hfl]
  unfold OMA.S_oeis_a060011.blockDigit OMA.S_oeis_a060011.digitalRoot
  have hpos1 : 0 < (2 * k).choose k * 7 ^ k := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  generalize (2 * k).choose k * 7 ^ k = a at hpos1 hZ9 ⊢
  rw [if_neg (by omega)]
  have hda : (a - 1) % 9 + 1 = if a % 9 = 0 then 9 else a % 9 := by split_ifs <;> omega
  rw [hda]
  have ht : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, Z = 90 * w + 10 * (a % 9) := ⟨Z / 90, by omega⟩
  generalize a % 9 = t at ht hw ⊢
  subst hw
  interval_cases t <;> simp only [Nat.reduceEqDiff, if_true, if_false, mul_zero, add_zero] <;> omega

end OMA.Sol060011

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main := by
  intro k
  refine ⟨?_, OMA.Sol060011.cat_part k⟩
  intro q hq
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * OMA.Sol060011.Ck k + 2 * OMA.Sol060011.S1 k)
  refine ⟨q * (M + 2 * k + 1), fun n hn r h1 h2 => ?_⟩
  have hr : M + 2 * k + 1 ≤ r := by
    by_contra hc
    push_neg at hc
    have : q * r < q * (M + 2 * k + 1) := Nat.mul_lt_mul_of_pos_left hc (by omega)
    omega
  have hrn : r + M ≤ n := by
    have e1 : q * M ≤ q * (M + 2 * k + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : q * (r + M) ≤ q * n := by rw [Nat.mul_add]; omega
    exact Nat.le_of_mul_le_mul_left e2 (by omega)
  have hMpow : (M : ℝ) < 10 ^ M := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 10)
  have hC0 : 0 ≤ OMA.Sol060011.Ck k := Finset.sum_nonneg fun i _ => OMA.Sol060011.coeff_FP_nonneg' _ _
  have hS0 : 0 ≤ OMA.Sol060011.S1 k := Finset.sum_nonneg fun i _ => OMA.Sol060011.aa_nonneg i
  exact OMA.Sol060011.digit k n r M (by omega) hrn (by linarith) (by linarith)
