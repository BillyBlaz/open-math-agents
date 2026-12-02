import OMAStatements.S_mo_109906
import Mathlib

open Polynomial OMA.S_mo_109906

namespace Lag109906

theorem hmul' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x * g x) (f' * g x + f x * g') x := hf.mul hg

theorem hadd' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x + g x) (f' + g') x := hf.add hg

theorem hsub' {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => f x - g x) (f' - g') x := hf.sub hg

theorem hsq (t : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * t) t :=
  (hmul' (hasDerivAt_id' t) (hasDerivAt_id' t)).congr_deriv (by ring)

theorem mono_aux (F F' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 ≤ F' x) : F a ≤ F b := by
  have hm : MonotoneOn F (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]
      exact hpos x (Set.Ioo_subset_Icc_self hx)
  exact hm (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

theorem anti_aux (F F' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hneg : ∀ x ∈ Set.Icc a b, F' x ≤ 0) : F b ≤ F a := by
  have h := mono_aux (fun x => -F x) (fun x => -F' x) a b hab
    (fun x hx => (hd x hx).neg) (fun x hx => neg_nonneg.2 (hneg x hx))
  have h2 : -F a ≤ -F b := h
  linarith

theorem energy_deriv (c k : ℝ) (u u1 u2 : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u1 x) x) (hu1 : ∀ x, HasDerivAt u1 (u2 x) x)
    (ode : ∀ x, x * u2 x + (c - x) * u1 x + k * u x = 0) (x : ℝ) :
    HasDerivAt (fun x => x * (u1 x * u1 x) + k * (u x * u x))
      ((2 * x - 2 * c + 1) * (u1 x) ^ 2) x := by
  have h := hadd' (hmul' (hasDerivAt_id' x) (hmul' (hu1 x) (hu1 x)))
    ((hmul' (hu x) (hu x)).const_mul k)
  exact h.congr_deriv (by linear_combination (2 * u1 x) * ode x)

theorem H_mono (m : ℝ) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (a b : ℝ) (ha : 3 / 2 ≤ a) (hab : a ≤ b) :
    a * (y1 a * y1 a) + m * (y a * y a) ≤ b * (y1 b * y1 b) + m * (y b * y b) := by
  refine mono_aux (fun x => x * (y1 x * y1 x) + m * (y x * y x))
    (fun x => (2 * x - 2 * 2 + 1) * (y1 x) ^ 2) a b hab
    (fun x _ => energy_deriv 2 m y y1 y2 h0 h1 ode x) ?_
  intro x hx
  exact mul_nonneg (by linarith [hx.1]) (sq_nonneg _)

theorem F_anti (m : ℝ) (hm : 0 ≤ m) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ 2) :
    y1 c * y1 c + m * (y c * y c) / c ≤ y1 a * y1 a + m * (y a * y a) / a := by
  refine anti_aux (fun x => y1 x * y1 x + m * (y x * y x) / x)
    (fun x => (2 * x * (x - 2) * (y1 x) ^ 2 - m * (y x) ^ 2) / x ^ 2) a c hac ?_ ?_
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hxne : x ≠ 0 := hx0.ne'
    have hy2 : y2 x = ((x - 2) * y1 x - m * y x) / x := by
      rw [eq_div_iff hxne]
      linear_combination ode x
    have h := hadd' (hmul' (h1 x) (h1 x))
      (((hmul' (h0 x) (h0 x)).const_mul m).fun_div (hasDerivAt_id' x) hxne)
    refine h.congr_deriv ?_
    rw [hy2]
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hx2 : x ≤ 2 := le_trans hx.2 hc
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    nlinarith [mul_nonneg (mul_nonneg hx0.le (sub_nonneg.2 hx2)) (sq_nonneg (y1 x)),
      mul_nonneg hm (sq_nonneg (y x))]

theorem G_mono (m : ℝ) (hm : 1 ≤ m) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (a c : ℝ) (ha : 3 ≤ a) (hac : a ≤ c) :
    y1 a * y1 a + (((m + 1) * a - 3) * (y a * y a) - 2 * a * (y a * y1 a)) / (a * a) ≤
      y1 c * y1 c + (((m + 1) * c - 3) * (y c * y c) - 2 * c * (y c * y1 c)) / (c * c) := by
  refine mono_aux
    (fun x => y1 x * y1 x + (((m + 1) * x - 3) * (y x * y x) - 2 * x * (y x * y1 x)) / (x * x))
    (fun x => (2 * (x - 3) * x ^ 2 * (y1 x) ^ 2 + ((m - 1) * x + 6) * (y x) ^ 2) / x ^ 3)
    a c hac ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxne : x ≠ 0 := hx0.ne'
    have hy2 : y2 x = ((x - 2) * y1 x - m * y x) / x := by
      rw [eq_div_iff hxne]
      linear_combination ode x
    have hN := hsub'
      (hmul' (hsub' ((hasDerivAt_id' x).const_mul (m + 1)) (hasDerivAt_const x (3 : ℝ)))
        (hmul' (h0 x) (h0 x)))
      (hmul' ((hasDerivAt_id' x).const_mul 2) (hmul' (h0 x) (h1 x)))
    have h := hadd' (hmul' (h1 x) (h1 x))
      (hN.fun_div (hmul' (hasDerivAt_id' x) (hasDerivAt_id' x)) (mul_pos hx0 hx0).ne')
    refine h.congr_deriv ?_
    rw [hy2]
    field_simp
    ring
  · intro x hx
    have hx3 : 3 ≤ x := le_trans ha hx.1
    have hx0 : 0 < x := by linarith
    refine div_nonneg ?_ (by positivity)
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg x))
        (sq_nonneg _)
    · exact mul_nonneg (by nlinarith) (sq_nonneg _)

theorem psi_deriv (s t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / (6 * s) * (t * t * t) - t * t - 3 / (8 * s) * t⁻¹)
      (1 / (6 * s) * (3 * t ^ 2) - 2 * t + 3 / (8 * s) * (t ^ 2)⁻¹) t := by
  have h := hsub' (hsub' ((hmul' (hsq t) (hasDerivAt_id' t)).const_mul (1 / (6 * s))) (hsq t))
    ((hasDerivAt_inv ht).const_mul (3 / (8 * s)))
  exact h.congr_deriv (by ring)

theorem core_deriv (s : ℝ) (hs : 0 < s) (a b c e : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (2 * t * b t) t) (hb : ∀ t, HasDerivAt b (2 * t * c t) t)
    (ode : ∀ t, t ^ 2 * c t + (2 - t ^ 2) * b t + (s ^ 2 - 1) * a t = 0)
    (he : ∀ t, 0 < t → HasDerivAt e
      (e t * (1 / (6 * s) * (3 * t ^ 2) - 2 * t + 3 / (8 * s) * (t ^ 2)⁻¹)) t)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => t * e t *
        ((4 * (t * t) * b t + (3 - 2 * (t * t)) * a t) *
            (4 * (t * t) * b t + (3 - 2 * (t * t)) * a t) +
          16 * s ^ 2 * ((t * t) * (a t * a t))))
      (e t * ((4 * t ^ 4 + 3) *
        (4 * (t * t) * b t + (3 - 2 * (t * t)) * a t + 4 * s * t * a t) ^ 2 / (8 * s * t))) t := by
  have hsne : s ≠ 0 := hs.ne'
  have htne : t ≠ 0 := ht.ne'
  have hc : c t = ((t ^ 2 - 2) * b t - (s ^ 2 - 1) * a t) / t ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 htne)]
    linear_combination ode t
  have hA := hadd' (hmul' ((hsq t).const_mul 4) (hb t))
    (hmul' (((hsq t).const_mul 2).const_sub 3) (ha t))
  have hsa := (hmul' (hsq t) (hmul' (ha t) (ha t))).const_mul (16 * s ^ 2)
  have hB := hadd' (hmul' hA hA) hsa
  have hM := hmul' (hmul' (hasDerivAt_id' t) (he t ht)) hB
  refine hM.congr_deriv ?_
  rw [hc]
  field_simp
  ring

theorem core_mono (s : ℝ) (hs : 0 < s) (a b c e : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (2 * t * b t) t) (hb : ∀ t, HasDerivAt b (2 * t * c t) t)
    (ode : ∀ t, t ^ 2 * c t + (2 - t ^ 2) * b t + (s ^ 2 - 1) * a t = 0)
    (he : ∀ t, 0 < t → HasDerivAt e
      (e t * (1 / (6 * s) * (3 * t ^ 2) - 2 * t + 3 / (8 * s) * (t ^ 2)⁻¹)) t)
    (hepos : ∀ t, 0 < e t)
    (t1 t2 : ℝ) (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    t1 * e t1 *
        ((4 * (t1 * t1) * b t1 + (3 - 2 * (t1 * t1)) * a t1) *
            (4 * (t1 * t1) * b t1 + (3 - 2 * (t1 * t1)) * a t1) +
          16 * s ^ 2 * ((t1 * t1) * (a t1 * a t1))) ≤
      t2 * e t2 *
        ((4 * (t2 * t2) * b t2 + (3 - 2 * (t2 * t2)) * a t2) *
            (4 * (t2 * t2) * b t2 + (3 - 2 * (t2 * t2)) * a t2) +
          16 * s ^ 2 * ((t2 * t2) * (a t2 * a t2))) := by
  refine mono_aux (fun t => t * e t *
        ((4 * (t * t) * b t + (3 - 2 * (t * t)) * a t) *
            (4 * (t * t) * b t + (3 - 2 * (t * t)) * a t) +
          16 * s ^ 2 * ((t * t) * (a t * a t))))
    (fun t => e t * ((4 * t ^ 4 + 3) *
        (4 * (t * t) * b t + (3 - 2 * (t * t)) * a t + 4 * s * t * a t) ^ 2 / (8 * s * t)))
    t1 t2 h12
    (fun t ht => core_deriv s hs a b c e ha hb ode he t (lt_of_lt_of_le ht1 ht.1)) ?_
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le ht1 ht.1
  exact mul_nonneg (hepos t).le
    (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity))

theorem root_bound (m : ℝ) (hm : 1 ≤ m) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (hy0 : y 0 = m + 1) (xs : ℝ) (hxs1 : 3 / 2 ≤ xs) (hxs2 : xs ≤ 2)
    (r : ℝ) (hr : y r = 0) :
    (xs * (y1 xs * y1 xs) + m * (y xs * y xs)) / 9 ≤ y1 r * y1 r := by
  have hm0 : 0 ≤ m := by linarith
  have hY1 : 0 ≤ y1 xs * y1 xs := mul_self_nonneg _
  have hY : 0 ≤ m * (y xs * y xs) := mul_nonneg hm0 (mul_self_nonneg _)
  have hR : 0 ≤ y1 r * y1 r := mul_self_nonneg _
  rcases le_or_gt r 0 with hr0 | hr0
  · exfalso
    have h := anti_aux (fun x => x * (y1 x * y1 x) + m * (y x * y x))
      (fun x => (2 * x - 2 * 2 + 1) * (y1 x) ^ 2) r 0 hr0
      (fun x _ => energy_deriv 2 m y y1 y2 h0 h1 ode x)
      (fun x hx => by
        have hq : (0:ℝ) ≤ 3 - 2 * x := by linarith [hx.2]
        have hq2 := mul_nonneg hq (sq_nonneg (y1 x))
        nlinarith)
    have h' : 0 * (y1 0 * y1 0) + m * (y 0 * y 0) ≤ r * (y1 r * y1 r) + m * (y r * y r) := h
    rw [hr, hy0] at h'
    have hpos : 0 < m * ((m + 1) * (m + 1)) := by
      have : 0 < m := by linarith
      positivity
    nlinarith [mul_nonneg (neg_nonneg.2 hr0) hR]
  · rcases le_or_gt r xs with hrx | hrx
    · have h := F_anti m hm0 y y1 y2 h0 h1 ode r xs hr0 hrx hxs2
      rw [hr] at h
      have e0 : m * ((0:ℝ) * 0) / r = 0 := by simp
      rw [e0] at h
      have e : m * (y xs * y xs) / 2 ≤ m * (y xs * y xs) / xs :=
        div_le_div_of_nonneg_left hY (by linarith) hxs2
      nlinarith [mul_le_mul_of_nonneg_right hxs2 hY1]
    · rcases le_or_gt r 3 with hr3 | hr3
      · have h := H_mono m y y1 y2 h0 h1 ode xs r hxs1 hrx.le
        rw [hr] at h
        nlinarith [mul_le_mul_of_nonneg_right hr3 hR]
      · have hG := G_mono m hm y y1 y2 h0 h1 ode 3 r le_rfl hr3.le
        have hH := H_mono m y y1 y2 h0 h1 ode xs 3 hxs1 (by linarith)
        rw [hr] at hG
        have e0 : (((m + 1) * r - 3) * ((0:ℝ) * 0) - 2 * r * (0 * y1 r)) / (r * r) = 0 := by simp
        have e3 : (((m + 1) * 3 - 3) * (y 3 * y 3) - 2 * 3 * (y 3 * y1 3)) / (3 * 3)
            = m / 3 * (y 3 * y 3) - 2 / 3 * (y 3 * y1 3) := by ring
        rw [e0, e3] at hG
        nlinarith [mul_self_nonneg (y1 3 - y 3 / 2), mul_self_nonneg (y 3),
          mul_nonneg (sub_nonneg.2 hm) (mul_self_nonneg (y 3))]

theorem hs_bound (m : ℝ) (hm : 1 ≤ m) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (hnear : ∀ x, 0 ≤ x → x ≤ 5 / 2 → m + 1 - m * (m + 1) / 2 * x ≤ y x)
    (s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = m + 1) :
    4 * s ^ 3 * Real.exp (-1) ≤
      65 * ((5 / 4 * (5 / 4)) * (y1 (5 / 4 * (5 / 4)) * y1 (5 / 4 * (5 / 4))) +
        m * (y (5 / 4 * (5 / 4)) * y (5 / 4 * (5 / 4)))) := by
  have hs1 : 1 ≤ s := by nlinarith
  have hsne : s ≠ 0 := hs.ne'
  have ha : ∀ t : ℝ, HasDerivAt (fun t => y (t * t)) (2 * t * y1 (t * t)) t := fun t =>
    (HasDerivAt.comp (h := fun t : ℝ => t * t) t (h0 (t * t)) (hsq t)).congr_deriv (by ring)
  have hb : ∀ t : ℝ, HasDerivAt (fun t => y1 (t * t)) (2 * t * y2 (t * t)) t := fun t =>
    (HasDerivAt.comp (h := fun t : ℝ => t * t) t (h1 (t * t)) (hsq t)).congr_deriv (by ring)
  have hode : ∀ t : ℝ, t ^ 2 * y2 (t * t) + (2 - t ^ 2) * y1 (t * t) + (s ^ 2 - 1) * y (t * t) = 0 := by
    intro t
    have := ode (t * t)
    rw [hs2]
    linear_combination this
  have he : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun t : ℝ => Real.exp (1 / (6 * s) * (t * t * t) - t * t - 3 / (8 * s) * t⁻¹))
      (Real.exp (1 / (6 * s) * (t * t * t) - t * t - 3 / (8 * s) * t⁻¹) *
        (1 / (6 * s) * (3 * t ^ 2) - 2 * t + 3 / (8 * s) * (t ^ 2)⁻¹)) t := fun t ht =>
    (psi_deriv s t ht.ne').exp
  have h1s : 1 / s ≤ 5 / 4 := by
    have : 1 / s ≤ 1 := (div_le_one hs).2 hs1
    linarith
  have hM := core_mono s hs (fun t => y (t * t)) (fun t => y1 (t * t)) (fun t => y2 (t * t))
    (fun t : ℝ => Real.exp (1 / (6 * s) * (t * t * t) - t * t - 3 / (8 * s) * t⁻¹))
    ha hb hode he (fun t => Real.exp_pos _) (1 / s) (5 / 4) (by positivity) h1s
  have key1 : ∀ (E A Y : ℝ), Real.exp (-1) ≤ E → s ^ 4 / 4 ≤ Y * Y →
      4 * s ^ 3 * Real.exp (-1) ≤
        1 / s * E * (A * A + 16 * s ^ 2 * ((1 / s * (1 / s)) * (Y * Y))) := by
    intro E A Y hE hYY
    have e16 : 16 * s ^ 2 * ((1 / s * (1 / s)) * (Y * Y)) = 16 * (Y * Y) := by
      field_simp
    rw [e16]
    have e4 : 4 * s ^ 3 * Real.exp (-1) = 1 / s * Real.exp (-1) * (16 * (s ^ 4 / 4)) := by
      field_simp
      norm_num
    rw [e4]
    have hpos : 0 ≤ 1 / s := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE hpos)
      (by nlinarith [mul_self_nonneg A]) (by positivity)
      (mul_nonneg hpos (le_trans (Real.exp_pos _).le hE))
  have key2 : ∀ (E Z Y : ℝ), E ≤ 1 → 0 ≤ E →
      5 / 4 * E * ((4 * (5 / 4 * (5 / 4)) * Z + (3 - 2 * (5 / 4 * (5 / 4))) * Y) *
          (4 * (5 / 4 * (5 / 4)) * Z + (3 - 2 * (5 / 4 * (5 / 4))) * Y) +
        16 * s ^ 2 * ((5 / 4 * (5 / 4)) * (Y * Y))) ≤
      65 * ((5 / 4 * (5 / 4)) * (Z * Z) + m * (Y * Y)) := by
    intro E Z Y hE1 hE0
    rw [hs2]
    have hB : 0 ≤ (4 * (5 / 4 * (5 / 4)) * Z + (3 - 2 * (5 / 4 * (5 / 4))) * Y) *
          (4 * (5 / 4 * (5 / 4)) * Z + (3 - 2 * (5 / 4 * (5 / 4))) * Y) +
        16 * (m + 1) * ((5 / 4 * (5 / 4)) * (Y * Y)) :=
      add_nonneg (mul_self_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (mul_nonneg (by norm_num) (mul_self_nonneg Y)))
    have h1 := mul_le_mul_of_nonneg_right
      (show 5 / 4 * E ≤ 5 / 4 * 1 by linarith) hB
    nlinarith [mul_self_nonneg (Z + Y), mul_nonneg (sub_nonneg.2 hm) (mul_self_nonneg Y),
      mul_self_nonneg Z, mul_self_nonneg Y]
  have hx1 : 1 / s * (1 / s) = 1 / (m + 1) := by
    rw [← hs2]
    field_simp
  have hm1 : (0:ℝ) < m + 1 := by linarith
  have hY : s ^ 2 / 2 ≤ y (1 / s * (1 / s)) := by
    have hle : 1 / (m + 1) ≤ 1 := (div_le_one hm1).2 (by linarith)
    have := hnear (1 / s * (1 / s)) (by positivity) (by rw [hx1]; linarith)
    rw [hx1] at this ⊢
    have e : m * (m + 1) / 2 * (1 / (m + 1)) = m / 2 := by
      field_simp
    rw [e] at this
    rw [hs2]
    linarith
  have hYY : s ^ 4 / 4 ≤ y (1 / s * (1 / s)) * y (1 / s * (1 / s)) := by
    have hp : (0:ℝ) ≤ s ^ 2 / 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hY) (add_nonneg (le_trans hp hY) hp)]
  have hE1 : Real.exp (-1) ≤
      Real.exp (1 / (6 * s) * (1 / s * (1 / s) * (1 / s)) - 1 / s * (1 / s) -
        3 / (8 * s) * (1 / s)⁻¹) := by
    apply Real.exp_le_exp.2
    have e1 : 3 / (8 * s) * (1 / s)⁻¹ = 3 / 8 := by
      field_simp
    have e2 : 1 / s * (1 / s) ≤ 1 / 2 := by
      rw [hx1]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have e3 : 0 ≤ 1 / (6 * s) * (1 / s * (1 / s) * (1 / s)) := by positivity
    linarith
  have hE2 : Real.exp (1 / (6 * s) * (5 / 4 * (5 / 4) * (5 / 4)) - 5 / 4 * (5 / 4) -
        3 / (8 * s) * (5 / 4 : ℝ)⁻¹) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have a1 : 1 / (6 * s) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a2 : 0 ≤ 3 / (8 * s) := by positivity
    have a3 : (5 / 4 : ℝ)⁻¹ = 4 / 5 := by norm_num
    rw [a3]
    nlinarith
  exact le_trans (key1 _ _ _ hE1 hYY) (le_trans hM (key2 _ _ _ hE2 (Real.exp_pos _).le))

theorem K_pos : 0 < K := by
  unfold K
  positivity

theorem K_le : K ≤ Real.exp (-1) * (4 / 585) := by
  unfold K
  have h3 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have p3 := Real.exp_pos (-3)
  have p1 := Real.exp_pos (-1)
  rw [div_le_iff₀ (by norm_num)]
  have hab : Real.exp (-3) * Real.exp (-1) ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_right hab p1.le
  nlinarith

theorem abstract_main (m : ℝ) (hm : 1 ≤ m) (y y1 y2 : ℝ → ℝ)
    (h0 : ∀ x, HasDerivAt y (y1 x) x) (h1 : ∀ x, HasDerivAt y1 (y2 x) x)
    (ode : ∀ x, x * y2 x + (2 - x) * y1 x + m * y x = 0)
    (hy0 : y 0 = m + 1)
    (hnear : ∀ x, 0 ≤ x → x ≤ 5 / 2 → m + 1 - m * (m + 1) / 2 * x ≤ y x) :
    (∀ r : ℝ, y r = 0 → K * (m + 1) * Real.sqrt (m + 1) ≤ (y1 r) ^ 2) ∧
    (∀ a c : ℝ, 0 < a → a ≤ c → c ≤ 2 → y a = 0 → y c = 0 → |y1 c| ≤ |y1 a|) ∧
    (∀ a c : ℝ, 3 ≤ a → a ≤ c → y a = 0 → y c = 0 → |y1 a| ≤ |y1 c|) := by
  have hm0 : 0 ≤ m := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hs : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
    generalize Real.sqrt (m + 1) = s at hs hs2 ⊢
    have hH := hs_bound m hm y y1 y2 h0 h1 ode hnear s hs hs2
    have hR := root_bound m hm y y1 y2 h0 h1 ode hy0 (5 / 4 * (5 / 4)) (by norm_num)
      (by norm_num) r hr
    have hK := mul_le_mul_of_nonneg_right K_le (show (0:ℝ) ≤ s ^ 3 by positivity)
    have e1 : K * (m + 1) * s = K * s ^ 3 := by
      rw [← hs2]
      ring
    rw [e1, sq]
    nlinarith
  · intro a c ha hac hc hya hyc
    have h := F_anti m hm0 y y1 y2 h0 h1 ode a c ha hac hc
    rw [hya, hyc] at h
    have ea : m * ((0:ℝ) * 0) / a = 0 := by simp
    have ec : m * ((0:ℝ) * 0) / c = 0 := by simp
    rw [ea, ec] at h
    apply sq_le_sq.1
    nlinarith
  · intro a c ha hac hya hyc
    have h := G_mono m hm y y1 y2 h0 h1 ode a c ha hac
    rw [hya, hyc] at h
    have ea : (((m + 1) * a - 3) * ((0:ℝ) * 0) - 2 * a * (0 * y1 a)) / (a * a) = 0 := by simp
    have ec : (((m + 1) * c - 3) * ((0:ℝ) * 0) - 2 * c * (0 * y1 c)) / (c * c) = 0 := by simp
    rw [ea, ec] at h
    apply sq_le_sq.1
    nlinarith

theorem coeff_L (n k : ℕ) :
    (L n).coeff k = (-1 : ℝ) ^ k * ((n + 1).choose (k + 1)) / k.factorial := by
  unfold L
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  split_ifs with h
  · rfl
  · have h' : (n + 1).choose (k + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by simp at h; omega)
    simp [h']

theorem c_rec (n k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 2) * (L n).coeff (k + 1) + ((n : ℝ) - k) * (L n).coeff k = 0 := by
  rw [coeff_L, coeff_L]
  have h1 : (((n + 1).choose (k + 1 + 1) : ℕ) : ℝ) * ((k : ℝ) + 2) =
      (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((n : ℝ) - k) := by
    by_cases h : k ≤ n
    · have h3 := Nat.choose_succ_right_eq (n + 1) (k + 1)
      have h2 : n + 1 - (k + 1) = n - k := by omega
      rw [h2] at h3
      have h4 := congrArg (Nat.cast : ℕ → ℝ) h3
      push_cast [Nat.cast_sub h] at h4
      linarith
    · have e1 : (n + 1).choose (k + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e2 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [e1, e2]
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h1' : (((n + 1).choose (k + 1 + 1) : ℕ) : ℝ) =
      (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((n : ℝ) - k) / ((k : ℝ) + 2) := by
    rw [eq_div_iff hk2]
    exact h1
  have h3 : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * k.factorial := by
    push_cast [Nat.factorial_succ]
    ring
  have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [h1', h3, pow_succ]
  field_simp
  ring

theorem L_ode_poly (n : ℕ) :
    X * derivative (derivative (L n)) + (C 2 - X) * derivative (L n) + C (n : ℝ) * L n = 0 := by
  ext k
  cases k with
  | zero =>
    have h := c_rec n 0
    simp only [coeff_add, coeff_sub, sub_mul, coeff_C_mul, coeff_X_mul_zero, coeff_derivative,
      coeff_zero]
    push_cast at h ⊢
    linear_combination h
  | succ j =>
    have h := c_rec n (j + 1)
    simp only [coeff_add, coeff_sub, sub_mul, coeff_C_mul, coeff_X_mul, coeff_derivative,
      coeff_zero]
    push_cast at h ⊢
    linear_combination h

theorem L_ode (n : ℕ) (x : ℝ) :
    x * (derivative (derivative (L n))).eval x + (2 - x) * (derivative (L n)).eval x +
      (n : ℝ) * (L n).eval x = 0 := by
  have h := congrArg (eval x) (L_ode_poly n)
  simp at h
  linear_combination h

theorem L_ode2 (n : ℕ) (x : ℝ) :
    x * (derivative (derivative (derivative (L n)))).eval x +
      (3 - x) * (derivative (derivative (L n))).eval x +
      ((n : ℝ) - 1) * (derivative (L n)).eval x = 0 := by
  have h := congrArg (eval x) (congrArg derivative (L_ode_poly n))
  simp at h
  linear_combination h

theorem L_eval0 (n : ℕ) : (L n).eval 0 = (n : ℝ) + 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_L]
  simp

theorem L_deriv0 (n : ℕ) : (derivative (L n)).eval 0 = -((n : ℝ) * (n + 1) / 2) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_L]
  have h : (((n + 1).choose (0 + 1 + 1) : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    have h2 := Nat.cast_choose_two ℝ (n + 1)
    have h3 : (0 + 1 + 1 : ℕ) = 2 := rfl
    rw [h3, h2]
    push_cast
    ring
  rw [h]
  norm_num

theorem L1d (x : ℝ) : (derivative (L 1)).eval x = -1 := by
  simp [L, Finset.sum_range_succ]

theorem near0 (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 5 / 2) :
    (n : ℝ) + 1 - (n : ℝ) * ((n : ℝ) + 1) / 2 * x ≤ (L n).eval x := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (n : ℝ) * ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by
    rw [hBdef]
    positivity
  have hd0 : (derivative (L n)).eval 0 = -B := by
    rw [hBdef]
    exact L_deriv0 n
  have hder : ∀ z ∈ Set.Icc (0:ℝ) x, -B ≤ (derivative (L n)).eval z := by
    intro z hz
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [L1d, hBdef]
      norm_num
    · have hm : (1:ℝ) < n := by exact_mod_cast h
      have hanti := anti_aux
        (fun x => x * ((derivative (derivative (L n))).eval x *
            (derivative (derivative (L n))).eval x) +
          ((n : ℝ) - 1) * ((derivative (L n)).eval x * (derivative (L n)).eval x))
        (fun x => (2 * x - 2 * 3 + 1) * ((derivative (derivative (L n))).eval x) ^ 2) 0 z hz.1
        (fun w _ => energy_deriv 3 ((n : ℝ) - 1) (fun x => (derivative (L n)).eval x)
          (fun x => (derivative (derivative (L n))).eval x)
          (fun x => (derivative (derivative (derivative (L n)))).eval x)
          (fun x => (derivative (L n)).hasDerivAt x)
          (fun x => (derivative (derivative (L n))).hasDerivAt x) (L_ode2 n) w)
        (fun w hw => by
          have hq : (0:ℝ) ≤ 5 - 2 * w := by linarith [hw.2, hz.2]
          have hq2 := mul_nonneg hq (sq_nonneg ((derivative (derivative (L n))).eval w))
          nlinarith)
      have hanti' : z * ((derivative (derivative (L n))).eval z *
            (derivative (derivative (L n))).eval z) +
          ((n : ℝ) - 1) * ((derivative (L n)).eval z * (derivative (L n)).eval z) ≤
          0 * ((derivative (derivative (L n))).eval 0 *
            (derivative (derivative (L n))).eval 0) +
          ((n : ℝ) - 1) * ((derivative (L n)).eval 0 * (derivative (L n)).eval 0) := hanti
      rw [hd0] at hanti'
      by_contra hc
      push_neg at hc
      have h3 : B * B < (derivative (L n)).eval z * (derivative (L n)).eval z := by
        nlinarith
      have h4 := mul_pos (sub_pos.2 hm) (sub_pos.2 h3)
      have h5 : 0 ≤ z * ((derivative (derivative (L n))).eval z *
            (derivative (derivative (L n))).eval z) := mul_nonneg hz.1 (mul_self_nonneg _)
      nlinarith
  have hmono := mono_aux (fun z => (L n).eval z + B * z)
    (fun z => (derivative (L n)).eval z + B * 1) 0 x hx0
    (fun z _ => hadd' ((L n).hasDerivAt z) ((hasDerivAt_id' z).const_mul B))
    (fun z hz => by
      have := hder z hz
      linarith)
  have hmono' : (L n).eval 0 + B * 0 ≤ (L n).eval x + B * x := hmono
  rw [L_eval0] at hmono'
  rw [← hBdef]
  linarith

end Lag109906

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  refine ⟨Lag109906.K_pos, ?_⟩
  intro n hn
  exact Lag109906.abstract_main (n : ℝ) (by exact_mod_cast hn)
    (fun x => (L n).eval x) (fun x => (derivative (L n)).eval x)
    (fun x => (derivative (derivative (L n))).eval x)
    (fun x => (L n).hasDerivAt x) (fun x => (derivative (L n)).hasDerivAt x)
    (Lag109906.L_ode n) (Lag109906.L_eval0 n) (Lag109906.near0 n hn)
