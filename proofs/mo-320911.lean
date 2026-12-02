import OMAStatements.S_mo_320911
import Mathlib

namespace OMAZyg

noncomputable def g (x : ℝ) : ℝ := x * Real.log x

noncomputable def psi (a : ℝ) : ℝ :=
  (1 + a) * Real.log (1 + a) + (1 - a) * Real.log (1 - a)

noncomputable def Uf (s t : ℝ) : ℝ := Real.exp (Real.exp t * Real.log s)

theorem g_cont : Continuous g := Real.continuous_mul_log

theorem psi_nonneg_bound (a : ℝ) (ha : 0 ≤ a) : |psi a| ≤ 4 * a := by
  unfold psi
  have h1 : 0 < 1 + a := by linarith
  have hl1 : Real.log (1 + a) ≤ a := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  have hl1' : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have up1 : (1 + a) * Real.log (1 + a) ≤ (1 + a) * a :=
    mul_le_mul_of_nonneg_left hl1 h1.le
  have lo1 : 0 ≤ (1 + a) * Real.log (1 + a) := mul_nonneg h1.le hl1'
  rcases lt_trichotomy a 1 with h | h | h
  · have h2 : 0 < 1 - a := by linarith
    have hl2 : Real.log (1 - a) ≤ -a := by
      have := Real.log_le_sub_one_of_pos h2
      linarith
    have up2 : (1 - a) * Real.log (1 - a) ≤ (1 - a) * (-a) :=
      mul_le_mul_of_nonneg_left hl2 h2.le
    have lo2 : -a ≤ (1 - a) * Real.log (1 - a) := by
      have h3 := Real.one_sub_inv_le_log_of_pos h2
      have h4 : (1 - a) * (1 - (1 - a)⁻¹) ≤ (1 - a) * Real.log (1 - a) :=
        mul_le_mul_of_nonneg_left h3 h2.le
      have h5 : (1 - a) * (1 - (1 - a)⁻¹) = -a := by
        rw [mul_sub, mul_inv_cancel₀ h2.ne']
        ring
      linarith
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · subst h
    have e : (1 : ℝ) - 1 = 0 := by norm_num
    rw [e, zero_mul, add_zero, abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have h3 : 0 < a - 1 := by linarith
    have e : Real.log (1 - a) = Real.log (a - 1) := by
      have := Real.log_neg_eq_log (a - 1)
      rw [← this]
      congr 1
      ring
    rw [e]
    have m1 : Real.log (a - 1) ≤ Real.log (1 + a) := Real.log_le_log h3 (by linarith)
    have d1 := Real.log_le_sub_one_of_pos (div_pos h1 h3)
    rw [Real.log_div h1.ne' h3.ne'] at d1
    have d2 : (a - 1) * (Real.log (1 + a) - Real.log (a - 1)) ≤ (a - 1) * ((1 + a) / (a - 1) - 1) :=
      mul_le_mul_of_nonneg_left d1 h3.le
    have d3 : (a - 1) * ((1 + a) / (a - 1) - 1) = 2 := by
      rw [mul_sub, mul_div_cancel₀ _ h3.ne']
      ring
    have d4 : 0 ≤ (a - 1) * (Real.log (1 + a) - Real.log (a - 1)) :=
      mul_nonneg h3.le (by linarith)
    have d5 : (1 + a) * Real.log (1 + a) + (1 - a) * Real.log (a - 1)
        = (a - 1) * (Real.log (1 + a) - Real.log (a - 1)) + 2 * Real.log (1 + a) := by ring
    rw [d5, abs_le]
    constructor
    · linarith
    · linarith

theorem psi_even (a : ℝ) : psi (-a) = psi a := by
  unfold psi
  rw [show (1 : ℝ) + -a = 1 - a by ring, show (1 : ℝ) - -a = 1 + a by ring]
  ring

theorem psi_bound (a : ℝ) : |psi a| ≤ 4 * |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    exact psi_nonneg_bound a h
  · rw [abs_of_nonpos h, ← psi_even]
    exact psi_nonneg_bound (-a) (by linarith)

theorem g_scale (x b : ℝ) (hx : x ≠ 0) :
    g (x * b) = x * b * Real.log x + x * (b * Real.log b) := by
  unfold g
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [Real.log_mul hx hb]
    ring

theorem g_bound (x h : ℝ) : |g (x + h) + g (x - h) - 2 * g x| ≤ 4 * |h| := by
  by_cases hx : x = 0
  · subst hx
    have e : g (0 + h) + g (0 - h) - 2 * g 0 = 0 := by
      unfold g
      simp [Real.log_neg_eq_log]
    rw [e, abs_zero]
    positivity
  · have e1 : x + h = x * (1 + h / x) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hx]
    have e2 : x - h = x * (1 - h / x) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hx]
    have e3 : g (x + h) + g (x - h) - 2 * g x = x * psi (h / x) := by
      rw [e1, e2, g_scale x _ hx, g_scale x _ hx]
      unfold g psi
      ring
    rw [e3, abs_mul]
    have hb := psi_bound (h / x)
    have hxp : 0 < |x| := abs_pos.2 hx
    have e4 : |x| * (4 * |h / x|) = 4 * |h| := by
      rw [abs_div, mul_left_comm, mul_div_cancel₀ _ hxp.ne']
    rw [← e4]
    exact mul_le_mul_of_nonneg_left hb hxp.le

theorem flow_eq (u : ℝ → ℝ) (ε s : ℝ) (hs : 0 < s) (hε : 0 < ε)
    (hu : ∀ t, |t| < ε → HasDerivAt u (g (u t)) t) (h0 : u 0 = s) :
    ∀ t, |t| < ε → u t = Uf s t := by
  have hmem : ∀ t, t ∈ Set.Ioo (-ε) ε ↔ |t| < ε := fun t => by
    rw [Set.mem_Ioo, abs_lt]
  have hUc : Continuous (Uf s) := by
    unfold Uf
    fun_prop
  have hA : IsOpen {t | t ∈ Set.Ioo (-ε) ε ∧ u t = Uf s t} := by
    rw [isOpen_iff_mem_nhds]
    rintro t0 ⟨ht0, he0⟩
    have hc : ContinuousAt u t0 := (hu t0 ((hmem t0).1 ht0)).continuousAt
    have hpos : 0 < u t0 := by
      rw [he0]
      exact Real.exp_pos _
    have ev1 : ∀ᶠ t in nhds t0, 0 < u t := hc.eventually (lt_mem_nhds hpos)
    have ev2 : ∀ᶠ t in nhds t0, t ∈ Set.Ioo (-ε) ε := Ioo_mem_nhds ht0.1 ht0.2
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t0 hr) ?_
    intro t ht
    refine ⟨(hball t ht).2, ?_⟩
    have hder : ∀ τ ∈ Metric.ball t0 r,
        HasDerivWithinAt (fun τ => Real.exp (-τ) * Real.log (u τ)) 0 (Metric.ball t0 r) τ := by
      intro τ hτ
      have hp := (hball τ hτ).1
      have hne : u τ ≠ 0 := hp.ne'
      have hd := hu τ ((hmem τ).1 (hball τ hτ).2)
      have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (Real.exp (-τ) * (-1)) τ :=
        (hasDerivAt_neg τ).exp
      have h2 : HasDerivAt (fun τ => Real.log (u τ)) (g (u τ) / u τ) τ := hd.log hne
      have h3 := (h1.mul h2).hasDerivWithinAt (s := Metric.ball t0 r)
      have h4 : Real.exp (-τ) * (-1) * Real.log (u τ) + Real.exp (-τ) * (g (u τ) / u τ) = 0 := by
        have h5 : g (u τ) / u τ = Real.log (u τ) := by
          unfold g
          exact mul_div_cancel_left₀ _ hne
        rw [h5]
        ring
      rw [h4] at h3
      exact h3
    have hconst := (convex_ball t0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hder (fun τ _ => by simp) (Metric.mem_ball_self hr) ht
    rw [zero_mul] at hconst
    have h5 : Real.exp (-t) * Real.log (u t) = Real.exp (-t0) * Real.log (u t0) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 hconst)
    have hl0 : Real.log (u t0) = Real.exp t0 * Real.log s := by
      rw [he0]
      exact Real.log_exp _
    have e1 : Real.exp t0 * Real.exp (-t0) = 1 := by
      rw [← Real.exp_add]
      simp
    have e2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hl : Real.log (u t) = Real.exp t * Real.log s := by
      calc Real.log (u t) = (Real.exp t * Real.exp (-t)) * Real.log (u t) := by rw [e2, one_mul]
        _ = Real.exp t * (Real.exp (-t) * Real.log (u t)) := by ring
        _ = Real.exp t * (Real.exp (-t0) * (Real.exp t0 * Real.log s)) := by rw [h5, hl0]
        _ = Real.exp t * ((Real.exp t0 * Real.exp (-t0)) * Real.log s) := by ring
        _ = Real.exp t * Real.log s := by rw [e1, one_mul]
    show u t = Uf s t
    unfold Uf
    rw [← hl, Real.exp_log (hball t ht).1]
  have hB : IsOpen {t | t ∈ Set.Ioo (-ε) ε ∧ u t ≠ Uf s t} := by
    rw [isOpen_iff_mem_nhds]
    rintro t0 ⟨ht0, hne0⟩
    have hc : ContinuousAt u t0 := (hu t0 ((hmem t0).1 ht0)).continuousAt
    have hc2 : ContinuousAt (fun t => u t - Uf s t) t0 := hc.sub hUc.continuousAt
    have ev1 : ∀ᶠ t in nhds t0, u t - Uf s t ≠ 0 := hc2.eventually_ne (sub_ne_zero.2 hne0)
    have ev2 : ∀ᶠ t in nhds t0, t ∈ Set.Ioo (-ε) ε := Ioo_mem_nhds ht0.1 ht0.2
    filter_upwards [ev1, ev2] with t k1 k2
    exact ⟨k2, sub_ne_zero.1 k1⟩
  have hdisj : Disjoint {t | t ∈ Set.Ioo (-ε) ε ∧ u t = Uf s t}
      {t | t ∈ Set.Ioo (-ε) ε ∧ u t ≠ Uf s t} := by
    rw [Set.disjoint_left]
    rintro t ⟨_, k1⟩ ⟨_, k2⟩
    exact k2 k1
  have hsub : Set.Ioo (-ε) ε ⊆ {t | t ∈ Set.Ioo (-ε) ε ∧ u t = Uf s t} ∪
      {t | t ∈ Set.Ioo (-ε) ε ∧ u t ≠ Uf s t} := by
    intro t ht
    by_cases h : u t = Uf s t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hz : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hU0 : u 0 = Uf s 0 := by
    rw [h0]
    unfold Uf
    rw [Real.exp_zero, one_mul, Real.exp_log hs]
  have hne : (Set.Ioo (-ε) ε ∩ {t | t ∈ Set.Ioo (-ε) ε ∧ u t = Uf s t}).Nonempty :=
    ⟨0, hz, hz, hU0⟩
  have hfin := isPreconnected_Ioo.subset_left_of_subset_union hA hB hdisj hsub hne
  intro t ht
  exact (hfin ((hmem t).2 ht)).2

theorem mem_ball' (a b ε : ℝ) (ha : |a| < ε) (hb : |b| < ε) :
    ((a, b) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt ha hb

end OMAZyg

open OMAZyg in
theorem OMA.solution : type_of% @OMA.S_mo_320911.main := by
  refine ⟨fun p => g p.1, ⟨?_, 4, ?_⟩, ?_⟩
  · exact (g_cont.comp continuous_fst).continuousOn
  · intro x h _ _ _
    have k1 := g_bound x.1 h.1
    have k2 : |h.1| ≤ ‖h‖ := norm_fst_le h
    simp only [Prod.fst_add, Prod.fst_sub]
    linarith
  · rintro ε hε φ ⟨hflow, hinit⟩ ⟨_, C, hC⟩
    have hval : ∀ s, 0 < s → s < ε → ∀ t, |t| < ε → φ (t, s) = Uf s t := by
      intro s hs hsε
      have hsa : |s| < ε := by rw [abs_of_pos hs]; exact hsε
      refine flow_eq (fun t => φ (t, s)) ε s hs hε ?_ ?_
      · intro t ht
        exact hflow (t, s) (mem_ball' t s ε ht hsa)
      · exact hinit s (mem_ball' 0 s ε (by rw [abs_zero]; exact hε) hsa)
    have ht0 : |(-(ε / 2))| < ε := by
      rw [abs_neg, abs_of_pos (by linarith)]
      linarith
    have hβ0 : 0 < Real.exp (-(ε / 2)) := Real.exp_pos _
    have hβ1 : Real.exp (-(ε / 2)) < 1 := by
      have q := Real.exp_lt_exp.2 (show -(ε / 2) < 0 by linarith)
      rwa [Real.exp_zero] at q
    generalize hβ : Real.exp (-(ε / 2)) = β at hβ0 hβ1
    have hval' : ∀ s, 0 < s → s < ε → φ (-(ε / 2), s) = s ^ β := by
      intro s hs hsε
      rw [hval s hs hsε _ ht0, Real.rpow_def_of_pos hs, mul_comm]
      unfold Uf
      rw [hβ]
    have sc := (Real.strictConcaveOn_rpow hβ0 hβ1).2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by simp)
      (show (3 : ℝ) ∈ Set.Ici (0 : ℝ) by simp) (by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at sc
    have e0 : (1 / 2 : ℝ) * 1 + 1 / 2 * 3 = 2 := by norm_num
    rw [e0, Real.one_rpow] at sc
    have hc : 0 < 2 * (2 : ℝ) ^ β - 1 - (3 : ℝ) ^ β := by linarith
    generalize hcd : 2 * (2 : ℝ) ^ β - 1 - (3 : ℝ) ^ β = c at hc
    have hC' : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
    have hb1 : 0 < 1 - β := by linarith
    have p1 : 0 < max C 1 / (c * (1 - β)) := div_pos hC' (mul_pos hc hb1)
    have p2 : 0 < 3 / ε := div_pos (by norm_num) hε
    obtain ⟨M, hM1, hM2⟩ : ∃ M : ℝ, 3 / ε < M + 1 ∧ max C 1 / (c * (1 - β)) < M :=
      ⟨max C 1 / (c * (1 - β)) + 3 / ε + 1, by linarith, by linarith⟩
    have hM3 : max C 1 < M * (c * (1 - β)) := (div_lt_iff₀ (mul_pos hc hb1)).1 hM2
    have hh : 0 < Real.exp (-M) := Real.exp_pos _
    have E2 : Real.exp (-M) * Real.exp M = 1 := by
      rw [← Real.exp_add]
      simp
    have a1 : ε * (M + 1) ≤ ε * Real.exp M :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp M) hε.le
    have a2 : ε * (3 / ε) < ε * (M + 1) := mul_lt_mul_of_pos_left hM1 hε
    have a3 : ε * (3 / ε) = 3 := mul_div_cancel₀ _ hε.ne'
    have a4 : 3 * Real.exp (-M) < ε * Real.exp M * Real.exp (-M) :=
      mul_lt_mul_of_pos_right (by linarith) hh
    have hpow : Real.exp (-M) ^ β = Real.exp (-M * β) := (Real.exp_mul (-M) β).symm
    generalize hhd : Real.exp (-M) = h at hh a4 hpow E2
    have a5 : ε * Real.exp M * h = ε := by
      rw [mul_assoc, mul_comm (Real.exp M), E2, mul_one]
    have h3ε : 3 * h < ε := by linarith
    have ex1 : ((-(ε / 2), 2 * h) : ℝ × ℝ) + (0, h) = (-(ε / 2), 3 * h) :=
      Prod.ext (by show -(ε / 2) + 0 = -(ε / 2); ring) (by show 2 * h + h = 3 * h; ring)
    have ex2 : ((-(ε / 2), 2 * h) : ℝ × ℝ) - (0, h) = (-(ε / 2), h) :=
      Prod.ext (by show -(ε / 2) - 0 = -(ε / 2); ring) (by show 2 * h - h = h; ring)
    have en : ‖((0, h) : ℝ × ℝ)‖ = h := by
      rw [Prod.norm_def]
      show max ‖(0 : ℝ)‖ ‖h‖ = h
      rw [norm_zero, Real.norm_eq_abs, abs_of_pos hh]
      exact max_eq_right hh.le
    have m1 : ((-(ε / 2), 2 * h) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      mem_ball' _ _ ε ht0 (by rw [abs_of_pos (by linarith)]; linarith)
    have m2 : ((-(ε / 2), 3 * h) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      mem_ball' _ _ ε ht0 (by rw [abs_of_pos (by linarith)]; linarith)
    have m3 : ((-(ε / 2), h) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
      mem_ball' _ _ ε ht0 (by rw [abs_of_pos hh]; linarith)
    have key := hC (-(ε / 2), 2 * h) (0, h) m1 (by rw [ex1]; exact m2) (by rw [ex2]; exact m3)
    rw [ex1, ex2, en, hval' (3 * h) (by linarith) h3ε, hval' h hh (by linarith),
      hval' (2 * h) (by linarith) (by linarith),
      Real.mul_rpow (by norm_num) hh.le, Real.mul_rpow (by norm_num) hh.le] at key
    have key1 := (abs_le.1 key).1
    have hhβ : 0 < h ^ β := Real.rpow_pos_of_pos hh β
    have key2 : c * h ^ β ≤ max C 1 * h := by
      have q1 : C * h ≤ max C 1 * h := mul_le_mul_of_nonneg_right (le_max_left C 1) hh.le
      have q2 : c * h ^ β = 2 * ((2 : ℝ) ^ β * h ^ β) - h ^ β - (3 : ℝ) ^ β * h ^ β := by
        rw [← hcd]
        ring
      linarith
    rw [hpow] at key2
    have E1 : Real.exp (-M * β) * Real.exp M = Real.exp (M * (1 - β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have k3 : c * Real.exp (-M * β) * Real.exp M ≤ max C 1 * h * Real.exp M :=
      mul_le_mul_of_nonneg_right key2 (Real.exp_pos M).le
    have k4 : c * Real.exp (M * (1 - β)) ≤ max C 1 := by
      calc c * Real.exp (M * (1 - β)) = c * Real.exp (-M * β) * Real.exp M := by
            rw [mul_assoc, E1]
        _ ≤ max C 1 * h * Real.exp M := k3
        _ = max C 1 := by rw [mul_assoc, E2, mul_one]
    have k5 := Real.add_one_le_exp (M * (1 - β))
    have k6 : c * (M * (1 - β) + 1) ≤ c * Real.exp (M * (1 - β)) :=
      mul_le_mul_of_nonneg_left k5 hc.le
    nlinarith
