import OMAStatements.S_mo_240046
import Mathlib

open OMA.S_mo_240046
open scoped ContDiff
open MeasureTheory Filter Topology
open scoped Convolution

namespace OMA.Sol240046

noncomputable def ee (i : Fin 3) : Fin 3 → ℝ := Pi.single i (1 : ℝ)

noncomputable def D (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ g x (ee i)

lemma pd_eq (i j : Fin 3) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) : pd i j u x = D i (fun y => u y j) x := by
  have h : HasFDerivAt (fun y => u y j)
      ((ContinuousLinearMap.proj j).comp (fderiv ℝ u x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp x hu.hasFDerivAt
  simp only [D, pd, h.fderiv, ee]
  rfl

lemma D_contDiff {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (D i g) :=
  (contDiff_infty_iff_fderiv.1 hg).2.clm_apply contDiff_const

lemma D_comm {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 3) (x : Fin 3 → ℝ) :
    D i (D j g) x = D j (D i g) x := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hg).2).1
  have key : ∀ a b, D a (D b g) x = fderiv ℝ (fderiv ℝ g) x (ee a) (ee b) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ g y (ee b)) x (ee a) = _
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _

lemma line_hasDerivAt {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hF : DifferentiableAt ℝ F x)
    (k : Fin 3) : HasDerivAt (fun t : ℝ => F (x + t • ee k)) (D k F x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • ee k) (ee k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (ee k)).const_add x
  have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0:ℝ) • ee k) := by simpa using hF.hasFDerivAt
  exact h2.comp_hasDerivAt (0:ℝ) h1

lemma D_of_line {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {k : Fin 3} {c : ℝ}
    (hF : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun t : ℝ => F (x + t • ee k)) c 0) : D k F x = c :=
  (line_hasDerivAt hF k).unique h

lemma line_const {F : (Fin 3 → ℝ) → ℝ} (k : Fin 3) (hF : Differentiable ℝ F)
    (hD : ∀ x, D k F x = 0) (x : Fin 3 → ℝ) (t : ℝ) : F (x + t • ee k) = F x := by
  have hφ : ∀ s, HasDerivAt (fun r : ℝ => F (x + r • ee k)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => x + r • ee k) (ee k) s := by
      simpa using ((hasDerivAt_id s).smul_const (ee k)).const_add x
    have := (hF (x + s • ee k)).hasFDerivAt.comp_hasDerivAt s h1
    have h2 := hD (x + s • ee k)
    simp only [D] at h2
    rw [h2] at this
    exact this
  have := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) t 0
  simpa using this

lemma D_sub {F G : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : D k (fun y => F y - G y) x = D k F x - D k G x := by
  show fderiv ℝ (F - G) x (ee k) = _
  rw [fderiv_sub hF hG]
  rfl

lemma D_neg {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3) :
    D k (fun y => - F y) x = - D k F x := by
  show fderiv ℝ (-F) x (ee k) = _
  rw [fderiv_neg]
  rfl

lemma uniq (k : Fin 3) (F G : (Fin 3 → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (hD : ∀ x, D k F x = D k G x) (R : ℝ)
    (h : ∀ x : Fin 3 → ℝ, x k < -R → F x = G x) : F = G := by
  have hd : Differentiable ℝ (fun y => F y - G y) := hF.sub hG
  have h0 : ∀ x, D k (fun y => F y - G y) x = 0 := by
    intro x; rw [D_sub k (hF x) (hG x), hD x, sub_self]
  funext x
  have := line_const k hd h0 x (-R - 1 - x k)
  have hk : (x + (-R - 1 - x k) • ee k) k < -R := by
    simp [ee] <;> linarith
  rw [h _ hk, sub_self] at this
  linarith

lemma D_eq_zero_of_eventually {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3)
    (h : F =ᶠ[𝓝 x] fun _ => (0:ℝ)) : D k F x = 0 := by
  simp only [D]
  rw [h.fderiv_eq]
  simp

lemma D_congr {F G : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (k : Fin 3)
    (h : F =ᶠ[𝓝 x] G) : D k F x = D k G x := by
  simp only [D]
  rw [h.fderiv_eq]

lemma contDiff_upd (k : Fin 3) :
    ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ => Function.update q.1 k q.2) := by
  rw [contDiff_pi]
  intro i
  by_cases h : i = k
  · subst h; simpa using contDiff_snd
  · simp only [Function.update_of_ne h]
    exact (contDiff_apply ℝ ℝ i).comp contDiff_fst

noncomputable def P (k : Fin 3) (R : ℝ) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∫ s in (-R)..(x k), g (Function.update x k s)

lemma conv_eq (q : ℝ → ℝ) (R : ℝ) (hR : ∀ s, R ≤ |s| → q s = 0) (y : ℝ) :
    ((Set.indicator (Set.Ici (0:ℝ)) (fun _ => (1:ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q) y
      = ∫ s in (-R)..y, q s := by
  rw [convolution_def]
  have h1 : ∀ t, (ContinuousLinearMap.lsmul ℝ ℝ) (Set.indicator (Set.Ici (0:ℝ)) (fun _ => (1:ℝ)) t)
      (q (y - t)) = Set.indicator (Set.Ioc (-R) y) q (y - t) := by
    intro t
    simp only [ContinuousLinearMap.lsmul_apply, Set.indicator, Set.mem_Ici, Set.mem_Ioc]
    by_cases ht : 0 ≤ t
    · by_cases h2 : -R < y - t
      · simp [ht, h2]
      · have : q (y - t) = 0 := hR _ (le_abs.2 (Or.inr (by linarith)))
        simp [ht, h2, this]
    · have : ¬ (y - t ≤ y) := by intro h; apply ht; linarith
      simp [ht, this]
  simp_rw [h1]
  rw [integral_sub_left_eq_self (fun s => Set.indicator (Set.Ioc (-R) y) q s) volume y,
    integral_indicator measurableSet_Ioc]
  by_cases hy : -R ≤ y
  · rw [intervalIntegral.integral_of_le hy]
  · have he : Set.Ioc (-R) y = ∅ := Set.Ioc_eq_empty (by linarith)
    rw [he, Measure.restrict_empty, integral_zero_measure]
    have : ∀ s ∈ Set.uIcc (-R) y, q s = 0 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      apply hR
      rw [le_abs]; right; rcases hs with h | h <;> linarith [h.1, h.2]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) this]
    simp

lemma upd_upd (x : Fin 3 → ℝ) (k : Fin 3) (s t : ℝ) :
    Function.update (Function.update x k t) k s = Function.update x k s :=
  Function.update_idem _ _ _

lemma P_contDiff {g : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {R : ℝ} (hg : ContDiff ℝ ∞ g)
    (hR : ∀ y : Fin 3 → ℝ, R ≤ |y k| → g y = 0) : ContDiff ℝ ∞ (P k R g) := by
  have heq : P k R g = fun x => ((Set.indicator (Set.Ici (0:ℝ)) (fun _ => (1:ℝ)))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s => g (Function.update x k s))) (x k) := by
    funext x
    rw [conv_eq _ R]
    · rfl
    · intro s hs; apply hR; simpa using hs
  rw [heq, ← contDiffOn_univ]
  refine contDiffOn_convolution_right_with_param_comp (k := Set.Icc (-R) R)
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_apply ℝ ℝ k).contDiffOn isOpen_univ
    isCompact_Icc ?_ ?_ ?_
  · intro p s _ hs
    apply hR
    simp only [Function.update_self]
    rw [Set.mem_Icc, not_and_or] at hs
    rw [le_abs]
    rcases hs with h | h
    · right; linarith
    · left; linarith
  · exact (locallyIntegrable_const (1:ℝ)).indicator measurableSet_Ici
  · exact (hg.comp (contDiff_upd k)).contDiffOn

lemma upd_line (x : Fin 3 → ℝ) (k : Fin 3) (s t : ℝ) :
    Function.update (x + t • ee k) k s = Function.update x k s := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [Function.update_of_ne h, ee, Pi.single_apply, h]

lemma P_D {g : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {R : ℝ} (hg : Continuous g)
    (hd : Differentiable ℝ (P k R g)) (x : Fin 3 → ℝ) : D k (P k R g) x = g x := by
  apply D_of_line (hd x)
  have hq : Continuous (fun s => g (Function.update x k s)) :=
    hg.comp ((contDiff_update (𝕜 := ℝ) ∞ x k).continuous)
  have h1 := (hq.integral_hasStrictDerivAt (-R) (x k + 0)).hasDerivAt.comp_const_add (x k) 0
  have h2 : (fun t : ℝ => P k R g (x + t • ee k)) =
      (fun t => ∫ s in (-R)..(x k + t), g (Function.update x k s)) := by
    funext t
    simp only [P, upd_line]
    congr 1
    simp [ee]
  rw [h2]
  simpa [Function.update_eq_self] using h1

lemma P_zero_below {g : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {R : ℝ}
    (hR : ∀ y : Fin 3 → ℝ, R ≤ |y k| → g y = 0) (x : Fin 3 → ℝ) (hx : x k ≤ -R) :
    P k R g x = 0 := by
  have : ∀ s ∈ Set.uIcc (-R) (x k), g (Function.update x k s) = 0 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    apply hR
    rw [Function.update_self, le_abs]; right; rcases hs with h | h <;> linarith [h.1, h.2]
  simp only [P]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) this]
  simp

lemma P_zero_of {g : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {R : ℝ} (x : Fin 3 → ℝ)
    (h : ∀ s, g (Function.update x k s) = 0) : P k R g x = 0 := by
  simp [P, h]

lemma P_above {g : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {R : ℝ} (hg : Continuous g)
    (hR : ∀ y : Fin 3 → ℝ, R ≤ |y k| → g y = 0) (x : Fin 3 → ℝ) (hx : R ≤ x k) :
    P k R g x = P k R g (Function.update x k R) := by
  have hq : Continuous (fun s => g (Function.update x k s)) :=
    hg.comp ((contDiff_update (𝕜 := ℝ) ∞ x k).continuous)
  simp only [P, upd_upd, Function.update_self]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
    (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  have : ∀ s ∈ Set.uIcc R (x k), g (Function.update x k s) = 0 := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    apply hR
    rw [Function.update_self, le_abs]; left; rcases hs with h | h <;> linarith [h.1, h.2]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) this]
  simp


lemma dif {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_fderiv.1 h).1

lemma D_zero_open {F : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)} (hS : IsOpen S)
    (hx : x ∈ S) (h : ∀ y ∈ S, F y = 0) (i : Fin 3) : D i F x = 0 :=
  D_eq_zero_of_eventually i (Filter.eventually_of_mem (hS.mem_nhds hx) h)

lemma D_congr_open {F G : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)} (hS : IsOpen S)
    (hx : x ∈ S) (h : ∀ y ∈ S, F y = G y) (i : Fin 3) : D i F x = D i G x :=
  D_congr i (Filter.eventually_of_mem (hS.mem_nhds hx) h)

lemma T_contDiff (k : Fin 3) (c : ℝ) :
    ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => Function.update y k c) :=
  (contDiff_upd k).comp (contDiff_id.prodMk contDiff_const)

lemma D_compT {g : (Fin 3 → ℝ) → ℝ} (hg : Differentiable ℝ g) (k : Fin 3) (c : ℝ) (i : Fin 3)
    (hi : i ≠ k) (x : Fin 3 → ℝ) :
    D i (fun y => g (Function.update y k c)) x = D i g (Function.update x k c) := by
  apply D_of_line (F := fun y => g (Function.update y k c)) ((hg.comp (dif (T_contDiff k c))) x)
  have : (fun t : ℝ => g (Function.update (x + t • ee i) k c)) =
      fun t => g (Function.update x k c + t • ee i) := by
    funext t; congr 1; funext j
    by_cases hj : j = k
    · subst hj; simp [ee, Pi.single_apply, hi.symm]
    · simp [Function.update_of_ne hj, ee]
  rw [this]
  exact line_hasDerivAt (hg _) i

lemma D_compT_self {g : (Fin 3 → ℝ) → ℝ} (hg : Differentiable ℝ g) (k : Fin 3) (c : ℝ)
    (x : Fin 3 → ℝ) : D k (fun y => g (Function.update y k c)) x = 0 := by
  apply D_of_line (F := fun y => g (Function.update y k c)) ((hg.comp (dif (T_contDiff k c))) x)
  simp only [upd_line]
  exact hasDerivAt_const _ _

lemma curl_mem (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ContDiff ℝ ∞ (fieldCurl v) ∧ HasCompactSupport (fieldCurl v) ∧
      ∀ x, pd 0 0 (fieldCurl v) x + pd 1 1 (fieldCurl v) x + pd 2 2 (fieldCurl v) x = 0 := by
  have hg : ∀ j, ContDiff ℝ ∞ (fun y => v y j) := fun j => contDiff_pi.1 hv j
  have hpd : ∀ i j, pd i j v = D i (fun y => v y j) :=
    fun i j => funext fun x => pd_eq i j v x (dif hv x)
  have hc : fieldCurl v = fun x => ![D 1 (fun y => v y 2) x - D 2 (fun y => v y 1) x,
      D 2 (fun y => v y 0) x - D 0 (fun y => v y 2) x,
      D 0 (fun y => v y 1) x - D 1 (fun y => v y 0) x] := by
    funext x; simp only [fieldCurl, hpd]
  have hsm : ContDiff ℝ ∞ (fieldCurl v) := by
    rw [hc, contDiff_pi]
    intro j
    fin_cases j
    · exact (D_contDiff (hg 2) 1).sub (D_contDiff (hg 1) 2)
    · exact (D_contDiff (hg 0) 2).sub (D_contDiff (hg 2) 0)
    · exact (D_contDiff (hg 1) 0).sub (D_contDiff (hg 0) 1)
  refine ⟨hsm, ?_, ?_⟩
  · refine (hvc.fderiv (𝕜 := ℝ)).mono ?_
    intro x hx h
    apply hx
    funext j
    fin_cases j <;> simp [fieldCurl, pd, h]
  · intro x
    have hc0 : (fun y => fieldCurl v y 0) =
        fun y => D 1 (fun y => v y 2) y - D 2 (fun y => v y 1) y := by rw [hc]; rfl
    have hc1 : (fun y => fieldCurl v y 1) =
        fun y => D 2 (fun y => v y 0) y - D 0 (fun y => v y 2) y := by rw [hc]; rfl
    have hc2 : (fun y => fieldCurl v y 2) =
        fun y => D 0 (fun y => v y 1) y - D 1 (fun y => v y 0) y := by rw [hc]; rfl
    rw [pd_eq 0 0 _ x (dif hsm x), pd_eq 1 1 _ x (dif hsm x), pd_eq 2 2 _ x (dif hsm x),
      hc0, hc1, hc2, D_sub _ (dif (D_contDiff (hg 2) 1) x) (dif (D_contDiff (hg 1) 2) x),
      D_sub _ (dif (D_contDiff (hg 0) 2) x) (dif (D_contDiff (hg 2) 0) x),
      D_sub _ (dif (D_contDiff (hg 1) 0) x) (dif (D_contDiff (hg 0) 1) x)]
    have e1 := D_comm (hg 2) 0 1 x
    have e2 := D_comm (hg 1) 0 2 x
    have e3 := D_comm (hg 0) 1 2 x
    linarith


lemma exists_pot (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0) :
    ∃ v, (ContDiff ℝ ∞ v ∧ HasCompactSupport v) ∧ fieldCurl v = u := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ y, r < ‖y‖ → u y = 0 := by
    obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine ⟨r, fun y hy => image_eq_zero_of_notMem_tsupport (fun h => ?_)⟩
    have := hr h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  set R : ℝ := |r| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hrR : r < R := by rw [hRdef]; linarith [le_abs_self r]
  have hu0 : ∀ y : Fin 3 → ℝ, ∀ i, R ≤ |y i| → u y = 0 := by
    intro y i hy; apply hr
    have : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
    linarith
  set g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j y => u y j with hgdef
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_pi.1 hu j
  have hgz : ∀ j y i, R ≤ |y i| → g j y = 0 := by intro j y i h; simp [hgdef, hu0 y i h]
  have hpd : ∀ i j x, pd i j u x = D i (g j) x := fun i j x => pd_eq i j u x (dif hu x)
  -- first potential
  set a := P 0 R (g 2) with ha
  set b := P 0 R (fun y => - g 1 y) with hb
  have ha_sm : ContDiff ℝ ∞ a := P_contDiff (hg 2) (fun y h => hgz 2 y 0 h)
  have hb_sm : ContDiff ℝ ∞ b :=
    P_contDiff (hg 1).neg (fun y h => by simp [hgz 1 y 0 h])
  have ha0 : ∀ x, D 0 a x = g 2 x := P_D (hg 2).continuous (dif ha_sm)
  have hb0 : ∀ x, D 0 b x = - g 1 x := P_D (hg 1).neg.continuous (dif hb_sm)
  have haz : ∀ x i, i ≠ 0 → R ≤ |x i| → a x = 0 := fun x i hi h =>
    P_zero_of x (fun s => hgz 2 _ i (by rwa [Function.update_of_ne hi]))
  have hbz : ∀ x i, i ≠ 0 → R ≤ |x i| → b x = 0 := fun x i hi h =>
    P_zero_of x (fun s => by
      have := hgz 1 (Function.update x 0 s) i (by rwa [Function.update_of_ne hi])
      simp [this])
  have hab : ∀ x : Fin 3 → ℝ, x 0 ≤ -R → a x = 0 ∧ b x = 0 := fun x hx =>
    ⟨P_zero_below (fun y h => hgz 2 y 0 h) x hx,
      P_zero_below (fun y h => by simp [hgz 1 y 0 h]) x hx⟩
  have hopen0 : IsOpen {y : Fin 3 → ℝ | y 0 < -R} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have hw : ∀ x, D 1 b x - D 2 a x = g 0 x := by
    have := uniq 0 (fun x => D 1 b x - D 2 a x) (g 0)
      ((dif (D_contDiff hb_sm 1)).sub (dif (D_contDiff ha_sm 2))) (dif (hg 0)) ?_ R ?_
    · intro x; exact congrFun this x
    · intro x
      rw [D_sub _ (dif (D_contDiff hb_sm 1) x) (dif (D_contDiff ha_sm 2) x),
        D_comm hb_sm 0 1, D_comm ha_sm 0 2]
      have e1 : D 0 b = fun y => - g 1 y := funext hb0
      have e2 : D 0 a = g 2 := funext ha0
      rw [e1, e2, D_neg]
      have := hdiv x
      rw [hpd, hpd, hpd] at this
      linarith
    · intro x hx
      have hxS : x ∈ {y : Fin 3 → ℝ | y 0 < -R} := hx
      rw [D_zero_open hopen0 hxS (fun y hy => (hab y (le_of_lt hy)).2) 1,
        D_zero_open hopen0 hxS (fun y hy => (hab y (le_of_lt hy)).1) 2,
        hgz 0 x 0 (le_abs.2 (Or.inr (by linarith)))]
      simp
  -- second potential
  set A : (Fin 3 → ℝ) → ℝ := fun y => a (Function.update y 0 R) with hA
  set B : (Fin 3 → ℝ) → ℝ := fun y => b (Function.update y 0 R) with hB
  have hA_sm : ContDiff ℝ ∞ A := ha_sm.comp (T_contDiff 0 R)
  have hB_sm : ContDiff ℝ ∞ B := hb_sm.comp (T_contDiff 0 R)
  have hAz : ∀ y : Fin 3 → ℝ, R ≤ |y 1| → A y = 0 := fun y h =>
    haz _ 1 (by decide) (by rwa [Function.update_of_ne (by decide : (1:Fin 3) ≠ 0)])
  set H := P 1 R A with hH
  have hH_sm : ContDiff ℝ ∞ H := P_contDiff hA_sm hAz
  have hH1 : ∀ x, D 1 H x = A x := P_D hA_sm.continuous (dif hH_sm)
  have hH0 : ∀ x, D 0 H x = 0 := by
    intro x
    apply D_of_line (dif hH_sm x)
    have hconst : (fun t : ℝ => H (x + t • ee 0)) = fun _ => H x := by
      funext t
      have e1 : (x + t • ee 0) 1 = x 1 := by simp [ee]
      have e2 : ∀ s, Function.update (Function.update (x + t • ee 0) 1 s) 0 R =
          Function.update (Function.update x 1 s) 0 R := by
        intro s; funext j; fin_cases j <;> simp [ee, Function.update_apply]
      simp only [hH, P, hA, e1, e2]
    rw [hconst]
    exact hasDerivAt_const _ _
  have hopen1 : IsOpen {y : Fin 3 → ℝ | y 1 < -R} :=
    isOpen_lt (continuous_apply 1) continuous_const
  have hH2 : ∀ x, D 2 H x = B x := by
    have := uniq 1 (D 2 H) B (dif (D_contDiff hH_sm 2)) (dif hB_sm) ?_ R ?_
    · intro x; exact congrFun this x
    · intro x
      rw [D_comm hH_sm 1 2, show D 1 H = A from funext hH1, hA, hB,
        D_compT (dif ha_sm) 0 R 2 (by decide), D_compT (dif hb_sm) 0 R 1 (by decide)]
      have := hw (Function.update x 0 R)
      rw [hgz 0 _ 0 (by simp [abs_of_pos hRpos])] at this
      linarith
    · intro x hx
      have hxS : x ∈ {y : Fin 3 → ℝ | y 1 < -R} := hx
      rw [D_zero_open hopen1 hxS (fun y hy => P_zero_below hAz y (le_of_lt hy)) 2]
      symm
      exact hbz _ 1 (by decide) (by
        rw [Function.update_of_ne (by decide : (1:Fin 3) ≠ 0)]
        exact le_abs.2 (Or.inr (by linarith)))
  have hHz2 : ∀ x : Fin 3 → ℝ, R ≤ |x 2| → H x = 0 := by
    intro x h
    apply P_zero_of x
    intro s
    apply haz _ 2 (by decide)
    rwa [Function.update_of_ne (by decide : (2:Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2:Fin 3) ≠ 1)]
  have hHabove : ∀ x : Fin 3 → ℝ, R ≤ x 1 → H x = 0 := by
    intro x hx
    rw [hH, P_above hA_sm.continuous hAz x hx, ← hH]
    set F : (Fin 3 → ℝ) → ℝ := fun y => H (Function.update y 1 R) with hF
    have hFd : Differentiable ℝ F := (dif hH_sm).comp (dif (T_contDiff 1 R))
    have hF2 : ∀ y, D 2 F y = 0 := by
      intro y
      rw [hF, D_compT (dif hH_sm) 1 R 2 (by decide), hH2, hB]
      apply hbz _ 1 (by decide)
      rw [Function.update_of_ne (by decide : (1:Fin 3) ≠ 0), Function.update_self,
        abs_of_pos hRpos]
    have := line_const 2 hFd hF2 x (R + 1 - x 2)
    change F x = 0
    rw [← this]
    simp only [hF]
    apply hHz2
    rw [Function.update_of_ne (by decide : (2:Fin 3) ≠ 1)]
    simp [ee]
    rw [abs_of_pos (by linarith)]
    linarith
  have hHbelow : ∀ x : Fin 3 → ℝ, x 1 ≤ -R → H x = 0 := fun x hx => P_zero_below hAz x hx
  -- cutoff
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + R) / (2 * R)) with hχ
  have hχ_sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχ0 : ∀ t, t ≤ -R → χ t = 0 := by
    intro t ht
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hχ1 : ∀ t, R ≤ t → χ t = 1 := by
    intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]
    linarith
  set Φ : (Fin 3 → ℝ) → ℝ := fun y => χ (y 0) * H y with hΦ
  have hΦ_sm : ContDiff ℝ ∞ Φ := (hχ_sm.comp (contDiff_apply ℝ ℝ 0)).mul hH_sm
  set v : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun x => ![-(D 0 Φ x), a x - D 1 Φ x, b x - D 2 Φ x] with hv
  have hv0 : (fun y => v y 0) = fun y => -(D 0 Φ y) := rfl
  have hv1 : (fun y => v y 1) = fun y => a y - D 1 Φ y := rfl
  have hv2 : (fun y => v y 2) = fun y => b y - D 2 Φ y := rfl
  have hv_sm : ContDiff ℝ ∞ v := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact (D_contDiff hΦ_sm 0).neg
    · exact ha_sm.sub (D_contDiff hΦ_sm 1)
    · exact hb_sm.sub (D_contDiff hΦ_sm 2)
  have dΦ : ∀ i x, DifferentiableAt ℝ (D i Φ) x := fun i x => dif (D_contDiff hΦ_sm i) x
  refine ⟨v, ⟨hv_sm, ?_⟩, ?_⟩
  · -- compact support
    have hzero : ∀ x (S : Set (Fin 3 → ℝ)), IsOpen S → x ∈ S →
        (∀ y ∈ S, a y = 0 ∧ b y = 0 ∧ Φ y = 0) → v x = 0 := by
      intro x S hS hx h
      have h0 := D_zero_open hS hx (fun y hy => (h y hy).2.2)
      obtain ⟨h1, h2, -⟩ := h x hx
      funext j
      fin_cases j <;> simp [hv, h0, h1, h2]
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have : ∃ i, R < |x i| := by
      by_contra hcon
      push_neg at hcon
      apply hx
      exact (pi_norm_le_iff_of_nonneg hRpos.le).2
        (fun i => by simpa [Real.norm_eq_abs] using hcon i)
    obtain ⟨i, hi⟩ := this
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rcases lt_abs.1 hi with h | h
      · -- x 0 > R
        have hS : IsOpen {y : Fin 3 → ℝ | R < y 0} :=
          isOpen_lt continuous_const (continuous_apply 0)
        have hxS : x ∈ {y : Fin 3 → ℝ | R < y 0} := h
        have hΦH : ∀ y ∈ {y : Fin 3 → ℝ | R < y 0}, Φ y = H y := by
          intro y hy; simp only [hΦ, hχ1 _ (le_of_lt hy), one_mul]
        have c := D_congr_open hS hxS hΦH
        have ea : a x = A x := by
          simp only [hA, ha]; exact P_above (hg 2).continuous (fun y h => hgz 2 y 0 h) x h.le
        have eb : b x = B x := by
          simp only [hB, hb]
          exact P_above (hg 1).neg.continuous (fun y h => by simp [hgz 1 y 0 h]) x h.le
        funext j
        fin_cases j
        · simp [hv, c, hH0]
        · simp [hv, c, hH1, ea]
        · simp [hv, c, hH2, eb]
      · -- x 0 < -R
        refine hzero x _ hopen0 (show x 0 < -R by linarith) ?_
        intro y hy
        have hy' : y 0 ≤ -R := le_of_lt hy
        exact ⟨(hab y hy').1, (hab y hy').2, by simp [hΦ, hχ0 _ hy']⟩
    · simp only [Fin.mk_one] at hi
      have hS : IsOpen {y : Fin 3 → ℝ | R < |y 1|} :=
        isOpen_lt continuous_const ((continuous_apply 1).abs)
      refine hzero x _ hS hi ?_
      intro y hy
      have hy' : R ≤ |y 1| := le_of_lt hy
      refine ⟨haz y 1 (by decide) hy', hbz y 1 (by decide) hy', ?_⟩
      have : H y = 0 := by
        rcases lt_abs.1 (show R < |y 1| from hy) with h | h
        · exact hHabove y h.le
        · exact hHbelow y (by linarith)
      simp [hΦ, this]
    · have hS : IsOpen {y : Fin 3 → ℝ | R < |y 2|} :=
        isOpen_lt continuous_const ((continuous_apply 2).abs)
      refine hzero x _ hS hi ?_
      intro y hy
      have hy' : R ≤ |y 2| := le_of_lt hy
      exact ⟨haz y 2 (by decide) hy', hbz y 2 (by decide) hy', by simp [hΦ, hHz2 y hy']⟩
  · -- curl
    funext x j
    have p12 : pd 1 2 v x = D 1 b x - D 1 (D 2 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv2, D_sub _ (dif hb_sm x) (dΦ 2 x)]
    have p21 : pd 2 1 v x = D 2 a x - D 2 (D 1 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv1, D_sub _ (dif ha_sm x) (dΦ 1 x)]
    have p20 : pd 2 0 v x = -D 2 (D 0 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv0, D_neg]
    have p02 : pd 0 2 v x = D 0 b x - D 0 (D 2 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv2, D_sub _ (dif hb_sm x) (dΦ 2 x)]
    have p01 : pd 0 1 v x = D 0 a x - D 0 (D 1 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv1, D_sub _ (dif ha_sm x) (dΦ 1 x)]
    have p10 : pd 1 0 v x = -D 1 (D 0 Φ) x := by
      rw [pd_eq _ _ _ _ (dif hv_sm x), hv0, D_neg]
    have s1 := D_comm hΦ_sm 1 2 x
    have s2 := D_comm hΦ_sm 2 0 x
    have s3 := D_comm hΦ_sm 0 1 x
    have w := hw x
    have w0 := hb0 x
    have w2 := ha0 x
    fin_cases j
    · show pd 1 2 v x - pd 2 1 v x = u x 0
      rw [p12, p21]; simp only [hgdef] at w; linarith
    · show pd 2 0 v x - pd 0 2 v x = u x 1
      rw [p20, p02]; simp only [hgdef] at w0; linarith
    · show pd 0 1 v x - pd 1 0 v x = u x 2
      rw [p01, p10]; simp only [hgdef] at w2; linarith

end OMA.Sol240046

theorem OMA.solution : type_of% @OMA.S_mo_240046.main := by
  ext u
  constructor
  · rintro ⟨hu, hc, hdiv⟩
    obtain ⟨v, hv, hvu⟩ := OMA.Sol240046.exists_pot u hu hc hdiv
    exact ⟨v, hv, hvu⟩
  · rintro ⟨v, ⟨hv, hvc⟩, rfl⟩
    exact OMA.Sol240046.curl_mem v hv hvc
