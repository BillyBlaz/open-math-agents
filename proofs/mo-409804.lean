import OMAStatements.S_mo_409804
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMAc1

/-- The Gaussian distribution function attains every value in (0,1). -/
theorem exists_threshold (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t : ℝ, gaussianReal 0 1 (Set.Iic t) = ENNReal.ofReal p := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  have hint : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  set G : ℝ → ℝ := fun t => ∫ x in Set.Iic t, gaussianPDFReal 0 1 x with hG
  have hmeas : ∀ t, gaussianReal 0 1 (Set.Iic t) = ENNReal.ofReal (G t) := fun t =>
    gaussianReal_apply_eq_integral 0 h1 (Set.Iic t)
  have hGnn : ∀ t, 0 ≤ G t := fun t =>
    setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg 0 1 x)
  have hcdf : ∀ t, cdf (gaussianReal 0 1) t = G t := by
    intro t
    rw [cdf_eq_real, measureReal_def, hmeas t, ENNReal.toReal_ofReal (hGnn t)]
  have hGeq : ∀ t, G t = G 0 + ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
    intro t
    have := intervalIntegral.integral_Iic_sub_Iic (f := gaussianPDFReal 0 1) (μ := volume)
      (a := 0) (b := t) hint.integrableOn hint.integrableOn
    simp only [hG]
    linarith
  have hcont : Continuous G := by
    have hc : Continuous fun t : ℝ => ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x :=
      intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable) 0
    have : G = fun t => G 0 + ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := funext hGeq
    rw [this]
    exact continuous_const.add hc
  have hbot : Tendsto G atBot (𝓝 0) := by
    have := tendsto_cdf_atBot (gaussianReal 0 1)
    exact this.congr hcdf
  have htop : Tendsto G atTop (𝓝 1) := by
    have := tendsto_cdf_atTop (gaussianReal 0 1)
    exact this.congr hcdf
  have hlow : ∃ a, G a ≤ p := by
    have := (hbot.eventually (gt_mem_nhds hp0)).exists
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.le⟩
  have hhigh : ∃ b, p ≤ G b := by
    have := (htop.eventually (lt_mem_nhds hp1)).exists
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.le⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont hlow hhigh
  exact ⟨t, by rw [hmeas t, ht]⟩

end OMAc1

open OMA.S_mo_409804 in
theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hkn ε hε
  have hsub : ∀ (V : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n → ℝ)), A ⊆ expand V A ε := by
    intro V A a ha
    refine ⟨a, ha, 0, V.zero_mem, ?_, by simp⟩
    simpa using hε
  refine ⟨fun V A => measure_mono (hsub V A), ?_⟩
  intro p hp0 hp1
  obtain ⟨t, ht⟩ := OMAc1.exists_threshold p hp0 hp1
  let l : Fin n := ⟨k, hkn⟩
  let b : Fin k → (Fin n → ℝ) := fun j => Pi.single (Fin.castLE hkn.le j) (1 : ℝ)
  have hli : LinearIndependent ℝ b := by
    have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp (Fin.castLE hkn.le)
      (Fin.castLE_injective hkn.le)
    convert h using 1
    funext j
    simp [b]
  have hVl : ∀ v ∈ Submodule.span ℝ (Set.range b), v l = 0 := by
    have hle : Submodule.span ℝ (Set.range b) ≤
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hne : l ≠ Fin.castLE hkn.le j := by
        intro h
        have := congrArg Fin.val h
        simp [l] at this
        omega
      simp [b, hne]
    intro v hv
    simpa using hle hv
  have hA : gauss n {x : Fin n → ℝ | x l ≤ t} = ENNReal.ofReal p := by
    have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) l
    have := hmp.measure_preimage (measurableSet_Iic (a := t)).nullMeasurableSet
    rw [← ht, ← this]
    rfl
  refine ⟨Submodule.span ℝ (Set.range b), ?_, {x | x l ≤ t}, ?_, hA, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · exact measurableSet_le (measurable_pi_apply l) measurable_const
  · have heq : expand (Submodule.span ℝ (Set.range b)) {x : Fin n → ℝ | x l ≤ t} ε
        = {x | x l ≤ t} := by
      apply Set.Subset.antisymm
      · rintro x ⟨a, ha, v, hv, _, rfl⟩
        have := hVl v hv
        change (v + a) l ≤ t
        rw [Pi.add_apply, this, zero_add]
        exact ha
      · exact hsub _ _
    rw [heq, hA]

