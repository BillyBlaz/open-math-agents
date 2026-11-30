import OMAStatements.S_mo_57645
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := by
  intro G X Y _ _ _ _ P _ hact I hI hImax hcomp
  have hP1 : OMA.S_mo_57645.ShiftFamily (G := G) P 1 = P := by
    simp [OMA.S_mo_57645.ShiftFamily]
  have hprob : ∀ g : G, IsProbabilityMeasure (OMA.S_mo_57645.ShiftFamily (G := G) P g) :=
    fun g => Measure.isProbabilityMeasure_map (hact g).aemeasurable
  refine ⟨?_, ?_⟩
  · intro g h
    have key : ∀ g : G, Measure.map I (OMA.S_mo_57645.ShiftFamily P g) = Measure.map I P := by
      intro g
      unfold OMA.S_mo_57645.ShiftFamily
      rw [Measure.map_map hI (hact g)]
      congr 1
      funext x
      exact hImax.1 g x
    rw [key g, key h]
  · intro Z _ _ S hS hanc
    have h01 : ∀ B : Set Z, MeasurableSet B →
        Measure.map S P B = 0 ∨ Measure.map S P B = 1 := by
      intro B hB
      have hSB : MeasurableSet (S ⁻¹' B) := hS hB
      have hint : ∀ g : G, Integrable ((S ⁻¹' B).indicator (1 : X → ℝ))
          (OMA.S_mo_57645.ShiftFamily (G := G) P g) := by
        intro g
        have := hprob g
        exact (integrable_const (1 : ℝ)).indicator hSB
      have hval : ∀ g : G, ∫ x, (S ⁻¹' B).indicator (1 : X → ℝ) x
          ∂(OMA.S_mo_57645.ShiftFamily (G := G) P g) = (P (S ⁻¹' B)).toReal := by
        intro g
        rw [integral_indicator_one hSB, measureReal_def, ← Measure.map_apply hS hB,
          hanc g 1, hP1, Measure.map_apply hS hB]
      have hae := hcomp _ _ hint hval 1
      rw [hP1] at hae
      obtain ⟨x, hx⟩ := hae.exists
      have hfin : P (S ⁻¹' B) ≠ ⊤ := measure_ne_top _ _
      rw [Measure.map_apply hS hB]
      by_cases hxB : x ∈ S ⁻¹' B
      · rw [Set.indicator_of_mem hxB] at hx
        right
        have h1 : (P (S ⁻¹' B)).toReal = 1 := by simpa using hx.symm
        exact (ENNReal.toReal_eq_one_iff _).1 h1
      · rw [Set.indicator_of_notMem hxB] at hx
        left
        have h0 : (P (S ⁻¹' B)).toReal = 0 := by simpa using hx.symm
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
        · exact h
        · exact absurd h hfin
    have : IsZeroOneMeasure (Measure.map S P) := ⟨fun s hs => h01 s hs⟩
    have : IsProbabilityMeasure (Measure.map S P) := Measure.isProbabilityMeasure_map hS.aemeasurable
    obtain ⟨z0, hz0⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := Measure.map S P)
    refine ⟨fun _ => z0, measurable_const, ?_⟩
    intro g
    have hmap : Measure.map S (OMA.S_mo_57645.ShiftFamily (G := G) P g) = Measure.dirac z0 := by
      rw [hanc g 1, hP1, hz0]
    have hd : ∀ᵐ z ∂(Measure.dirac z0), z = z0 :=
      ae_eq_dirac (a := z0) (fun z : Z => z)
    rw [← hmap] at hd
    exact ae_of_ae_map hS.aemeasurable hd
