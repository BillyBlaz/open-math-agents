import OMAStatements.S_mo_510172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  refine ⟨t, inferInstance, inferInstance, ?_⟩
  have : WeaklyLocallyCompactSpace G := by
    constructor
    intro x
    by_cases h : ∃ a : G, 0 < a
    · obtain ⟨a, ha⟩ := h
      refine ⟨Set.Icc (x - a) (x + a), isCompact_Icc, Icc_mem_nhds ?_ ?_⟩
      · exact sub_lt_self x ha
      · exact lt_add_of_pos_right x ha
    · push Not at h
      refine ⟨Set.univ, ?_, Filter.univ_mem⟩
      have : Subsingleton G := ⟨fun y z => by
        have h1 := h y
        have h2 := h (-y)
        have h3 := h z
        have h4 := h (-z)
        have hy : y = 0 := le_antisymm h1 (by simpa using neg_nonpos.mp h2)
        have hz : z = 0 := le_antisymm h3 (by simpa using neg_nonpos.mp h4)
        rw [hy, hz]⟩
      exact Set.Subsingleton.isCompact Set.subsingleton_univ
  infer_instance

