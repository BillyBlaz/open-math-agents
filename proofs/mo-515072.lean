import OMAStatements.S_mo_515072
import Mathlib

namespace OMA.S_mo_515072

lemma mem_usum (U V : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ usum U V ↔ {n | {m | n + m ∈ A} ∈ V} ∈ U := Iff.rfl

lemma zero_usum (U : Ultrafilter ℕ) : usum (pure 0) U = U := by
  apply Ultrafilter.ext
  intro A
  rw [mem_usum, Ultrafilter.mem_pure]
  simp

lemma one_usum_ne (X : Ultrafilter ℕ) : usum (pure 1) X ≠ pure 0 := by
  intro h
  have h0 : ({0} : Set ℕ) ∈ usum (pure 1) X := by
    rw [h]; exact Ultrafilter.mem_pure.2 rfl
  rw [mem_usum, Ultrafilter.mem_pure] at h0
  have hE : {m : ℕ | 1 + m ∈ ({0} : Set ℕ)} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]; omega
  have h0' : {m : ℕ | 1 + m ∈ ({0} : Set ℕ)} ∈ X := h0
  rw [hE] at h0'
  exact X.neBot.ne (Filter.empty_mem_iff_bot.1 h0')

lemma exists_one_usum (W : Ultrafilter ℕ) (hW : W ≠ pure 0) :
    ∃ V : Ultrafilter ℕ, usum (pure 1) V = W := by
  have hne : {k : ℕ | k ≠ 0} ∈ W := by
    rcases Ultrafilter.mem_or_compl_mem W {k : ℕ | k ≠ 0} with h | h
    · exact h
    · exfalso
      have hs : ({k : ℕ | k ≠ 0})ᶜ = {0} := by ext k; simp
      rw [hs] at h
      obtain ⟨x, hx, hWx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton 0) h
      rw [Set.mem_singleton_iff] at hx
      exact hW (hx ▸ hWx)
  refine ⟨W.map (fun k => k - 1), ?_⟩
  apply Ultrafilter.ext
  intro A
  rw [mem_usum, Ultrafilter.mem_pure, Set.mem_ofPred_eq, Ultrafilter.mem_map]
  apply Filter.congr_sets
  apply Filter.mem_of_superset hne
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have : 1 + (k - 1) = k := by omega
  rw [this]

end OMA.S_mo_515072

open OMA.S_mo_515072 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, _, _, e, h0, h1, he⟩
  have hid : e (pure 0) = 1 := by
    have key : ∀ x, e (pure 0) * x = x := by
      intro x
      have := he (pure 0) (e.symm x)
      rw [zero_usum, e.apply_symm_apply] at this
      exact this.symm
    simpa using key 1
  obtain ⟨m, hm⟩ := exists_ne (1 : M₁)
  obtain ⟨m', hm'⟩ := exists_ne (1 : M₀)
  have hW : e.symm (1, m) ≠ pure 0 := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, hid] at this
    exact hm (congrArg Prod.snd this)
  have hW' : e.symm (m', 1) ≠ pure 0 := by
    intro h
    have := congrArg e h
    rw [e.apply_symm_apply, hid] at this
    exact hm' (congrArg Prod.fst this)
  obtain ⟨V, hV⟩ := exists_one_usum _ hW
  obtain ⟨V', hV'⟩ := exists_one_usum _ hW'
  have hA := he (pure 1) V
  rw [hV, e.apply_symm_apply] at hA
  have hB := he (pure 1) V'
  rw [hV', e.apply_symm_apply] at hB
  have ha : (e (pure 1)).1 * (e V).1 = 1 := by
    have := congrArg Prod.fst hA
    simpa using this.symm
  have hb : (e (pure 1)).2 * (e V').2 = 1 := by
    have := congrArg Prod.snd hB
    simpa using this.symm
  have hX := he (pure 1) (e.symm ((e V).1, (e V').2))
  rw [e.apply_symm_apply] at hX
  apply one_usum_ne (e.symm ((e V).1, (e V').2))
  apply e.injective
  rw [hX, hid]
  ext
  · simpa using ha
  · simpa using hb
