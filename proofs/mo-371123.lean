import OMAStatements.S_mo_371123
import Mathlib

namespace OMA.S_mo_371123

open Set

/-- the perturbation: identity plus half the distance to a set -/
noncomputable def pf (T : Set ℝ) (x : ℝ) : ℝ := x + Metric.infDist x T / 2

theorem pf_lt (T : Set ℝ) {x y : ℝ} (h : x < y) : pf T x < pf T y := by
  have h1 := Metric.infDist_le_infDist_add_dist (s := T) (x := x) (y := y)
  rw [Real.dist_eq, abs_of_neg (by linarith)] at h1
  unfold pf
  linarith

theorem pf_fix (T : Set ℝ) {x : ℝ} (h : x ∈ T) : pf T x = x := by
  unfold pf
  rw [Metric.infDist_zero_of_mem h]
  simp

theorem pf_cont (T : Set ℝ) : Continuous (pf T) := by
  unfold pf
  exact continuous_id.add ((Metric.continuous_infDist_pt T).div_const 2)

def TT (P : Finset ℝ) : Set ℝ := insert (0 : ℝ) (Icc (1 / 2 : ℝ) 1 ∪ (P : Set ℝ))

theorem TT_closed (P : Finset ℝ) : IsClosed (TT P) := by
  unfold TT
  rw [Set.insert_eq]
  exact isClosed_singleton.union (isClosed_Icc.union P.finite_toSet.isClosed)

theorem pf_mem (P : Finset ℝ) (x : I) : pf (TT P) (x : ℝ) ∈ I := by
  have h0 : pf (TT P) 0 = 0 := pf_fix _ (by unfold TT; simp)
  have h1 : pf (TT P) 1 = 1 := pf_fix _ (by unfold TT; norm_num)
  have hx := x.2
  constructor
  · rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, h0]
    · have := pf_lt (TT P) h
      linarith
  · rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, h1]
    · have := pf_lt (TT P) h
      linarith

noncomputable def pg (P : Finset ℝ) : Input where
  eval := fun x => ⟨pf (TT P) (x : ℝ), pf_mem P x⟩
  continuous_eval := by
    apply Continuous.subtype_mk
    exact (pf_cont (TT P)).comp continuous_subtype_val
  increasing := by
    intro a b hab
    have : (a : ℝ) < (b : ℝ) := hab
    exact Subtype.mk_lt_mk.mpr (pf_lt (TT P) this)

def idIn : Input where
  eval := fun x => x
  continuous_eval := continuous_id
  increasing := fun _ _ h => h

theorem resp_inv (g : Input) (y : I) (hy : g.eval y = y) :
    response g (Query.inverse y) = some y := by
  have h : ∃ x, g.eval x = y := ⟨y, hy⟩
  simp only [response]
  rw [dif_pos h]
  congr 1
  exact g.increasing.injective ((Classical.choose_spec h).trans hy.symm)

def pt : Query → I
  | .forward x => x
  | .inverse y => y

theorem resp_eq (g g' : Input) (q : Query) (h : g.eval (pt q) = pt q) (h' : g'.eval (pt q) = pt q) :
    response g' q = response g q := by
  cases q with
  | forward x =>
    simp only [response]
    simp only [pt] at h h'
    rw [h, h']
  | inverse y =>
    simp only [pt] at h h'
    rw [resp_inv g y h, resp_inv g' y h']

theorem run_dep (A : Strategy) (g : Input) : ∀ (n : ℕ) (tr : Transcript) (out : Option I),
    run A g n tr = some out →
    ∃ F : Finset Query, ∀ g' : Input, (∀ q ∈ F, response g' q = response g q) →
      run A g' n tr = some out := by
  classical
  intro n
  induction n with
  | zero =>
    intro tr out h
    refine ⟨∅, fun g' _ => ?_⟩
    simp only [run] at h ⊢
    exact h
  | succ n ih =>
    intro tr out h
    simp only [run] at h
    cases hA : A tr with
    | inl q =>
      rw [hA] at h
      simp only at h
      obtain ⟨F, hF⟩ := ih _ _ h
      refine ⟨insert q F, fun g' hg' => ?_⟩
      simp only [run]
      rw [hA]
      simp only
      rw [hg' q (Finset.mem_insert_self q F)]
      exact hF g' (fun q' hq' => hg' q' (Finset.mem_insert_of_mem hq'))
    | inr o =>
      rw [hA] at h
      simp only at h
      refine ⟨∅, fun g' _ => ?_⟩
      simp only [run]
      rw [hA]
      exact h

theorem run_det (A : Strategy) (g : Input) : ∀ (n m : ℕ) (tr : Transcript) (o o' : Option I),
    run A g n tr = some o → run A g m tr = some o' → o = o' := by
  intro n
  induction n with
  | zero =>
    intro m tr o o' h h'
    simp only [run] at h
    cases hA : A tr with
    | inl q =>
      rw [hA] at h
      simp at h
    | inr out =>
      rw [hA] at h
      simp only [Option.some.injEq] at h
      cases m with
      | zero =>
        simp only [run] at h'
        rw [hA] at h'
        simp only [Option.some.injEq] at h'
        rw [← h, ← h']
      | succ m =>
        simp only [run] at h'
        rw [hA] at h'
        simp only [Option.some.injEq] at h'
        rw [← h, ← h']
  | succ n ih =>
    intro m tr o o' h h'
    simp only [run] at h
    cases hA : A tr with
    | inl q =>
      rw [hA] at h
      simp only at h
      cases m with
      | zero =>
        simp only [run] at h'
        rw [hA] at h'
        simp at h'
      | succ m =>
        simp only [run] at h'
        rw [hA] at h'
        simp only at h'
        exact ih m _ o o' h h'
    | inr out =>
      rw [hA] at h
      simp only [Option.some.injEq] at h
      cases m with
      | zero =>
        simp only [run] at h'
        rw [hA] at h'
        simp only [Option.some.injEq] at h'
        rw [← h, ← h']
      | succ m =>
        simp only [run] at h'
        rw [hA] at h'
        simp only [Option.some.injEq] at h'
        rw [← h, ← h']

end OMA.S_mo_371123

open OMA.S_mo_371123 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  classical
  intro hmain
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨A, hA⟩ := hmain (1 / 2) hhalf (1 / 2) hhalf
  obtain ⟨n, out, hrun, hcor⟩ := hA idIn
  -- the identity has no witness, so the output is none
  have hout : out = none := by
    cases out with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨hx, hlt⟩ := hcor
      simp only [idIn] at hlt
      linarith
  subst hout
  obtain ⟨F, hF⟩ := run_dep A idIn n [] none hrun
  let P : Finset ℝ := F.image (fun q => ((pt q : I) : ℝ))
  -- agreement on the transcript
  have hagree : ∀ q ∈ F, response (pg P) q = response idIn q := by
    intro q hq
    apply resp_eq
    · rfl
    · apply Subtype.ext
      show pf (TT P) ((pt q : I) : ℝ) = ((pt q : I) : ℝ)
      apply pf_fix
      unfold TT
      right
      right
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hrun' := hF (pg P) hagree
  obtain ⟨n', out', hrun2, hcor2⟩ := hA (pg P)
  have hout' : none = out' := run_det A (pg P) n n' [] none out' hrun' hrun2
  subst hout'
  -- a point of (0,1/2) outside P
  have hinf : (Ioo (0 : ℝ) (1 / 2)).Infinite := Ioo_infinite (by norm_num)
  obtain ⟨x, hxI, hxP⟩ := hinf.exists_notMem_finset P
  have hxT : x ∉ TT P := by
    unfold TT
    intro h
    rcases h with h | h | h
    · have := hxI.1
      rw [h] at this
      exact lt_irrefl _ this
    · have := hxI.2
      have := h.1
      linarith
    · exact hxP (Finset.mem_coe.mp h)
  have hne : (TT P).Nonempty := ⟨0, by unfold TT; simp⟩
  have hpos : 0 < Metric.infDist x (TT P) :=
    ((TT_closed P).notMem_iff_infDist_pos hne).mp hxT
  have hxmem : x ∈ I := ⟨hxI.1.le, by have := hxI.2; linarith⟩
  have hxs : x + 1 / 2 ∈ I := ⟨by have := hxI.1; linarith, by have := hxI.2; linarith⟩
  have hfix : pf (TT P) (x + 1 / 2) = x + 1 / 2 := by
    apply pf_fix
    unfold TT
    right
    left
    exact ⟨by have := hxI.1; linarith, by have := hxI.2; linarith⟩
  apply hcor2 ⟨x, hxmem⟩
  refine ⟨hxs, ?_⟩
  show pf (TT P) (x + 1 / 2) - pf (TT P) x < 1 / 2
  rw [hfix]
  unfold pf
  linarith
