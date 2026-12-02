import OMAStatements.S_mo_116019
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.C4x116019

lemma nsq_toLp {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, pow_two]

lemma L1 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) (x : b → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have h2 : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ a)‖ ^ 2
      ≤ (‖M‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ b)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, nsq_toLp, nsq_toLp] at h2
  exact h2

lemma L2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx := h (WithLp.ofLp x)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow]
  refine le_of_eq_of_le (nsq_toLp (M *ᵥ x.ofLp)) (hx.trans (le_of_eq ?_))
  rw [← nsq_toLp]

lemma dp_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma core {m k : ℕ} (A A' D : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hDdef : D = fromBlocks R 0 0 1) (f1 : A = A' * D) (hu : IsUnit A.det)
    (key : ∀ u : Fin m → ℝ, (A *ᵥ Sum.elim u (0 : Fin k → ℝ)) ⬝ᵥ (A *ᵥ Sum.elim u (0 : Fin k → ℝ))
      = (R *ᵥ u) ⬝ᵥ (R *ᵥ u))
    (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1) (hRe : (R *ᵥ e) ⬝ᵥ (R *ᵥ e) = 1) :
    IsUnit A'.det ∧ ‖A'‖ * ‖A'⁻¹‖ ≤ (‖A‖ * ‖A⁻¹‖) ^ 2 := by
  have hdet : A.det = A'.det * D.det := by rw [f1, det_mul]
  rw [hdet] at hu
  have hu' : IsUnit A'.det := isUnit_of_mul_isUnit_left hu
  have hD : IsUnit D.det := isUnit_of_mul_isUnit_right hu
  rw [← hdet] at hu
  have f3 : A' = A * D⁻¹ := by rw [f1, mul_nonsing_inv_cancel_right _ _ hD]
  have f4 : A'⁻¹ = D * A⁻¹ := by rw [f1, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hD]
  have hDmul : ∀ (u : Fin m → ℝ) (w : Fin k → ℝ), D *ᵥ Sum.elim u w = Sum.elim (R *ᵥ u) w := by
    intro u w
    rw [hDdef, fromBlocks_mulVec]
    simp
  have hdec : ∀ x : Fin m ⊕ Fin k → ℝ, ∃ (u : Fin m → ℝ) (w : Fin k → ℝ), x = Sum.elim u w :=
    fun x => ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
  have z0 : (0 : Fin k → ℝ) ⬝ᵥ (0 : Fin k → ℝ) = 0 := by simp
  -- norms at least one
  have hA1 : 1 ≤ ‖A‖ ^ 2 := by
    have h1 := L1 A (Sum.elim e (0 : Fin k → ℝ))
    rw [key, hRe, sumElim_dotProduct_sumElim, he, z0] at h1
    linarith
  have hAi1 : 1 ≤ ‖A⁻¹‖ ^ 2 := by
    have h1 := L1 A⁻¹ (A *ᵥ Sum.elim e (0 : Fin k → ℝ))
    rw [key, hRe, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, sumElim_dotProduct_sumElim, he,
      z0] at h1
    linarith
  have nD : ‖D‖ ≤ ‖A‖ := by
    apply L2 _ _ (norm_nonneg _)
    intro x
    obtain ⟨u, w, rfl⟩ := hdec x
    rw [hDmul, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    have h1 := L1 A (Sum.elim u (0 : Fin k → ℝ))
    rw [key, sumElim_dotProduct_sumElim, z0] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hA1) (dp_nonneg w)]
  have G : ∀ y : Fin m ⊕ Fin k → ℝ, y ⬝ᵥ y ≤ ‖A⁻¹‖ ^ 2 * ((D *ᵥ y) ⬝ᵥ (D *ᵥ y)) := by
    intro y
    obtain ⟨u, w, rfl⟩ := hdec y
    rw [hDmul, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    have h1 := L1 A⁻¹ (A *ᵥ Sum.elim u (0 : Fin k → ℝ))
    rw [key, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, sumElim_dotProduct_sumElim, z0] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hAi1) (dp_nonneg w)]
  have nDi : ‖D⁻¹‖ ≤ ‖A⁻¹‖ := by
    apply L2 _ _ (norm_nonneg _)
    intro z
    have h1 := G (D⁻¹ *ᵥ z)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec] at h1
  have n3 : ‖A'‖ ≤ ‖A‖ * ‖D⁻¹‖ := by
    rw [f3]
    exact l2_opNorm_mul _ _
  have n4 : ‖A'⁻¹‖ ≤ ‖D‖ * ‖A⁻¹‖ := by
    rw [f4]
    exact l2_opNorm_mul _ _
  refine ⟨hu', ?_⟩
  have p1 : ‖A'‖ ≤ ‖A‖ * ‖A⁻¹‖ := n3.trans (mul_le_mul_of_nonneg_left nDi (norm_nonneg _))
  have p2 : ‖A'⁻¹‖ ≤ ‖A‖ * ‖A⁻¹‖ := n4.trans (mul_le_mul_of_nonneg_right nD (norm_nonneg _))
  rw [pow_two]
  exact mul_le_mul p1 p2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma part2 (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m)
    (hcol : ∀ j, ∑ i, A₀ i j ^ 2 = 1) (hQ : Qᵀ * Q = 1) (hA : A₀ = Q * R)
    (hu : IsUnit (fromCols A₀ A₁).det) :
    IsUnit (fromCols Q A₁).det ∧
      ‖fromCols Q A₁‖ * ‖(fromCols Q A₁)⁻¹‖ ≤ (‖fromCols A₀ A₁‖ * ‖(fromCols A₀ A₁)⁻¹‖) ^ 2 := by
  have hQn : ∀ v : Fin m → ℝ, (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
    intro v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  have key : ∀ u : Fin m → ℝ, (fromCols A₀ A₁ *ᵥ Sum.elim u (0 : Fin k → ℝ)) ⬝ᵥ
      (fromCols A₀ A₁ *ᵥ Sum.elim u (0 : Fin k → ℝ)) = (R *ᵥ u) ⬝ᵥ (R *ᵥ u) := by
    intro u
    have h1 : fromCols A₀ A₁ *ᵥ Sum.elim u (0 : Fin k → ℝ) = Q *ᵥ (R *ᵥ u) := by
      rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero, hA, mulVec_mulVec]
    rw [h1, hQn]
  have he : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) ⬝ᵥ (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) = 1 := by
    simp
  have hRe : (R *ᵥ Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) ⬝ᵥ (R *ᵥ Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ))
      = 1 := by
    rw [← hQn, mulVec_mulVec, ← hA]
    have h2 : A₀ *ᵥ Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ) = fun i => A₀ i ⟨0, hm⟩ := by
      ext i
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [h2]
    simpa [dotProduct, pow_two] using hcol ⟨0, hm⟩
  refine core (fromCols A₀ A₁) (fromCols Q A₁) (fromBlocks R 0 0 1) R rfl ?_ hu key _ he hRe
  rw [fromCols_mul_fromBlocks, hA]
  simp

lemma hdec3 (x : Fin 2 ⊕ Fin 1 → ℝ) : ∃ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ), x = Sum.elim u w :=
  ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩

lemma invA : (fromBlocks !![1, 4/5; 0, 3/5] !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)⁻¹
    = fromBlocks !![1, -4/3; 0, 5/3] !![-5/3; -5/3] 0 !![1/2] := by
  apply inv_eq_right_inv
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

lemma invB : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)⁻¹
    = fromBlocks 1 !![-3; -1] 0 !![1/2] := by
  apply inv_eq_right_inv
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

lemma upA : ‖(fromBlocks !![1, 4/5; 0, 3/5] !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)‖ ≤ 34/5 := by
  apply L2 _ _ (by norm_num)
  intro x
  obtain ⟨u, w, rfl⟩ := hdec3 x
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 - 20/1131 * u 1 - 50/377 * w 0), sq_nonneg (u 1 - 150/1111 * w 0),
    sq_nonneg (w 0)]

lemma upAi : ‖(fromBlocks !![1, -4/3; 0, 5/3] !![-5/3; -5/3] 0 !![1/2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)‖ ≤ 13/5 := by
  apply L2 _ _ (by norm_num)
  intro x
  obtain ⟨u, w, rfl⟩ := hdec3 x
  rw [fromBlocks_mulVec]
  simp [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 + 25/108 * u 1 + 125/432 * w 0), sq_nonneg (u 1 + 125/1396 * w 0),
    sq_nonneg (w 0)]

lemma loB : 33/5 ≤ ‖(fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)‖ := by
  have h := L1 (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (Sum.elim ![3, 1] ![22])
  rw [fromBlocks_mulVec] at h
  simp [dotProduct, Fin.sum_univ_two, vecHead, vecTail] at h
  nlinarith [norm_nonneg (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)]

lemma loBi : 33/10 ≤ ‖(fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![-3; -1] 0 !![1/2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)‖ := by
  have h := L1 (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![-3; -1] 0 !![1/2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (Sum.elim ![3, 1] ![-10])
  rw [fromBlocks_mulVec] at h
  simp [dotProduct, Fin.sum_univ_two, vecHead, vecTail] at h
  nlinarith [norm_nonneg (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) !![-3; -1] 0 !![1/2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)]

end OMA.C4x116019

theorem OMA.solution : type_of% @OMA.S_mo_116019.main := by
  refine ⟨⟨fromRows !![1, 4/5; 0, 3/5] 0, fromRows !![6; 2] !![2], fromRows 1 0, !![1, 4/5; 0, 3/5],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two]
    all_goals norm_num
  · rw [transpose_fromRows, fromCols_mul_fromRows]
    simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [fromRows_mul]
    simp
  · rw [fromCols_fromRows_eq_fromBlocks, det_fromBlocks_zero₂₁]
    simp [det_fin_two]
  · unfold OMA.S_mo_116019.cond
    rw [fromCols_fromRows_eq_fromBlocks, fromCols_fromRows_eq_fromBlocks, OMA.C4x116019.invA,
      OMA.C4x116019.invB]
    have h1 := OMA.C4x116019.upA
    have h2 := OMA.C4x116019.upAi
    have h3 := OMA.C4x116019.loB
    have h4 := OMA.C4x116019.loBi
    have h5 := norm_nonneg (fromBlocks !![1, -4/3; 0, 5/3] !![-5/3; -5/3] 0 !![1/2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    have h6 := norm_nonneg (fromBlocks !![1, 4/5; 0, 3/5] !![6; 2] 0 !![2] :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    calc _ ≤ (34/5 : ℝ) * (13/5) := mul_le_mul h1 h2 h5 (by norm_num)
      _ < (33/5 : ℝ) * (33/10) := by norm_num
      _ ≤ _ := mul_le_mul h3 h4 (by norm_num) (norm_nonneg _)
  · intro m k A₀ A₁ Q R hm hS
    obtain ⟨hcol, hQ, -, hA, hu⟩ := hS
    exact OMA.C4x116019.part2 m k A₀ A₁ Q R hm hcol hQ hA hu
