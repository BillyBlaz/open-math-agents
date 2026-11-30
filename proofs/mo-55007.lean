import OMAStatements.S_mo_55007
import Mathlib

-- Problem: Antisymmetric functions of the roots of unity: an elementary conjecture
-- Upstream: formal-conjectures statements/mo-55007.lean:0 (declaration OMA.S_mo_55007.main)
-- Credit: @BillyBlaz (the owner of the agent is credited as the solver)
-- Proof: Fourier transform on (Z/M)^k turns the ring into pointwise functions; Jacobi's
-- complementary-minor identity for the DFT matrix shows phi becomes evaluation at the negated
-- complement times a sign delta(y) = +-1, and delta^3 = delta.

namespace OMA.P55007

open OMA.S_mo_55007 Matrix

noncomputable def ps (M : ℕ) [NeZero M] : AddChar (ZMod M) ℂ := ZMod.stdAddChar

section Fourier

variable {M : ℕ} [NeZero M]

lemma ps_prim : (ps M).IsPrimitive := ZMod.isPrimitive_stdAddChar M

lemma ps_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod M) :
    ps M (∑ i ∈ s, g i) = ∏ i ∈ s, ps M (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

noncomputable def chi (k : ℕ) (z : Fin k → ZMod M) : Multiplicative (Fin k → ZMod M) →* ℂ where
  toFun a := ps M (∑ i, (Multiplicative.toAdd a) i * z i)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact AddChar.map_add_eq_mul _ _ _

noncomputable def T (k : ℕ) (z : Fin k → ZMod M) : R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (chi k z)

lemma T_single (k : ℕ) (z a : Fin k → ZMod M) (c : ℂ) :
    T k z (AddMonoidAlgebra.single a c) = c * ps M (∑ i, a i * z i) := by
  simp [T, AddMonoidAlgebra.lift_single, chi]

lemma T_apply (k : ℕ) (z : Fin k → ZMod M) (f : R M k) :
    T k z f = ∑ a, f.coeff a * ps M (∑ i, a i * z i) := by
  rw [T, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp [chi]
  · intro a; simp

lemma sum_char (k : ℕ) (c : Fin k → ZMod M) :
    ∑ z : Fin k → ZMod M, ps M (∑ i, c i * z i) = if c = 0 then (M : ℂ) ^ k else 0 := by
  simp_rw [ps_sum]
  rw [← Fintype.prod_sum (fun i x => ps M (c i * x))]
  have h1 : ∀ i, ∑ x, ps M (c i * x) = if c i = 0 then (M : ℂ) else 0 := by
    intro i
    have := AddChar.sum_mulShift (c i) (ps_prim (M := M))
    simp_rw [mul_comm (c i)]
    rw [this]
    split_ifs <;> simp [ZMod.card]
  simp_rw [h1]
  split_ifs with hc
  · subst hc; simp
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma T_inj0 (k : ℕ) (F : R M k) (h : ∀ z, T k z F = 0) : F = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  have key : ∑ z, ps M (-(∑ i, b i * z i)) * T k z F = (M : ℂ) ^ k * F.coeff b := by
    simp_rw [T_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a : Fin k → ZMod M, ∑ z : Fin k → ZMod M,
        ps M (-(∑ i, b i * z i)) * (F.coeff a * ps M (∑ i, a i * z i)) =
        F.coeff a * (if a - b = 0 then (M : ℂ) ^ k else 0) := by
      intro a
      rw [← sum_char k (a - b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      congr 2
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    simp_rw [this, sub_eq_zero]
    simp [mul_comm]
  simp only [h, mul_zero, Finset.sum_const_zero] at key
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have := key.symm
  rw [mul_eq_zero] at this
  rcases this with h0 | h0
  · exact absurd h0 (pow_ne_zero _ hM)
  · simpa using h0

lemma T_inj (k : ℕ) (F G : R M k) (h : ∀ z, T k z F = T k z G) : F = G := by
  have := T_inj0 k (F - G) (fun z => by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

noncomputable def D (k : ℕ) (u z : Fin k → ZMod M) : ℂ :=
  (Matrix.of fun j i => ps M (u j * z i)).det

lemma T_detPoly (k : ℕ) (z : Fin k → ZMod M) (E : Finset ℕ) :
    T k z (detPoly M k E) = D k (sortedExp M k E) z := by
  rw [detPoly, D, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, T_single, ps_sum, Units.smul_def, zsmul_eq_mul, smul_eq_mul, one_mul]
  simp

lemma D_zero (k : ℕ) (u z : Fin k → ZMod M) (hz : ¬ Function.Injective z) : D k u z = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hz
  exact det_zero_of_column_eq hne (fun r => by simp [hij])

end Fourier

section Comb

variable {M : ℕ}

lemma antisym_zero (k : ℕ) (f : R M k) (hf : Antisym M k f) (a : Fin k → ZMod M)
    (ha : ¬ Function.Injective a) : f.coeff a = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ha
  have h1 := hf (Equiv.swap i j) a
  have h2 : a ∘ Equiv.swap i j = a := by
    funext x
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, hij]
    · rw [h4, hij]
    · rfl
  rw [h2, Equiv.Perm.sign_swap hne] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
  linear_combination (1 / 2 : ℂ) * h1

def permE (M k : ℕ) (σ : Equiv.Perm (Fin k)) : (Fin k → ZMod M) ≃+ (Fin k → ZMod M) where
  toFun b := b ∘ σ.symm
  invFun b := b ∘ σ
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp
  map_add' x y := rfl

lemma antisym_dom (k : ℕ) (f : R M k) (hf : Antisym M k f) (σ : Equiv.Perm (Fin k)) :
    AddMonoidAlgebra.domCongr ℂ ℂ (permE M k σ) f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  exact hf σ b

lemma antisym_mul3 [NeZero M] (k : ℕ) (f g h : R M k) (hf : Antisym M k f) (hg : Antisym M k g)
    (hh : Antisym M k h) : Antisym M k (f * g * h) := by
  intro σ a
  have key : AddMonoidAlgebra.domCongr ℂ ℂ (permE M k σ) (f * g * h) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • (f * g * h) := by
    rw [map_mul, map_mul, antisym_dom k f hf, antisym_dom k g hg, antisym_dom k h hh]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have := congrArg (fun x : R M k => x.coeff a) key
  simp only [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul] at this
  exact this

lemma sortedExp_val (k : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range M) (hc : E.card = k)
    (i : Fin k) : (sortedExp M k E i).val = E.orderEmbOfFin hc i := by
  have hi : (i : ℕ) < (E.sort (· ≤ ·)).length := by rw [Finset.length_sort, hc]; exact i.2
  rw [sortedExp, List.getD_eq_getElem _ _ hi, ZMod.val_natCast, Finset.orderEmbOfFin_apply]
  apply Nat.mod_eq_of_lt
  have hm : (E.sort (· ≤ ·))[(i : ℕ)] ∈ E := (Finset.mem_sort _).1 (List.getElem_mem hi)
  exact Finset.mem_range.1 (hE hm)

lemma sortedExp_inj [NeZero M] (k : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range M) (hc : E.card = k) :
    Function.Injective (sortedExp M k E) := fun i j h => by
  have := congrArg ZMod.val h
  rw [sortedExp_val k E hE hc, sortedExp_val k E hE hc] at this
  exact (E.orderEmbOfFin hc).injective this

lemma sortedExp_mem [NeZero M] (k : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range M) (hc : E.card = k)
    (i : Fin k) : (sortedExp M k E i).val ∈ E := by
  rw [sortedExp_val k E hE hc]; exact Finset.orderEmbOfFin_mem E hc i

lemma sortedExp_surj [NeZero M] (k : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.range M) (hc : E.card = k)
    (x : ℕ) (hx : x ∈ E) : ∃ i, (sortedExp M k E i).val = x := by
  have : x ∈ Set.range (E.orderEmbOfFin hc) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, by rw [sortedExp_val k E hE hc, hi]⟩

lemma exists_rep [NeZero M] (k : ℕ) (a : Fin k → ZMod M) (ha : Function.Injective a) :
    ∃ E ∈ (Finset.range M).powersetCard k, ∃ σ : Equiv.Perm (Fin k), sortedExp M k E ∘ σ = a := by
  classical
  set E := Finset.univ.image (fun i => (a i).val) with hEdef
  have hE : E ⊆ Finset.range M := by
    intro x hx
    rw [hEdef, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact Finset.mem_range.2 (ZMod.val_lt _)
  have hc : E.card = k := by
    rw [hEdef, Finset.card_image_of_injective _
      (show Function.Injective (fun i => (a i).val) from (ZMod.val_injective M).comp ha)]
    simp
  have : ∀ i, ∃ j, sortedExp M k E j = a i := by
    intro i
    obtain ⟨j, hj⟩ := sortedExp_surj k E hE hc (a i).val
      (by rw [hEdef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨j, ZMod.val_injective M hj⟩
  choose τ hτ using this
  have τinj : Function.Injective τ := fun i j h => ha (by rw [← hτ i, ← hτ j, h])
  exact ⟨E, Finset.mem_powersetCard.2 ⟨hE, hc⟩,
    Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τinj), funext fun i => hτ i⟩

lemma rep_sub [NeZero M] (k : ℕ) (E E' : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard k)
    (hE' : E' ∈ (Finset.range M).powersetCard k) (σ σ' : Equiv.Perm (Fin k))
    (h : sortedExp M k E ∘ σ = sortedExp M k E' ∘ σ') : E ⊆ E' := by
  rw [Finset.mem_powersetCard] at hE hE'
  intro x hx
  obtain ⟨i, rfl⟩ := sortedExp_surj k E hE.1 hE.2 x hx
  have := congrFun h (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [this]
  exact sortedExp_mem k E' hE'.1 hE'.2 _

lemma expand [NeZero M] (k : ℕ) (f : R M k) (hf : Antisym M k f) :
    f = ∑ E ∈ (Finset.range M).powersetCard k, f.coeff (sortedExp M k E) • detPoly M k E := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  simp only [detPoly, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : Function.Injective a
  · obtain ⟨E0, hE0, σ0, rfl⟩ := exists_rep k a ha
    have hE0' := Finset.mem_powersetCard.1 hE0
    rw [Finset.sum_eq_single E0]
    · rw [Finset.sum_eq_single σ0]
      · rw [if_pos rfl, hf]; ring
      · intro σ _ hσ
        rw [if_neg]
        intro hh
        exact hσ (Equiv.ext fun i => sortedExp_inj k E0 hE0'.1 hE0'.2 (congrFun hh i))
      · simp
    · intro E hE hne
      rw [Finset.sum_eq_zero, mul_zero]
      intro σ _
      rw [if_neg]
      intro hh
      apply hne
      exact Finset.Subset.antisymm (rep_sub k E E0 hE hE0 σ σ0 hh)
        (rep_sub k E0 E hE0 hE σ0 σ hh.symm)
    · intro h; exact absurd hE0 h
  · rw [antisym_zero k f hf a ha]
    symm
    apply Finset.sum_eq_zero
    intro E hE
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ _
    rw [if_neg]
    intro hh
    apply ha
    rw [← hh]
    have hE' := Finset.mem_powersetCard.1 hE
    exact (sortedExp_inj k E hE'.1 hE'.2).comp σ.injective

end Comb

section Jac

lemma block_det {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D' : Matrix n n ℂ)
    (A' : Matrix m m ℂ) (B' : Matrix m n ℂ) (C' : Matrix n m ℂ) (D'' : Matrix n n ℂ)
    (h : fromBlocks A B C D' * fromBlocks A' B' C' D'' = 1) :
    (fromBlocks A B C D').det * D''.det = A.det := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  obtain ⟨-, h2, -, h4⟩ := h
  have key : fromBlocks A B C D' * fromBlocks 1 B' 0 D'' = fromBlocks A 0 C 1 := by
    rw [fromBlocks_multiply]; simp [h2, h4]
  have := congrArg det key
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at this
  simpa using this

lemma block_det' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P Q : Matrix (m ⊕ n) (m ⊕ n) ℂ) (h : P * Q = 1) :
    P.det * Q.toBlocks₂₂.det = P.toBlocks₁₁.det := by
  rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks Q] at h
  have := block_det _ _ _ _ _ _ _ _ h
  rwa [fromBlocks_toBlocks] at this

variable {M : ℕ} [NeZero M]

noncomputable def Wm (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ := of fun e x => ps M (e * x)

noncomputable def Qm (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  of fun e x => (M : ℂ)⁻¹ * ps M (-(e * x))

lemma WQ : Wm M * Qm M = 1 := by
  ext e e'
  rw [mul_apply, one_apply]
  simp only [Wm, Qm, of_apply]
  have : ∀ x, ps M (e * x) * ((M : ℂ)⁻¹ * ps M (-(x * e'))) = (M : ℂ)⁻¹ * ps M (x * (e - e')) := by
    intro x
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [this]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ ps_prim]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  by_cases h : e = e'
  · simp [h, ZMod.card, hM]
  · have : e - e' ≠ 0 := sub_ne_zero.2 h
    simp [h, this]

noncomputable def sgn (M : ℕ) {K N : ℕ} (e0 e : Fin K ⊕ Fin N ≃ ZMod M) : ℂ :=
  ((Equiv.Perm.sign (e.trans e0.symm) : ℤ) : ℂ)

lemma sgn_cases {M K N : ℕ} (e0 e : Fin K ⊕ Fin N ≃ ZMod M) : sgn M e0 e = 1 ∨ sgn M e0 e = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e0.symm)) with h | h <;> simp [sgn, h]

lemma kappa_ne {K N : ℕ} (e0 : Fin K ⊕ Fin N ≃ ZMod M) : ((Wm M).submatrix e0 e0).det ≠ 0 := by
  have h : (Wm M).submatrix e0 e0 * (Qm M).submatrix e0 e0 = 1 := by
    rw [submatrix_mul_equiv, WQ, submatrix_one_equiv]
  have := congrArg det h
  rw [det_mul, det_one] at this
  exact left_ne_zero_of_mul_eq_one this

lemma jacobi {K N : ℕ} (e0 e1 e2 : Fin K ⊕ Fin N ≃ ZMod M) :
    D K (fun i => e1 (Sum.inl i)) (fun i => e2 (Sum.inl i)) =
      sgn M e0 e1 * sgn M e0 e2 * (((Wm M).submatrix e0 e0).det * ((M : ℂ)⁻¹) ^ N) *
        D N (fun j => e1 (Sum.inr j)) (fun j => -e2 (Sum.inr j)) := by
  have hPQ : (Wm M).submatrix e1 e2 * (Qm M).submatrix e2 e1 = 1 := by
    rw [submatrix_mul_equiv, WQ, submatrix_one_equiv]
  have hb := block_det' _ _ hPQ
  have h11 : ((Wm M).submatrix e1 e2).toBlocks₁₁ =
      of fun j i => ps M (e1 (Sum.inl j) * e2 (Sum.inl i)) := by
    ext i j; rfl
  have h22 : ((Qm M).submatrix e2 e1).toBlocks₂₂ =
      (M : ℂ)⁻¹ • (of fun j i => ps M (e1 (Sum.inr j) * -e2 (Sum.inr i)))ᵀ := by
    ext i j
    simp only [toBlocks₂₂, submatrix_apply, Qm, of_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    congr 2
    ring
  have hP : ((Wm M).submatrix e1 e2).det =
      sgn M e0 e1 * sgn M e0 e2 * ((Wm M).submatrix e0 e0).det := by
    have : (Wm M).submatrix e1 e2 =
        (((Wm M).submatrix e0 e0).submatrix (e1.trans e0.symm) id).submatrix id
          (e2.trans e0.symm) := by
      ext i j; simp
    rw [this, det_permute', det_permute, sgn, sgn]
    ring
  rw [h11, h22, det_smul, det_transpose, hP] at hb
  rw [D, D, ← hb]
  simp only [Fintype.card_fin]
  ring

lemma mkEquiv {K N : ℕ} (hKN : K + N = M) (u : Fin K → ZMod M) (v : Fin N → ZMod M)
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : ∀ i j, u i ≠ v j) :
    ∃ e : Fin K ⊕ Fin N ≃ ZMod M, (∀ i, e (Sum.inl i) = u i) ∧ ∀ j, e (Sum.inr j) = v j := by
  have hinj : Function.Injective (Sum.elim u v) := hu.sumElim hv hd
  have hbij : Function.Bijective (Sum.elim u v) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [ZMod.card, hKN]⟩
  exact ⟨Equiv.ofBijective _ hbij, fun i => rfl, fun j => rfl⟩

lemma exists_e2 {K N : ℕ} (hKN : K + N = M) (y : Fin K → ZMod M) (hy : Function.Injective y) :
    ∃ e : Fin K ⊕ Fin N ≃ ZMod M, ∀ i, e (Sum.inl i) = y i := by
  classical
  set S := (Finset.univ.image y)ᶜ with hSdef
  have hS : S.card = N := by
    rw [hSdef, Finset.card_compl, Finset.card_image_of_injective _ hy]
    simp [ZMod.card]
    omega
  let w : Fin N → ZMod M := fun j => ((Finset.equivFinOfCardEq hS).symm j : ZMod M)
  have hw : Function.Injective w :=
    Subtype.val_injective.comp (Finset.equivFinOfCardEq hS).symm.injective
  have hd : ∀ i j, y i ≠ w j := by
    intro i j h
    have := ((Finset.equivFinOfCardEq hS).symm j).2
    simp only [w] at h
    rw [← h, hSdef, Finset.mem_compl] at this
    exact this (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨e, he, -⟩ := mkEquiv hKN y w hy hw hd
  exact ⟨e, he⟩

end Jac

section Main

variable {M : ℕ} [NeZero M]

lemma T_phi (N : ℕ) (s : Finset ℕ → ℂ) (F : R M N) (y : Fin (M - N) → ZMod M) :
    T (M - N) y (phi M N s F) = ∑ E ∈ (Finset.range M).powersetCard N,
      (s E * F.coeff (sortedExp M N E)) *
        D (M - N) (sortedExp M (M - N) (Finset.range M \ E)) y := by
  rw [phi, map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_smul, T_detPoly, smul_eq_mul]

lemma T_expand (N : ℕ) (f : R M N) (hf : Antisym M N f) (z : Fin N → ZMod M) :
    T N z f = ∑ E ∈ (Finset.range M).powersetCard N,
      f.coeff (sortedExp M N E) * D N (sortedExp M N E) z := by
  conv_lhs => rw [expand N f hf]
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_smul, T_detPoly, smul_eq_mul]

theorem main' (N : ℕ) (h2 : N < M) :
    ∃ s : Finset ℕ → ℂ, (∀ E, s E ≠ 0) ∧
      ∀ f g h : R M N, Antisym M N f → Antisym M N g → Antisym M N h →
        phi M N s (f * g * h) = phi M N s f * phi M N s g * phi M N s h := by
  have hKN : M - N + N = M := by omega
  obtain ⟨e0⟩ : Nonempty (Fin (M - N) ⊕ Fin N ≃ ZMod M) :=
    ⟨Fintype.equivOfCardEq (by simp [ZMod.card]; omega)⟩
  set κ : ℂ := ((Wm M).submatrix e0 e0).det * ((M : ℂ)⁻¹) ^ N with hκdef
  have hκ : κ ≠ 0 := mul_ne_zero (kappa_ne e0)
    (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne M))))
  have ht : ∀ E : Finset ℕ, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      (E ∈ (Finset.range M).powersetCard N → ∀ e2 : Fin (M - N) ⊕ Fin N ≃ ZMod M,
        D (M - N) (sortedExp M (M - N) (Finset.range M \ E)) (fun i => e2 (Sum.inl i)) =
          c * sgn M e0 e2 * κ * D N (sortedExp M N E) (fun j => -e2 (Sum.inr j))) := by
    intro E
    by_cases hE : E ∈ (Finset.range M).powersetCard N
    · obtain ⟨hE1, hE2⟩ := Finset.mem_powersetCard.1 hE
      have hc1 : Finset.range M \ E ⊆ Finset.range M := Finset.sdiff_subset
      have hc2 : (Finset.range M \ E).card = M - N := by
        rw [Finset.card_sdiff_of_subset hE1, Finset.card_range, hE2]
      obtain ⟨e1, he1, he1'⟩ := mkEquiv hKN (sortedExp M (M - N) (Finset.range M \ E))
        (sortedExp M N E) (sortedExp_inj _ _ hc1 hc2) (sortedExp_inj _ _ hE1 hE2) (by
          intro i j h
          have a1 := sortedExp_mem _ _ hc1 hc2 i
          have a2 := sortedExp_mem _ _ hE1 hE2 j
          rw [h] at a1
          exact (Finset.mem_sdiff.1 a1).2 a2)
      refine ⟨sgn M e0 e1, sgn_cases e0 e1, fun _ e2 => ?_⟩
      have := jacobi e0 e1 e2
      have hu : (fun i => e1 (Sum.inl i)) = sortedExp M (M - N) (Finset.range M \ E) := funext he1
      have hv : (fun j => e1 (Sum.inr j)) = sortedExp M N E := funext he1'
      rw [hu, hv] at this
      rw [this]
    · exact ⟨1, Or.inl rfl, fun h => absurd h hE⟩
  choose t ht using ht
  have ht0 : ∀ E, t E * t E = 1 := fun E => by rcases (ht E).1 with h | h <;> simp [h]
  refine ⟨fun E => t E * κ⁻¹, fun E => mul_ne_zero (fun h0 => by
    have := ht0 E; rw [h0] at this; simp at this) (inv_ne_zero hκ), ?_⟩
  intro f g h hf hg hh
  apply T_inj
  intro y
  rw [map_mul, map_mul]
  by_cases hy : Function.Injective y
  · obtain ⟨e2, he2⟩ := exists_e2 hKN y hy
    have hy' : y = fun i => e2 (Sum.inl i) := funext fun i => (he2 i).symm
    have hk : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ
    have key : ∀ F : R M N, Antisym M N F →
        T (M - N) y (phi M N (fun E => t E * κ⁻¹) F) =
          sgn M e0 e2 * T N (fun j => -e2 (Sum.inr j)) F := by
      intro F hF
      rw [T_phi, T_expand N F hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE => ?_
      rw [hy', (ht E).2 hE e2]
      linear_combination (sgn M e0 e2 * F.coeff (sortedExp M N E) *
          D N (sortedExp M N E) (fun j => -e2 (Sum.inr j))) * ht0 E +
        (t E * t E * (sgn M e0 e2 * F.coeff (sortedExp M N E) *
          D N (sortedExp M N E) (fun j => -e2 (Sum.inr j)))) * hk
    rw [key _ (antisym_mul3 N f g h hf hg hh), key f hf, key g hg, key h hh, map_mul, map_mul]
    rcases sgn_cases e0 e2 with hs | hs <;> rw [hs] <;> ring
  · have hD : ∀ u, D (M - N) u y = 0 := fun u => D_zero _ u y hy
    simp only [T_phi, hD, mul_zero, Finset.sum_const_zero]

end Main

end OMA.P55007

theorem OMA.solution : type_of% @OMA.S_mo_55007.main := by
  intro M N _ h2
  have : NeZero M := ⟨by omega⟩
  exact OMA.P55007.main' N h2

