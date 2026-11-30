import OMAStatements.S_mo_345518
import Mathlib

namespace OMA.S_mo_345518.Aux

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma p_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

lemma p_pos : (0 : ℝ) < p := lt_trans zero_lt_one p_gt_one

lemma normPow (N : ℕ) (y : PadicAlgCl p) (hy : y ≠ 0)
    (hd : (minpoly ℚ_[p] y).natDegree ≤ N) :
    ∃ k : ℤ, ‖y‖ ^ N.factorial = (p : ℝ) ^ k := by
  have hint : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hdpos : 0 < (minpoly ℚ_[p] y).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hy
  have h1 : ‖y‖ = ‖(minpoly ℚ_[p] y).coeff 0‖ ^ (1 / (minpoly ℚ_[p] y).natDegree : ℝ) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p) y
  have h2 : ‖y‖ ^ (minpoly ℚ_[p] y).natDegree = ‖(minpoly ℚ_[p] y).coeff 0‖ := by
    rw [h1, one_div]
    exact Real.rpow_inv_natCast_pow (norm_nonneg _) hdpos.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hc] at h2
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hdpos hd
  refine ⟨(-((minpoly ℚ_[p] y).coeff 0).valuation) * (m : ℤ), ?_⟩
  rw [hm, pow_mul, h2, zpow_mul, zpow_natCast]

lemma exists_root (u : ℚ_[p]) (hu : ‖u‖ ≤ 1) (ℓ : ℕ) (hℓ : p.Coprime ℓ) :
    ∃ r : ℚ_[p], r ^ ℓ = 1 + p * u := by
  set u' : ℤ_[p] := ⟨u, hu⟩ with hu'
  set F : Polynomial ℤ_[p] := X ^ ℓ - C (1 + (p : ℤ_[p]) * u') with hF
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖(derivative F).aeval (1 : ℤ_[p])‖ ^ 2 := by
    have e1 : F.aeval (1 : ℤ_[p]) = -((p : ℤ_[p]) * u') := by simp [F]
    have e2 : (derivative F).aeval (1 : ℤ_[p]) = (ℓ : ℤ_[p]) := by simp [F, derivative_X_pow]
    rw [e1, e2, norm_neg, (PadicInt.norm_natCast_eq_one_iff).2 hℓ, one_pow, norm_mul,
      PadicInt.norm_p]
    have h3 : ‖u'‖ ≤ 1 := hu
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p_gt_one
    calc (p : ℝ)⁻¹ * ‖u'‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by simpa using hp1
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[p]), ?_⟩
  have h4 : z ^ ℓ = 1 + (p : ℤ_[p]) * u' := by
    simp [F] at hz
    linear_combination hz
  have h5 := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) h4
  simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one,
    PadicInt.coe_natCast] at h5
  exact h5

lemma norm_coe_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

lemma unit_bound (σ : ℚ_[p] →+* PadicAlgCl p) (N : ℕ)
    (hN : ∀ x, (minpoly ℚ_[p] (σ x)).natDegree ≤ N) (u : ℚ_[p]) (hu : ‖u‖ ≤ 1) :
    ‖σ u‖ ≤ p := by
  obtain ⟨w, hw⟩ : ∃ w : ℚ_[p], w = 1 + p * u := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h
    have h1 : (p : ℚ_[p]) * u = -1 := by linear_combination hw.symm.trans h
    have h2 := congrArg norm h1
    rw [norm_mul, Padic.norm_p, norm_neg, norm_one] at h2
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p_gt_one
    have h3 : (p : ℝ)⁻¹ * ‖u‖ < 1 := by
      calc (p : ℝ)⁻¹ * ‖u‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
        _ < 1 := by simpa using hp1
    linarith
  obtain ⟨a, ha⟩ := normPow N (σ w) ((map_ne_zero σ).2 hw0) (hN w)
  have hcop : p.Coprime (p * a.natAbs + 1) := by simp
  obtain ⟨r, hr⟩ := exists_root u hu _ hcop
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hw0
    rw [hw, ← hr]
    simp
  obtain ⟨b, hb⟩ := normPow N (σ r) ((map_ne_zero σ).2 hr0) (hN r)
  have key : (p : ℝ) ^ a = (p : ℝ) ^ (b * ((p * a.natAbs + 1 : ℕ) : ℤ)) := by
    have hwr : ‖σ w‖ = ‖σ r‖ ^ (p * a.natAbs + 1) := by rw [← norm_pow, ← map_pow, hr, hw]
    rw [← ha, hwr, pow_right_comm, hb, zpow_mul, zpow_natCast]
  have hab : a = b * ((p * a.natAbs + 1 : ℕ) : ℤ) :=
    zpow_right_injective₀ p_pos (ne_of_gt p_gt_one) key
  have ha0 : a = 0 := by
    by_contra hne
    have hdvd : (p * a.natAbs + 1 : ℕ) ∣ a.natAbs := by
      have h1 := congrArg Int.natAbs hab
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Dvd.intro_left _ h1.symm
    have hpos : 0 < a.natAbs := Int.natAbs_pos.2 hne
    have h1 := Nat.le_of_dvd hpos hdvd
    have h2 : a.natAbs ≤ p * a.natAbs := Nat.le_mul_of_pos_left _ hp.out.pos
    omega
  have hw1 : ‖σ w‖ = 1 := by
    rw [ha0, zpow_zero] at ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero N)).1 ha
  have hsw : σ w = 1 + (p : PadicAlgCl p) * σ u := by simp [hw]
  have hle : ‖(p : PadicAlgCl p) * σ u‖ ≤ 1 := by
    have h1 : (p : PadicAlgCl p) * σ u = σ w + (-1) := by rw [hsw]; ring
    rw [h1]
    refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
    rw [hw1, norm_neg, norm_one, max_self]
  rw [norm_mul, norm_coe_p] at hle
  rwa [inv_mul_le_iff₀ p_pos, mul_one] at hle

lemma global_bound (σ : ℚ_[p] →+* PadicAlgCl p) (N : ℕ)
    (hN : ∀ x, (minpoly ℚ_[p] (σ x)).natDegree ≤ N) (x : ℚ_[p]) :
    ‖σ x‖ ≤ p * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x.valuation := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℚ_[p], u = x * (p : ℚ_[p]) ^ (-v) := ⟨_, rfl⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow, neg_neg, ← hv,
      ← zpow_add₀ p_pos.ne', neg_add_cancel, zpow_zero]
  have hxu : x = u * (p : ℚ_[p]) ^ v := by
    rw [hu_def, mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
  have h1 := unit_bound σ N hN u hu.le
  rw [hxu, map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, norm_coe_p, norm_mul, hu,
    Padic.norm_p_zpow, inv_zpow', one_mul]
  exact mul_le_mul_of_nonneg_right h1 (zpow_nonneg p_pos.le _)

lemma rigid (σ : ℚ_[p] →+* PadicAlgCl p) (N : ℕ)
    (hN : ∀ x, (minpoly ℚ_[p] (σ x)).natDegree ≤ N) :
    σ = algebraMap ℚ_[p] (PadicAlgCl p) := by
  have hc1 : Continuous σ := AddMonoidHomClass.continuous_of_bound σ p (global_bound σ N hN)
  have hc2 : Continuous (algebraMap ℚ_[p] (PadicAlgCl p)) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] (PadicAlgCl p)) 1 (fun x => by
      rw [one_mul]; exact (PadicAlgCl.norm_extends p x).le)
  have h := (Padic.denseRange_ratCast p).equalizer hc1 hc2 (funext fun q => by simp)
  exact RingHom.ext (congrFun h)

end OMA.S_mo_345518.Aux

open Polynomial OMA.S_mo_345518.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_345518.main := by
  intro p _ K hfin
  have key : ∀ φ : Field.Emb K ℚ_[p], φ.toRingHom = algebraMap ℚ_[p] (PadicAlgCl p) := by
    intro φ
    apply rigid φ.toRingHom (Module.finrank K ℚ_[p])
    intro x
    have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have h0 : aeval (φ x) ((minpoly K x).map (algebraMap K ℚ_[p])) = 0 := by
      rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
    have hne : (minpoly K x).map (algebraMap K ℚ_[p]) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hxint)
    show (minpoly ℚ_[p] (φ x)).natDegree ≤ _
    calc (minpoly ℚ_[p] (φ x)).natDegree
        ≤ ((minpoly K x).map (algebraMap K ℚ_[p])).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd _ _ h0) hne
      _ = (minpoly K x).natDegree := natDegree_map _
      _ ≤ Module.finrank K ℚ_[p] := minpoly.natDegree_le x
  have hsub : Subsingleton (Field.Emb K ℚ_[p]) := by
    constructor
    intro φ ψ
    apply AlgHom.coe_ringHom_injective
    exact (key φ).trans (key ψ).symm
  have hsep : Field.finSepDegree K ℚ_[p] = Module.finrank K ℚ_[p] :=
    Field.finSepDegree_eq_finrank_of_isSeparable K ℚ_[p]
  have hle : Module.finrank K ℚ_[p] ≤ 1 := by
    rw [← hsep, Field.finSepDegree]
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  refine eq_top_iff.2 fun x _ => ?_
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have h1 : (minpoly K x).natDegree = 1 :=
    le_antisymm ((minpoly.natDegree_le x).trans hle) (minpoly.natDegree_pos hxint)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h1
  rw [← hy]
  exact y.2
