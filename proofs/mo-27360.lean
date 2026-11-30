import OMAStatements.S_mo_27360
import Mathlib

namespace OMA.S_mo_27360.Proof

open CategoryTheory

universe u

variable {A : Type u} [CommRing A] {N : ModuleCat.{u} A}
  (M : ModuleCat.{u} A) (I : InjectiveResolution N)

lemma mem_cycles_iff (n : ℕ) (f : M ⟶ I.cocomplex.X n) :
    f ∈ cycles M I n ↔ f ≫ I.cocomplex.d n (n+1) = 0 := by
  simp [LinearMap.mem_ker, differential]

noncomputable def toExt (n : ℕ) : cycles M I n →ₗ[A] Abelian.Ext M N n where
  toFun z := I.extMk z.1 (n+1) rfl ((mem_cycles_iff M I n z.1).1 z.2)
  map_add' x y := by
    simp only [Submodule.coe_add]
    rw [InjectiveResolution.add_extMk]
  map_smul' r x := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    have key : r • I.extMk x.1 (n+1) rfl ((mem_cycles_iff M I n x.1).1 x.2) =
        (Abelian.Ext.mk₀ (r • 𝟙 M)).comp
          (I.extMk x.1 (n+1) rfl ((mem_cycles_iff M I n x.1).1 x.2)) (zero_add _) := by
      rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]
    rw [key, InjectiveResolution.mk₀_comp_extMk]
    congr 1
    simp

open CochainComplex HomComplex in
lemma extMk_zero_eq_zero_iff (f : M ⟶ I.cocomplex.X 0) (hf : f ≫ I.cocomplex.d 0 (0+1) = 0) :
    I.extMk f (0+1) rfl hf = 0 ↔ f = 0 := by
  constructor
  · intro h
    simp only [← I.extEquivCohomologyClass.apply_eq_iff_eq,
      InjectiveResolution.extEquivCohomologyClass_extMk,
      InjectiveResolution.extEquivCohomologyClass_zero, CohomologyClass.mk_eq_zero_iff] at h
    rw [Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by simp)] at h
    obtain ⟨g, hg⟩ := h
    have hg0 : g = 0 :=
      (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 (-1) (by lia)).eq_of_tgt _ _
    rw [hg0, Limits.zero_comp] at hg
    rw [← cancel_mono (I.cochainComplexXIso 0 0 rfl).inv]
    simpa using hg.symm
  · rintro rfl
    simp

lemma toExt_apply (n : ℕ) (z : cycles M I n) :
    toExt M I n z = I.extMk z.1 (n+1) rfl ((mem_cycles_iff M I n z.1).1 z.2) := rfl

lemma ker_toExt (n : ℕ) : LinearMap.ker (toExt M I n) = boundaries M I n := by
  ext z
  rw [LinearMap.mem_ker, toExt_apply, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.mem_range]
  rcases n with _ | p
  · rw [extMk_zero_eq_zero_iff]
    simp [differential, eq_comm]
  · rw [InjectiveResolution.extMk_eq_zero_iff _ _ _ _ _ p rfl]
    simp [differential]

end OMA.S_mo_27360.Proof

theorem OMA.solution : type_of% @OMA.S_mo_27360.main := by
  intro A _ _ M N _ _ I n
  have hfin : Module.Finite A (CategoryTheory.Abelian.Ext M N n) := inferInstance
  have hnoeth : IsNoetherian A (CategoryTheory.Abelian.Ext M N n) := inferInstance
  let g := (OMA.S_mo_27360.boundaries M I n).liftQ (OMA.S_mo_27360.Proof.toExt M I n)
    (OMA.S_mo_27360.Proof.ker_toExt M I n).ge
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, OMA.S_mo_27360.Proof.ker_toExt,
      Submodule.mkQ_map_self]
  exact Module.Finite.of_injective g hg
