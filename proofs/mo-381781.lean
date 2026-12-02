import OMAStatements.S_mo_381781
import Mathlib

open MeasureTheory Filter Topology Set

namespace Zon

def dot (u x : ℝ × ℝ) : ℝ := u.1 * x.1 + u.2 * x.2

noncomputable def gg (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t : ℝ) : ℝ := volume.real (K ∩ {x | dot u x ≤ t})

noncomputable def Dk (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t ε : ℝ) : ℝ :=
  gg K u (t + ε) + gg K u (t - ε) - 2 * gg K u t

noncomputable def tp (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (s : ℝ) : ℝ := volume.real (K ∩ {x | s ≤ dot u x})

lemma dot_cont (u : ℝ × ℝ) : Continuous (dot u) := by
  show Continuous (fun x : ℝ × ℝ => u.1 * x.1 + u.2 * x.2)
  fun_prop

lemma dot_neg (u x : ℝ × ℝ) : dot (-u) x = - dot u x := by
  simp [dot]; ring

lemma dot_add_r (u x y : ℝ × ℝ) : dot u (x + y) = dot u x + dot u y := by
  simp [dot]; ring

lemma dot_neg_r (u x : ℝ × ℝ) : dot u (-x) = - dot u x := by
  simp [dot]; ring

lemma cvx_half (α β γ : ℝ) : Convex ℝ {x : ℝ × ℝ | α * x.1 + β * x.2 ≤ γ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : γ = a * γ + b * γ := by rw [← add_mul, hab, one_mul]
  nlinarith

lemma null_hyp (u : ℝ × ℝ) (hu : u ≠ 0) (t : ℝ) : volume {x : ℝ × ℝ | dot u x = t} = 0 := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℝ := u.1 • LinearMap.fst ℝ ℝ ℝ + u.2 • LinearMap.snd ℝ ℝ ℝ
  have hf : ∀ x, f x = dot u x := by intro x; simp [f, dot]
  have hn : u.1 * u.1 + u.2 * u.2 ≠ 0 := by
    intro h2
    apply hu
    have ha : u.1 * u.1 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg u.2]) (mul_self_nonneg _)
    have hb : u.2 * u.2 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg u.1]) (mul_self_nonneg _)
    exact Prod.ext (mul_self_eq_zero.mp ha) (mul_self_eq_zero.mp hb)
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have h0 : u ∈ LinearMap.ker f := by rw [h]; trivial
    have h1 : f u = 0 := LinearMap.mem_ker.mp h0
    rw [hf] at h1
    exact hn h1
  have h0 := Measure.addHaar_submodule (volume : Measure (ℝ × ℝ)) (LinearMap.ker f) hker
  let x0 : ℝ × ℝ := ((t / (u.1 * u.1 + u.2 * u.2)) * u.1, (t / (u.1 * u.1 + u.2 * u.2)) * u.2)
  have hx0 : dot u x0 = t := by
    show u.1 * (t / (u.1 * u.1 + u.2 * u.2) * u.1) + u.2 * (t / (u.1 * u.1 + u.2 * u.2) * u.2) = t
    have h5 : u.1 * (t / (u.1 * u.1 + u.2 * u.2) * u.1) + u.2 * (t / (u.1 * u.1 + u.2 * u.2) * u.2)
        = t / (u.1 * u.1 + u.2 * u.2) * (u.1 * u.1 + u.2 * u.2) := by ring
    rw [h5, div_mul_cancel₀ _ hn]
  have hset : {x : ℝ × ℝ | dot u x = t}
      = (fun x => x + (-x0)) ⁻¹' (LinearMap.ker f : Set (ℝ × ℝ)) := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hf]
    rw [dot_add_r, dot_neg_r, hx0]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  exact h0

structure Body (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (a b : ℝ) : Prop where
  meas : MeasurableSet K
  cvx : Convex ℝ K
  fin : volume K ≠ ⊤
  lo : ∃ q ∈ K, dot u q = a
  hi : ∃ p ∈ K, dot u p = b
  bd : ∀ x ∈ K, a ≤ dot u x ∧ dot u x ≤ b

lemma meas_le (u : ℝ × ℝ) (t : ℝ) : MeasurableSet {x : ℝ × ℝ | dot u x ≤ t} :=
  measurableSet_le (dot_cont u).measurable measurable_const

lemma meas_ge (u : ℝ × ℝ) (t : ℝ) : MeasurableSet {x : ℝ × ℝ | t ≤ dot u x} :=
  measurableSet_le measurable_const (dot_cont u).measurable

lemma meas_lt (u : ℝ × ℝ) (t : ℝ) : MeasurableSet {x : ℝ × ℝ | dot u x < t} :=
  measurableSet_lt (dot_cont u).measurable measurable_const

lemma meas_gt (u : ℝ × ℝ) (t : ℝ) : MeasurableSet {x : ℝ × ℝ | t < dot u x} :=
  measurableSet_lt measurable_const (dot_cont u).measurable

lemma fin_inter {K : Set (ℝ × ℝ)} (hfin : volume K ≠ ⊤) (A : Set (ℝ × ℝ)) :
    volume (K ∩ A) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)

lemma gg_nonneg (K : Set (ℝ × ℝ)) (u : ℝ × ℝ) (t : ℝ) : 0 ≤ gg K u t := measureReal_nonneg

lemma gg_mono {K : Set (ℝ × ℝ)} (hfin : volume K ≠ ⊤) (u : ℝ × ℝ) {s t : ℝ} (h : s ≤ t) :
    gg K u s ≤ gg K u t := by
  apply measureReal_mono _ (fin_inter hfin _)
  intro x hx
  exact ⟨hx.1, le_trans hx.2 h⟩

lemma real_null {A B : Set (ℝ × ℝ)} (h : A ⊆ B) (hB : volume B = 0) : volume.real A = 0 := by
  simp [measureReal_def, measure_mono_null h hB]

lemma gg_lo {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) {t : ℝ}
    (ht : t ≤ a) : gg K u t = 0 := by
  apply real_null _ (null_hyp u hu a)
  intro x hx
  exact le_antisymm (le_trans hx.2 ht) (hK.bd x hx.1).1

lemma gg_hi {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) {t : ℝ}
    (ht : b ≤ t) : gg K u t = volume.real K := by
  unfold gg
  congr 1
  ext x
  constructor
  · intro hx; exact hx.1
  · intro hx; exact ⟨hx, le_trans (hK.bd x hx).2 ht⟩

lemma slab_eq {K : Set (ℝ × ℝ)} (hKm : MeasurableSet K) (hfin : volume K ≠ ⊤) (u : ℝ × ℝ) {s t : ℝ} (h : s ≤ t) :
    volume.real (K ∩ {x | s < dot u x ∧ dot u x ≤ t}) = gg K u t - gg K u s := by
  have hU : K ∩ {x | dot u x ≤ t} = (K ∩ {x | dot u x ≤ s}) ∪ (K ∩ {x | s < dot u x ∧ dot u x ≤ t}) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_union]
    constructor
    · rintro ⟨hx, hxt⟩
      rcases le_or_gt (dot u x) s with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h1, hxt⟩
    · rintro (⟨hx, h1⟩ | ⟨hx, _, h2⟩)
      · exact ⟨hx, le_trans h1 h⟩
      · exact ⟨hx, h2⟩
  have hd : Disjoint (K ∩ {x | dot u x ≤ s}) (K ∩ {x | s < dot u x ∧ dot u x ≤ t}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2, _⟩
    exact absurd h1 (not_le.mpr h2)
  have hm : MeasurableSet (K ∩ {x | s < dot u x ∧ dot u x ≤ t}) :=
    hKm.inter ((meas_gt u s).inter (meas_le u t))
  have key : gg K u t = gg K u s + volume.real (K ∩ {x | s < dot u x ∧ dot u x ≤ t}) := by
    unfold gg
    rw [hU]
    exact measureReal_union hd hm (fin_inter hfin _) (fin_inter hfin _)
  linarith

lemma hom_eq (x0 x : ℝ × ℝ) (r : ℝ) : AffineMap.homothety x0 r x = x0 + r • (x - x0) := by
  simp [AffineMap.homothety_apply, add_comm]

lemma dot_hom (u x0 x : ℝ × ℝ) (r : ℝ) :
    dot u (AffineMap.homothety x0 r x) = dot u x0 + r * (dot u x - dot u x0) := by
  rw [hom_eq]; simp [dot]; ring

lemma hom_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {x0 x : ℝ × ℝ} (h0 : x0 ∈ K) (hx : x ∈ K)
    {r : ℝ} (h1 : 0 ≤ r) (h2 : r ≤ 1) : AffineMap.homothety x0 r x ∈ K := by
  rw [hom_eq]; exact hK.add_smul_sub_mem h0 hx ⟨h1, h2⟩

lemma hom_le {A B : Set (ℝ × ℝ)} (hB : volume B ≠ ⊤) (x0 : ℝ × ℝ) (r : ℝ)
    (h : ∀ x ∈ A, AffineMap.homothety x0 r x ∈ B) : r ^ 2 * volume.real A ≤ volume.real B := by
  have h1 : AffineMap.homothety x0 r '' A ⊆ B := by rintro _ ⟨x, hx, rfl⟩; exact h x hx
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h2 := Measure.addHaar_image_homothety (volume : Measure (ℝ × ℝ)) x0 r A
  rw [hfr] at h2
  have h3 : volume.real (AffineMap.homothety x0 r '' A) = r ^ 2 * volume.real A := by
    rw [measureReal_def, h2, ENNReal.toReal_mul, measureReal_def,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (sq_nonneg r)]
  rw [← h3]
  exact measureReal_mono h1 hB

lemma slab_tend {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) (t : ℝ) :
    Tendsto (fun r => volume.real (K ∩ {x | t - r ≤ dot u x ∧ dot u x ≤ t + r})) (𝓝[>] 0)
      (𝓝 0) := by
  have hsm : ∀ r : ℝ, MeasurableSet (K ∩ {x | t - r ≤ dot u x ∧ dot u x ≤ t + r}) :=
    fun r => hK.meas.inter ((meas_ge u _).inter (meas_le u _))
  have hzero : volume (⋂ r > (0:ℝ), K ∩ {x | t - r ≤ dot u x ∧ dot u x ≤ t + r}) = 0 := by
    apply measure_mono_null _ (null_hyp u hu t)
    intro x hx
    simp only [mem_iInter] at hx
    show dot u x = t
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro r hr
      have h3 : t - r ≤ dot u x ∧ dot u x ≤ t + r := (hx r hr).2
      exact h3.2
    · apply le_of_forall_pos_le_add
      intro r hr
      have h3 : t - r ≤ dot u x ∧ dot u x ≤ t + r := (hx r hr).2
      linarith [h3.1]
  have hmono : ∀ i j : ℝ, 0 < i → i ≤ j →
      K ∩ {x | t - i ≤ dot u x ∧ dot u x ≤ t + i} ⊆ K ∩ {x | t - j ≤ dot u x ∧ dot u x ≤ t + j} := by
    intro i j _ hij x hx
    have h3 : t - i ≤ dot u x ∧ dot u x ≤ t + i := hx.2
    have h4 : t - j ≤ dot u x ∧ dot u x ≤ t + j := ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact ⟨hx.1, h4⟩
  have h := tendsto_measure_biInter_gt (μ := volume)
    (s := fun r : ℝ => K ∩ {x | t - r ≤ dot u x ∧ dot u x ≤ t + r}) (a := (0:ℝ))
    (fun r _ => (hsm r).nullMeasurableSet) hmono ⟨1, one_pos, fin_inter hK.fin _⟩
  rw [hzero] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact h2

lemma hom_up {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) {t ε lam : ℝ}
    (hε0 : 0 < ε) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hlamb : lam * (b - t) = b - t - ε) :
    lam ^ 2 * volume.real (K ∩ {x | t - ε < dot u x ∧ dot u x ≤ t})
      ≤ volume.real (K ∩ {x | t < dot u x ∧ dot u x ≤ t + ε}) := by
  obtain ⟨p, hp, hpb⟩ := hK.hi
  apply hom_le (fin_inter hK.fin _) p lam
  intro x hx
  have hxK : x ∈ K := hx.1
  have hx12 : t - ε < dot u x ∧ dot u x ≤ t := hx.2
  obtain ⟨hx1, hx2⟩ := hx12
  have g1 : t < dot u (AffineMap.homothety p lam x) := by
    rw [dot_hom, hpb]
    have := mul_lt_mul_of_pos_left hx1 hlam0
    have := mul_le_mul_of_nonneg_right hlam1 hε0.le
    nlinarith
  have g2 : dot u (AffineMap.homothety p lam x) ≤ t + ε := by
    rw [dot_hom, hpb]
    have := mul_le_mul_of_nonneg_left hx2 hlam0.le
    nlinarith
  exact ⟨hom_mem hK.cvx hp hxK hlam0.le hlam1, ⟨g1, g2⟩⟩

lemma hom_dn {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) {t ε mu : ℝ}
    (hε0 : 0 < ε) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hmua : mu * (t - a) = t - a - ε) :
    mu ^ 2 * volume.real (K ∩ {x | t < dot u x ∧ dot u x ≤ t + ε})
      ≤ volume.real (K ∩ {x | t - ε < dot u x ∧ dot u x ≤ t}) := by
  obtain ⟨q, hq, hqa⟩ := hK.lo
  apply hom_le (fin_inter hK.fin _) q mu
  intro x hx
  have hxK : x ∈ K := hx.1
  have hx12 : t < dot u x ∧ dot u x ≤ t + ε := hx.2
  obtain ⟨hx1, hx2⟩ := hx12
  have g1 : t - ε < dot u (AffineMap.homothety q mu x) := by
    rw [dot_hom, hqa]
    have := mul_lt_mul_of_pos_left hx1 hmu0
    nlinarith
  have g2 : dot u (AffineMap.homothety q mu x) ≤ t := by
    rw [dot_hom, hqa]
    have := mul_le_mul_of_nonneg_left hx2 hmu0.le
    have := mul_le_mul_of_nonneg_right hmu1 hε0.le
    nlinarith
  exact ⟨hom_mem hK.cvx hq hxK hmu0.le hmu1, ⟨g1, g2⟩⟩

lemma arith_kink (Sp Sm V e1 lam mu : ℝ) (hSp : 0 ≤ Sp) (hSm : 0 ≤ Sm) (hV : Sp + Sm ≤ V)
    (he : 0 ≤ e1) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hm0 : 0 < mu) (hm1 : mu ≤ 1)
    (hle : 1 - lam ≤ e1) (hme : 1 - mu ≤ e1)
    (h1 : lam ^ 2 * Sm ≤ Sp) (h2 : mu ^ 2 * Sp ≤ Sm) : |Sp - Sm| ≤ 2 * e1 * V := by
  have hm2 : 1 - mu ^ 2 ≤ 2 * e1 := by nlinarith
  have hl2 : 1 - lam ^ 2 ≤ 2 * e1 := by nlinarith
  have hA := mul_le_mul_of_nonneg_right hm2 hSp
  have hB := mul_le_mul_of_nonneg_right hl2 hSm
  have hX : 2 * e1 * (Sp + Sm) ≤ 2 * e1 * V := mul_le_mul_of_nonneg_left hV (by positivity)
  have hY : 0 ≤ 2 * e1 * Sm := by positivity
  have hZ : 0 ≤ 2 * e1 * Sp := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma kink_int {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) {t : ℝ}
    (hat : a < t) (htb : t < b) :
    Tendsto (fun ε => Dk K u t ε / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (b - t) (t - a) := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; exact lt_min (by linarith) (by linarith)
  have hd1 : d ≤ b - t := by rw [hd]; exact min_le_left _ _
  have hd2 : d ≤ t - a := by rw [hd]; exact min_le_right _ _
  have hT' := (slab_tend hK hu t).const_mul (2 / d)
  rw [mul_zero] at hT'
  apply squeeze_zero_norm' _ hT'
  filter_upwards [Ioo_mem_nhdsGT hdpos] with ε hε
  obtain ⟨hε0, hεd⟩ := hε
  have hεb : ε < b - t := lt_of_lt_of_le hεd hd1
  have hεa : ε < t - a := lt_of_lt_of_le hεd hd2
  have hbt : 0 < b - t := by linarith
  have hta : 0 < t - a := by linarith
  have hSp : volume.real (K ∩ {x | t < dot u x ∧ dot u x ≤ t + ε}) = gg K u (t + ε) - gg K u t :=
    slab_eq hK.meas hK.fin u (by linarith)
  have hSm : volume.real (K ∩ {x | t - ε < dot u x ∧ dot u x ≤ t}) = gg K u t - gg K u (t - ε) :=
    slab_eq hK.meas hK.fin u (by linarith)
  have hSp0 : 0 ≤ volume.real (K ∩ {x | t < dot u x ∧ dot u x ≤ t + ε}) := measureReal_nonneg
  have hSm0 : 0 ≤ volume.real (K ∩ {x | t - ε < dot u x ∧ dot u x ≤ t}) := measureReal_nonneg
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 - ε / (b - t) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam, sub_pos, div_lt_one hbt]; exact hεb
  have hlam1 : lam ≤ 1 := by rw [hlam]; have := div_nonneg hε0.le hbt.le; linarith
  have hlamb : lam * (b - t) = b - t - ε := by rw [hlam]; field_simp
  obtain ⟨mu, hmu⟩ : ∃ mu : ℝ, mu = 1 - ε / (t - a) := ⟨_, rfl⟩
  have hmu0 : 0 < mu := by rw [hmu, sub_pos, div_lt_one hta]; exact hεa
  have hmu1 : mu ≤ 1 := by rw [hmu]; have := div_nonneg hε0.le hta.le; linarith
  have hmua : mu * (t - a) = t - a - ε := by rw [hmu]; field_simp
  have h1 := hom_up hK hε0 hlam0 hlam1 hlamb
  have h2 := hom_dn hK hε0 hmu0 hmu1 hmua
  have hV : gg K u (t + ε) - gg K u (t - ε)
      ≤ volume.real (K ∩ {x | t - ε ≤ dot u x ∧ dot u x ≤ t + ε}) := by
    rw [← slab_eq hK.meas hK.fin u (by linarith : t - ε ≤ t + ε)]
    apply measureReal_mono _ (fin_inter hK.fin _)
    intro x hx
    have h3 : t - ε < dot u x ∧ dot u x ≤ t + ε := hx.2
    have h4 : t - ε ≤ dot u x ∧ dot u x ≤ t + ε := ⟨h3.1.le, h3.2⟩
    exact ⟨hx.1, h4⟩
  have he1a : 1 - mu ≤ ε / d := by
    have : 1 - mu = ε / (t - a) := by rw [hmu]; ring
    rw [this]
    exact div_le_div_of_nonneg_left hε0.le hdpos hd2
  have he1b : 1 - lam ≤ ε / d := by
    have : 1 - lam = ε / (b - t) := by rw [hlam]; ring
    rw [this]
    exact div_le_div_of_nonneg_left hε0.le hdpos hd1
  have he10 : 0 ≤ ε / d := div_nonneg hε0.le hdpos.le
  have hDk : Dk K u t ε = volume.real (K ∩ {x | t < dot u x ∧ dot u x ≤ t + ε})
      - volume.real (K ∩ {x | t - ε < dot u x ∧ dot u x ≤ t}) := by
    unfold Dk; linarith
  have key := arith_kink _ _ (volume.real (K ∩ {x | t - ε ≤ dot u x ∧ dot u x ≤ t + ε})) (ε / d)
    lam mu hSp0 hSm0 (by linarith) he10 hlam0 hlam1 hmu0 hmu1 he1b he1a h1 h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hε0, div_le_iff₀ hε0, hDk]
  have he : 2 / d * volume.real (K ∩ {x | t - ε ≤ dot u x ∧ dot u x ≤ t + ε}) * ε
      = 2 * (ε / d) * volume.real (K ∩ {x | t - ε ≤ dot u x ∧ dot u x ≤ t + ε}) := by ring
  rw [he]
  exact key

lemma kink_all {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) {t : ℝ}
    (hta : t ≠ a) (htb : t ≠ b) :
    Tendsto (fun ε => Dk K u t ε / ε) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_gt_of_ne hta with h | h
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with ε hε
    show (0:ℝ) = Dk K u t ε / ε
    unfold Dk
    rw [gg_lo hK hu (by linarith [hε.2] : t + ε ≤ a), gg_lo hK hu (by linarith [hε.1] : t - ε ≤ a),
      gg_lo hK hu h.le]
    simp
  · rcases lt_or_gt_of_ne htb with h' | h'
    · exact kink_int hK hu h h'
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h')] with ε hε
      show (0:ℝ) = Dk K u t ε / ε
      unfold Dk
      rw [gg_hi hK (by linarith [hε.1] : b ≤ t + ε), gg_hi hK (by linarith [hε.2] : b ≤ t - ε),
        gg_hi hK h'.le]
      ring

lemma kink_sum {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0)
    (hab : a < b) (T : Finset ℝ) (haT : a ∈ T) (hbT : b ∈ T) :
    Tendsto (fun ε => (∑ t ∈ T, Dk K u t ε
      - (gg K u (a + ε) + gg K u (b - ε) - volume.real K)) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hbT' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.ne', hbT⟩
  have h0 : Tendsto (fun ε => ∑ t ∈ (T.erase a).erase b, Dk K u t ε / ε) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_finset_sum ((T.erase a).erase b) (f := fun t ε => Dk K u t ε / ε)
      (a := fun _ => (0:ℝ)) (x := 𝓝[>] 0)
      (fun t ht => kink_all hK hu (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        (Finset.mem_erase.mp ht).1)
    simpa using h
  refine Tendsto.congr' ?_ h0
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have e1 : Dk K u a ε = gg K u (a + ε) := by
    unfold Dk; rw [gg_lo hK hu (by linarith : a - ε ≤ a), gg_lo hK hu le_rfl]; ring
  have e2 : Dk K u b ε = gg K u (b - ε) - volume.real K := by
    unfold Dk; rw [gg_hi hK (by linarith : b ≤ b + ε), gg_hi hK le_rfl]; ring
  rw [← Finset.add_sum_erase T _ haT, ← Finset.add_sum_erase (T.erase a) _ hbT', ← Finset.sum_div,
    e1, e2]
  ring

lemma lt_eq_gg {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) (s : ℝ) :
    volume.real (K ∩ {x | dot u x < s}) = gg K u s := by
  apply le_antisymm
  · refine measureReal_mono ?_ (fin_inter hK.fin _)
    intro x hx
    have h1 : dot u x < s := hx.2
    have h2 : dot u x ≤ s := h1.le
    exact ⟨hx.1, h2⟩
  · have hsub : K ∩ {x | dot u x ≤ s} ⊆ (K ∩ {x | dot u x < s}) ∪ {x | dot u x = s} := by
      rintro x ⟨hx, h⟩
      have h' : dot u x ≤ s := h
      rcases lt_or_eq_of_le h' with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr h1
    have hfinU : volume ((K ∩ {x | dot u x < s}) ∪ {x | dot u x = s}) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (measure_union_le _ _)
      rw [null_hyp u hu s, add_zero]
      exact fin_inter hK.fin _
    have hz : volume.real {x : ℝ × ℝ | dot u x = s} = 0 := by
      simp [measureReal_def, null_hyp u hu s]
    calc gg K u s ≤ volume.real ((K ∩ {x | dot u x < s}) ∪ {x | dot u x = s}) :=
          measureReal_mono hsub hfinU
      _ ≤ volume.real (K ∩ {x | dot u x < s}) + volume.real {x | dot u x = s} :=
          measureReal_union_le _ _
      _ = volume.real (K ∩ {x | dot u x < s}) := by rw [hz, add_zero]

lemma gt_eq {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (s : ℝ) :
    volume.real (K ∩ {x | s < dot u x}) = volume.real K - gg K u s := by
  have hU : K = (K ∩ {x | dot u x ≤ s}) ∪ (K ∩ {x | s < dot u x}) := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt (dot u x) s with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (K ∩ {x | dot u x ≤ s}) (K ∩ {x | s < dot u x}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    have h1' : dot u x ≤ s := h1
    have h2' : s < dot u x := h2
    exact absurd h1' (not_le.mpr h2')
  have key := measureReal_union hd (hK.meas.inter (meas_gt u s)) (fin_inter hK.fin _)
    (fin_inter hK.fin _)
  rw [← hU] at key
  unfold gg
  linarith

lemma tp_eq {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0) (s : ℝ) :
    tp K u s = volume.real K - gg K u s := by
  have hU : K = (K ∩ {x | dot u x < s}) ∪ (K ∩ {x | s ≤ dot u x}) := by
    ext x
    constructor
    · intro hx
      rcases lt_or_ge (dot u x) s with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (K ∩ {x | dot u x < s}) (K ∩ {x | s ≤ dot u x}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    have h1' : dot u x < s := h1
    have h2' : s ≤ dot u x := h2
    exact absurd h1' (not_lt.mpr h2')
  have key := measureReal_union hd (hK.meas.inter (meas_ge u s)) (fin_inter hK.fin _)
    (fin_inter hK.fin _)
  rw [← hU, lt_eq_gg hK hu] at key
  unfold tp
  linarith

lemma sym_zero {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0)
    (c : ℝ × ℝ) (hsym : ∀ x ∈ K, (2:ℝ) • c - x ∈ K) (ε : ℝ) :
    gg K u (a + ε) + gg K u (b - ε) - volume.real K = 0 := by
  obtain ⟨q, hq, hqa⟩ := hK.lo
  obtain ⟨p, hp, hpb⟩ := hK.hi
  have hdot : ∀ x, dot u ((2:ℝ) • c - x) = 2 * dot u c - dot u x := by
    intro x; simp [dot]; ring
  have hm : 2 * dot u c = a + b := by
    have h1 := hK.bd _ (hsym q hq)
    have h2 := hK.bd _ (hsym p hp)
    rw [hdot] at h1 h2
    linarith [h1.2, h2.1]
  have hneg : ∀ x, AffineMap.homothety c (-1:ℝ) x = (2:ℝ) • c - x := by
    intro x; rw [hom_eq]; ext <;> simp <;> ring
  have h1 : volume.real (K ∩ {x | b - ε < dot u x}) ≤ volume.real (K ∩ {x | dot u x < a + ε}) := by
    have h := hom_le (A := K ∩ {x | b - ε < dot u x}) (B := K ∩ {x | dot u x < a + ε})
      (fin_inter hK.fin _) c (-1) (by
        rintro x ⟨hx, h⟩
        rw [hneg]
        refine ⟨hsym x hx, ?_⟩
        show dot u _ < _
        rw [hdot]
        have h' : b - ε < dot u x := h
        linarith)
    simpa using h
  have h2 : volume.real (K ∩ {x | dot u x < a + ε}) ≤ volume.real (K ∩ {x | b - ε < dot u x}) := by
    have h := hom_le (A := K ∩ {x | dot u x < a + ε}) (B := K ∩ {x | b - ε < dot u x})
      (fin_inter hK.fin _) c (-1) (by
        rintro x ⟨hx, h⟩
        rw [hneg]
        refine ⟨hsym x hx, ?_⟩
        show _ < dot u _
        rw [hdot]
        have h' : dot u x < a + ε := h
        linarith)
    simpa using h
  have h3 := gt_eq hK (b - ε)
  have h4 := lt_eq_gg hK hu (a + ε)
  linarith

lemma add_meas {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (hQm : ∀ i, MeasurableSet (Q i))
    (hQf : ∀ i, volume (Q i) ≠ ⊤) (hnull : ∀ i j, i ≠ j → volume (Q i ∩ Q j) = 0)
    (H : Set (ℝ × ℝ)) (hH : MeasurableSet H) :
    volume.real ((⋃ i, Q i) ∩ H) = ∑ i, volume.real (Q i ∩ H) := by
  rw [iUnion_inter, measureReal_def, measure_iUnion₀, tsum_fintype, ENNReal.toReal_sum]
  · rfl
  · intro i _
    exact fin_inter (hQf i) H
  · intro i j hij
    exact measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) (hnull i j hij)
  · intro i
    exact ((hQm i).inter hH).nullMeasurableSet

lemma main_R {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (P : Set (ℝ × ℝ)) (hP : P = ⋃ i, Q i)
    (u : ℝ × ℝ) (hu : u ≠ 0) (a b : ℝ) (hPb : Body P u a b) (hab : a < b)
    (al be : Fin n → ℝ) (hQb : ∀ i, Body (Q i) u (al i) (be i)) (hlt : ∀ i, al i < be i)
    (cs : Fin n → ℝ × ℝ) (hsym : ∀ i, ∀ x ∈ Q i, (2:ℝ) • cs i - x ∈ Q i)
    (hnull : ∀ i j, i ≠ j → volume (Q i ∩ Q j) = 0) :
    Tendsto (fun ε => (gg P u (a + ε) + gg P u (b - ε) - volume.real P) / ε) (𝓝[>] 0) (𝓝 0) := by
  have hadd : ∀ t, gg P u t = ∑ i, gg (Q i) u t := by
    intro t
    unfold gg
    rw [hP]
    exact add_meas Q (fun i => (hQb i).meas) (fun i => (hQb i).fin) hnull _ (meas_le u t)
  let T : Finset ℝ := insert a (insert b (Finset.univ.image al ∪ Finset.univ.image be))
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have halT : ∀ i, al i ∈ T := by intro i; simp [T]
  have hbeT : ∀ i, be i ∈ T := by intro i; simp [T]
  have hPt := kink_sum hPb hu hab T haT hbT
  have hQt : ∀ i, Tendsto (fun ε => (∑ t ∈ T, Dk (Q i) u t ε) / ε) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h := kink_sum (hQb i) hu (hlt i) T (halT i) (hbeT i)
    have h' : (fun ε => (∑ t ∈ T, Dk (Q i) u t ε
        - (gg (Q i) u (al i + ε) + gg (Q i) u (be i - ε) - volume.real (Q i))) / ε)
        = fun ε => (∑ t ∈ T, Dk (Q i) u t ε) / ε := by
      funext ε
      rw [sym_zero (hQb i) hu (cs i) (hsym i) ε, sub_zero]
    rw [h'] at h
    exact h
  have hsum := tendsto_finset_sum Finset.univ (fun i _ => hQt i)
  have h3 := hsum.sub hPt
  have hz : (∑ _i : Fin n, (0:ℝ)) - 0 = 0 := by simp
  rw [hz] at h3
  refine Tendsto.congr ?_ h3
  intro ε
  have hD : ∑ t ∈ T, Dk P u t ε = ∑ i, ∑ t ∈ T, Dk (Q i) u t ε := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    unfold Dk
    rw [hadd, hadd, hadd]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hD, ← Finset.sum_div]
  ring

lemma main_R' {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (P : Set (ℝ × ℝ)) (hP : P = ⋃ i, Q i)
    (u : ℝ × ℝ) (hu : u ≠ 0) (a b : ℝ) (hPb : Body P u a b) (hab : a < b)
    (al be : Fin n → ℝ) (hQb : ∀ i, Body (Q i) u (al i) (be i)) (hlt : ∀ i, al i < be i)
    (cs : Fin n → ℝ × ℝ) (hsym : ∀ i, ∀ x ∈ Q i, (2:ℝ) • cs i - x ∈ Q i)
    (hnull : ∀ i j, i ≠ j → volume (Q i ∩ Q j) = 0) :
    Tendsto (fun ε => (tp P (-u) (-a - ε) - tp P u (b - ε)) / ε) (𝓝[>] 0) (𝓝 0) := by
  refine Tendsto.congr ?_ (main_R Q P hP u hu a b hPb hab al be hQb hlt cs hsym hnull)
  intro ε
  rw [tp_eq hPb hu]
  have h : tp P (-u) (-a - ε) = gg P u (a + ε) := by
    unfold tp gg
    congr 1
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, dot_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [h]
  ring

end Zon

namespace Zon

lemma rect_vol (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Icc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

lemma hull_fin (S : Finset (ℝ × ℝ)) : volume (convexHull ℝ (S : Set (ℝ × ℝ))) ≠ ⊤ :=
  (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).measure_lt_top.ne

lemma PL_upper (S : Finset (ℝ × ℝ)) (b q1 q2 : ℝ) (hb : ∀ s ∈ S, s.1 ≤ b)
    (hq : ∀ s ∈ S, s.1 = b → q1 ≤ s.2 ∧ s.2 ≤ q2) (hq12 : q1 ≤ q2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      volume.real (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1}) / ε
        ≤ (q2 - q1) + 2 * C * ε := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ s ∈ S, (|s.2 - q2| + |q1 - s.2|) / (b - s.1) := ⟨_, rfl⟩
  have hterm : ∀ s ∈ S, 0 ≤ (|s.2 - q2| + |q1 - s.2|) / (b - s.1) := by
    intro s hs
    exact div_nonneg (by positivity) (by linarith [hb s hs])
  have hC0 : 0 ≤ C := by rw [hC]; exact Finset.sum_nonneg hterm
  have hCs : ∀ s ∈ S, s.2 - q2 ≤ C * (b - s.1) ∧ q1 - s.2 ≤ C * (b - s.1) := by
    intro s hs
    rcases eq_or_lt_of_le (hb s hs) with h | h
    · have := hq s hs h
      rw [h, sub_self, mul_zero]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · have hpos : 0 < b - s.1 := by linarith
      have h1 : (|s.2 - q2| + |q1 - s.2|) / (b - s.1) ≤ C := by
        rw [hC]
        exact Finset.single_le_sum (f := fun s : ℝ × ℝ => (|s.2 - q2| + |q1 - s.2|) / (b - s.1))
          hterm hs
      have h2 : |s.2 - q2| + |q1 - s.2| ≤ C * (b - s.1) := by
        rw [div_le_iff₀ hpos] at h1
        exact h1
      have h3 := le_abs_self (s.2 - q2)
      have h4 := le_abs_self (q1 - s.2)
      have h5 := abs_nonneg (s.2 - q2)
      have h6 := abs_nonneg (q1 - s.2)
      exact ⟨by linarith, by linarith⟩
  have hsub1 : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | C * x.1 + 1 * x.2 ≤ q2 + C * b} := by
    apply convexHull_min _ (cvx_half _ _ _)
    intro s hs
    have h := (hCs s hs).1
    show C * s.1 + 1 * s.2 ≤ q2 + C * b
    linarith
  have hsub2 : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | C * x.1 + (-1) * x.2 ≤ C * b - q1} := by
    apply convexHull_min _ (cvx_half _ _ _)
    intro s hs
    have h := (hCs s hs).2
    show C * s.1 + (-1) * s.2 ≤ C * b - q1
    linarith
  have hsub3 : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | 1 * x.1 + 0 * x.2 ≤ b} := by
    apply convexHull_min _ (cvx_half _ _ _)
    intro s hs
    have h := hb s hs
    show 1 * s.1 + 0 * s.2 ≤ b
    linarith
  refine ⟨C, hC0, ?_⟩
  intro ε hε
  have hCε : 0 ≤ C * ε := mul_nonneg hC0 hε.le
  have hsub : convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1}
      ⊆ Icc (b - ε) b ×ˢ Icc (q1 - C * ε) (q2 + C * ε) := by
    intro x hx
    have hx1 : b - ε ≤ x.1 := hx.2
    have e1 : C * x.1 + 1 * x.2 ≤ q2 + C * b := hsub1 hx.1
    have e2 : C * x.1 + (-1) * x.2 ≤ C * b - q1 := hsub2 hx.1
    have e3 : 1 * x.1 + 0 * x.2 ≤ b := hsub3 hx.1
    have e4 := mul_le_mul_of_nonneg_left hx1 hC0
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    refine ⟨⟨hx1, by linarith⟩, by nlinarith, by nlinarith⟩
  have hfin : volume (Icc (b - ε) b ×ˢ Icc (q1 - C * ε) (q2 + C * ε)) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have h1 := measureReal_mono hsub hfin
  rw [rect_vol _ _ _ _ (by linarith) (by linarith)] at h1
  rw [div_le_iff₀ hε]
  nlinarith

lemma PL_lower (S : Finset (ℝ × ℝ)) (b q1 q2 : ℝ)
    (h1 : (b, q1) ∈ S) (h2 : (b, q2) ∈ S) (hq12 : q1 ≤ q2)
    (s0 : ℝ × ℝ) (hs0 : s0 ∈ S) (hs0b : s0.1 < b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ε < b - s0.1 →
      (q2 - q1) - 2 * c * ε
        ≤ volume.real (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1}) / ε := by
  have hδ : 0 < b - s0.1 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|s0.2 - q1| + |s0.2 - q2|) / (b - s0.1) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by positivity) hδ.le
  refine ⟨c, hc0, ?_⟩
  intro ε hε hεδ
  rw [le_div_iff₀ hε]
  have hvol0 : 0 ≤ volume.real (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1}) :=
    measureReal_nonneg
  by_cases hval : q1 + c * ε ≤ q2 - c * ε
  · have hsub : Icc (b - ε) b ×ˢ Icc (q1 + c * ε) (q2 - c * ε)
        ⊆ convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1} := by
      intro x hx
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hx
      obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hx
      have hxs : x ∈ {x : ℝ × ℝ | b - ε ≤ x.1} := hx1
      refine ⟨?_, hxs⟩
      obtain ⟨w0, hw0⟩ : ∃ w0 : ℝ, w0 = (b - x.1) / (b - s0.1) := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε / (b - s0.1) := ⟨_, rfl⟩
      have hw0nn : 0 ≤ w0 := by rw [hw0]; exact div_nonneg (by linarith) hδ.le
      have hw0e : w0 ≤ e := by
        rw [hw0, he]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have he1 : e < 1 := by rw [he, div_lt_one hδ]; exact hεδ
      have hwδ : w0 * (b - s0.1) = b - x.1 := by rw [hw0]; field_simp
      have hce : c * ε = (|s0.2 - q1| + |s0.2 - q2|) * e := by rw [hc, he]; ring
      have hpos : 0 < 1 - w0 := by linarith
      have a1 := mul_le_mul_of_nonneg_left (le_abs_self (s0.2 - q1)) hw0nn
      have a2 := mul_le_mul_of_nonneg_right hw0e (abs_nonneg (s0.2 - q1))
      have a3 := mul_le_mul_of_nonneg_left (neg_le_abs (s0.2 - q2)) hw0nn
      have a4 := mul_le_mul_of_nonneg_right hw0e (abs_nonneg (s0.2 - q2))
      have a5 : 0 ≤ e * |s0.2 - q2| := mul_nonneg (le_trans hw0nn hw0e) (abs_nonneg _)
      have a6 : 0 ≤ e * |s0.2 - q1| := mul_nonneg (le_trans hw0nn hw0e) (abs_nonneg _)
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x.2 - w0 * s0.2) / (1 - w0) := ⟨_, rfl⟩
      have hyeq : (1 - w0) * y = x.2 - w0 * s0.2 := by rw [hy]; field_simp
      have hyq1 : q1 ≤ y := by
        rw [hy, le_div_iff₀ hpos]
        nlinarith
      have hyq2 : y ≤ q2 := by
        rw [hy, div_le_iff₀ hpos]
        nlinarith
      have hY : (b, y) ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
        apply segment_subset_convexHull h1 h2
        rw [← Prod.image_mk_segment_right, segment_eq_Icc hq12]
        exact ⟨y, ⟨hyq1, hyq2⟩, rfl⟩
      have hs0H : s0 ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := subset_convexHull ℝ _ hs0
      have hmem := (convex_convexHull ℝ (S : Set (ℝ × ℝ))).add_smul_sub_mem hY hs0H
        (t := w0) ⟨hw0nn, by linarith⟩
      have hxeq : x = (b, y) + w0 • (s0 - (b, y)) := by
        apply Prod.ext
        · show x.1 = b + w0 * (s0.1 - b)
          linear_combination hwδ
        · show x.2 = y + w0 * (s0.2 - y)
          linear_combination (-1 : ℝ) * hyeq
      rw [hxeq]
      exact hmem
    have h3 := measureReal_mono hsub (fin_inter (hull_fin S) _)
    rw [rect_vol _ _ _ _ (by linarith) hval] at h3
    nlinarith
  · have h5 : (q2 - q1) - 2 * c * ε < 0 := by linarith
    nlinarith

lemma PL (S : Finset (ℝ × ℝ)) (b q1 q2 : ℝ) (hb : ∀ s ∈ S, s.1 ≤ b)
    (h1 : (b, q1) ∈ S) (h2 : (b, q2) ∈ S)
    (hq : ∀ s ∈ S, s.1 = b → q1 ≤ s.2 ∧ s.2 ≤ q2)
    (s0 : ℝ × ℝ) (hs0 : s0 ∈ S) (hs0b : s0.1 < b) :
    Tendsto (fun ε => volume.real (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | b - ε ≤ x.1}) / ε)
      (𝓝[>] 0) (𝓝 (q2 - q1)) := by
  have hq12 : q1 ≤ q2 := (hq _ h1 rfl).2
  obtain ⟨C, hC0, hup⟩ := PL_upper S b q1 q2 hb hq hq12
  obtain ⟨c, hc0, hlow⟩ := PL_lower S b q1 q2 h1 h2 hq12 s0 hs0 hs0b
  have hδ : 0 < b - s0.1 := by linarith
  have t1 : Tendsto (fun ε : ℝ => (q2 - q1) - 2 * c * ε) (𝓝[>] 0) (𝓝 (q2 - q1)) := by
    have hcont : Continuous (fun ε : ℝ => (q2 - q1) - 2 * c * ε) := by fun_prop
    have := hcont.tendsto 0
    simp only [mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun ε : ℝ => (q2 - q1) + 2 * C * ε) (𝓝[>] 0) (𝓝 (q2 - q1)) := by
    have hcont : Continuous (fun ε : ℝ => (q2 - q1) + 2 * C * ε) := by fun_prop
    have := hcont.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact hlow ε hε.1 hε.2
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hup ε hε

noncomputable def Lmap (u w : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (dot u x, dot w x)
  map_add' x y := by
    apply Prod.ext
    · show dot u (x + y) = dot u x + dot u y
      exact dot_add_r u x y
    · show dot w (x + y) = dot w x + dot w y
      exact dot_add_r w x y
  map_smul' r x := by
    apply Prod.ext
    · show u.1 * (r * x.1) + u.2 * (r * x.2) = r * (u.1 * x.1 + u.2 * x.2)
      ring
    · show w.1 * (r * x.1) + w.2 * (r * x.2) = r * (w.1 * x.1 + w.2 * x.2)
      ring

lemma Lmap_apply (u w x : ℝ × ℝ) : Lmap u w x = (dot u x, dot w x) := rfl

lemma Lmap_neg (u w : ℝ × ℝ) : Lmap (-u) (-w) = (-1 : ℝ) • Lmap u w := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · show dot (-u) x = (-1 : ℝ) * dot u x
    rw [dot_neg]; ring
  · show dot (-w) x = (-1 : ℝ) * dot w x
    rw [dot_neg]; ring

lemma det_neg_eq (u w : ℝ × ℝ) :
    LinearMap.det (Lmap (-u) (-w)) = LinearMap.det (Lmap u w) := by
  rw [Lmap_neg, LinearMap.det_smul]
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfr]
  ring

lemma PLT (S : Finset (ℝ × ℝ)) (u w : ℝ × ℝ) (β : ℝ) (hβ : ∀ s ∈ S, dot u s ≤ β)
    (s1 s2 : ℝ × ℝ) (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (h1 : dot u s1 = β) (h2 : dot u s2 = β)
    (hq : ∀ s ∈ S, dot u s = β → dot w s1 ≤ dot w s ∧ dot w s ≤ dot w s2)
    (s0 : ℝ × ℝ) (hs0 : s0 ∈ S) (hs0b : dot u s0 < β) :
    Tendsto (fun ε => |LinearMap.det (Lmap u w)| * tp (convexHull ℝ (S : Set (ℝ × ℝ))) u (β - ε) / ε)
      (𝓝[>] 0) (𝓝 (dot w s2 - dot w s1)) := by
  classical
  have key := PL (S.image (Lmap u w)) β (dot w s1) (dot w s2)
    (by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
      exact hβ z hz)
    (Finset.mem_image.mpr ⟨s1, hs1, by rw [Lmap_apply, h1]⟩)
    (Finset.mem_image.mpr ⟨s2, hs2, by rw [Lmap_apply, h2]⟩)
    (by
      intro s hs hsb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
      exact hq z hz hsb)
    (Lmap u w s0) (Finset.mem_image.mpr ⟨s0, hs0, rfl⟩) hs0b
  refine Tendsto.congr ?_ key
  intro ε
  congr 1
  have hset : convexHull ℝ ((S.image (Lmap u w) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩ {x | β - ε ≤ x.1}
      = Lmap u w '' (convexHull ℝ (S : Set (ℝ × ℝ)) ∩ {x | β - ε ≤ dot u x}) := by
    rw [Finset.coe_image, ← LinearMap.image_convexHull]
    have hpre : {x : ℝ × ℝ | β - ε ≤ dot u x} = Lmap u w ⁻¹' {x : ℝ × ℝ | β - ε ≤ x.1} := rfl
    rw [hpre, Set.image_inter_preimage]
  rw [hset, measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Zon

namespace Zon

noncomputable def hh (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ℝ := S.sup' hS (dot u)

noncomputable def kk (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ℝ :=
  hh S hS u - hh S hS (-u)

lemma dot_add_l (u v x : ℝ × ℝ) : dot (u + v) x = dot u x + dot v x := by
  simp [dot]; ring

lemma dot_sub_l (u v x : ℝ × ℝ) : dot (u - v) x = dot u x - dot v x := by
  simp [dot]; ring

lemma dot_smul_l (t : ℝ) (u x : ℝ × ℝ) : dot (t • u) x = t * dot u x := by
  simp [dot]; ring

lemma le_hh (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) {s : ℝ × ℝ} (hs : s ∈ S) :
    dot u s ≤ hh S hS u := Finset.le_sup' (dot u) hs

lemma hh_le (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) {c : ℝ}
    (h : ∀ s ∈ S, dot u s ≤ c) : hh S hS u ≤ c := Finset.sup'_le hS _ h

lemma ex_hh (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) : ∃ s ∈ S, dot u s = hh S hS u := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' hS (dot u)
  exact ⟨s, hs, h.symm⟩

lemma hull_le (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (S : Set (ℝ × ℝ))) : dot u x ≤ hh S hS u := by
  have hsub : convexHull ℝ (S : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | u.1 * x.1 + u.2 * x.2 ≤ hh S hS u} := by
    apply convexHull_min _ (cvx_half _ _ _)
    intro s hs
    show u.1 * s.1 + u.2 * s.2 ≤ hh S hS u
    exact le_hh S hS u hs
  have h : u.1 * x.1 + u.2 * x.2 ≤ hh S hS u := hsub hx
  exact h

lemma body_hull (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u : ℝ × ℝ) :
    Body (convexHull ℝ (S : Set (ℝ × ℝ))) u (-(hh S hS (-u))) (hh S hS u) := by
  refine ⟨(Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed.measurableSet,
    convex_convexHull ℝ _, hull_fin S, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqe⟩ := ex_hh S hS (-u)
    refine ⟨q, subset_convexHull ℝ _ hq, ?_⟩
    rw [← hqe, dot_neg]; ring
  · obtain ⟨p, hp, hpe⟩ := ex_hh S hS u
    exact ⟨p, subset_convexHull ℝ _ hp, hpe⟩
  · intro x hx
    have h1 := hull_le S hS (-u) hx
    rw [dot_neg] at h1
    exact ⟨by linarith, hull_le S hS u hx⟩

lemma lt_of_int {K : Set (ℝ × ℝ)} {u : ℝ × ℝ} {a b : ℝ} (hK : Body K u a b) (hu : u ≠ 0)
    (hi : (interior K).Nonempty) : a < b := by
  by_contra h
  have hba : b ≤ a := not_lt.mp h
  have hsub : K ⊆ {x : ℝ × ℝ | dot u x = a} := by
    intro x hx
    have h3 := hK.bd x hx
    show dot u x = a
    exact le_antisymm (by linarith [h3.2]) h3.1
  have h0 : volume K = 0 := measure_mono_null hsub (null_hyp u hu a)
  have h1 : 0 < volume (interior K) := isOpen_interior.measure_pos volume hi
  have h2 := measure_mono (μ := volume) (interior_subset (s := K))
  rw [h0] at h2
  exact absurd h1 (not_lt.mpr h2)

lemma ex_arg (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u w : ℝ × ℝ) :
    ∃ s1 ∈ S, ∃ s2 ∈ S, dot u s1 = hh S hS u ∧ dot u s2 = hh S hS u ∧
      ∀ s ∈ S, dot u s = hh S hS u → dot w s1 ≤ dot w s ∧ dot w s ≤ dot w s2 := by
  classical
  obtain ⟨s, hs, hse⟩ := ex_hh S hS u
  have hne : (S.filter (fun s => dot u s = hh S hS u)).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨hs, hse⟩⟩
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image _ (dot w) hne
  obtain ⟨s2, hs2, hmax⟩ := Finset.exists_max_image _ (dot w) hne
  rw [Finset.mem_filter] at hs1 hs2
  refine ⟨s1, hs1.1, s2, hs2.1, hs1.2, hs2.2, ?_⟩
  intro z hz hze
  have hzf : z ∈ S.filter (fun s => dot u s = hh S hS u) := Finset.mem_filter.mpr ⟨hz, hze⟩
  exact ⟨hmin z hzf, hmax z hzf⟩

lemma weq (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (RH : ∀ u : ℝ × ℝ, u ≠ 0 → Tendsto (fun ε =>
        (tp (convexHull ℝ (S : Set (ℝ × ℝ))) (-u) (hh S hS (-u) - ε)
        - tp (convexHull ℝ (S : Set (ℝ × ℝ))) u (hh S hS u - ε)) / ε) (𝓝[>] 0) (𝓝 0))
    (hlt : ∀ u : ℝ × ℝ, u ≠ 0 → -(hh S hS (-u)) < hh S hS u)
    (u w s1 s2 t1 t2 : ℝ × ℝ) (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (ht1 : t1 ∈ S) (ht2 : t2 ∈ S)
    (es1 : dot u s1 = hh S hS u) (es2 : dot u s2 = hh S hS u)
    (et1 : dot (-u) t1 = hh S hS (-u)) (et2 : dot (-u) t2 = hh S hS (-u))
    (hs : ∀ s ∈ S, dot u s = hh S hS u → dot w s1 ≤ dot w s ∧ dot w s ≤ dot w s2)
    (ht : ∀ s ∈ S, dot (-u) s = hh S hS (-u) → dot w t1 ≤ dot w s ∧ dot w s ≤ dot w t2) :
    dot w s2 - dot w s1 = dot w t2 - dot w t1 := by
  by_cases hu : u = 0
  · subst hu
    rw [neg_zero] at et1 et2 ht
    have a1 := hs t1 ht1 et1
    have a2 := hs t2 ht2 et2
    have b1 := ht s1 hs1 es1
    have b2 := ht s2 hs2 es2
    linarith [a1.1, a2.2, b1.1, b2.2]
  · have hlt' := hlt u hu
    have e1 : dot u t1 < hh S hS u := by rw [dot_neg] at et1; linarith
    have e2 : dot (-u) s1 < hh S hS (-u) := by rw [dot_neg]; linarith
    have A := PLT S u w (hh S hS u) (fun s hs' => le_hh S hS u hs') s1 s2 hs1 hs2 es1 es2 hs
      t1 ht1 e1
    have B := PLT S (-u) (-w) (hh S hS (-u)) (fun s hs' => le_hh S hS (-u) hs') t2 t1 ht2 ht1
      et2 et1
      (by
        intro s hs' he
        have h3 := ht s hs' he
        rw [dot_neg, dot_neg, dot_neg]
        exact ⟨by linarith [h3.2], by linarith [h3.1]⟩)
      s1 hs1 e2
    rw [det_neg_eq] at B
    have R := (RH u hu).const_mul |LinearMap.det (Lmap u w)|
    rw [mul_zero] at R
    have BA := B.sub A
    have BA' : Tendsto (fun ε => |LinearMap.det (Lmap u w)| *
        ((tp (convexHull ℝ (S : Set (ℝ × ℝ))) (-u) (hh S hS (-u) - ε)
        - tp (convexHull ℝ (S : Set (ℝ × ℝ))) u (hh S hS u - ε)) / ε)) (𝓝[>] 0)
        (𝓝 (dot (-w) t1 - dot (-w) t2 - (dot w s2 - dot w s1))) := by
      refine Tendsto.congr ?_ BA
      intro ε
      ring
    have h := tendsto_nhds_unique BA' R
    rw [dot_neg, dot_neg] at h
    linarith

lemma hloc (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (u0 w : ℝ × ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s1 ∈ S, ∀ s2 ∈ S,
      dot u0 s1 = hh S hS u0 → dot u0 s2 = hh S hS u0 →
      (∀ s ∈ S, dot u0 s = hh S hS u0 → dot w s1 ≤ dot w s ∧ dot w s ≤ dot w s2) →
      ∀ τ : ℝ, 0 ≤ τ → τ < r →
        hh S hS (u0 + τ • w) = hh S hS u0 + τ * dot w s2 ∧
        hh S hS (u0 - τ • w) = hh S hS u0 - τ * dot w s1 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s ∈ S, |dot w s| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hMs : ∀ s ∈ S, |dot w s| ≤ M := by
    intro s hs
    rw [hM]
    exact Finset.single_le_sum (f := fun s => |dot w s|) (fun _ _ => abs_nonneg _) hs
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ S, dot u0 s ≠ hh S hS u0 → dot u0 s ≤ hh S hS u0 - δ := by
    by_cases hF : (S.filter (fun s => dot u0 s ≠ hh S hS u0)).Nonempty
    · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (dot u0) hF
      rw [Finset.mem_filter] at hz
      refine ⟨hh S hS u0 - dot u0 z, ?_, ?_⟩
      · have h3 := le_hh S hS u0 hz.1
        rcases lt_or_eq_of_le h3 with h | h
        · linarith
        · exact absurd h hz.2
      · intro s hs hne
        have h3 := hmax s (Finset.mem_filter.mpr ⟨hs, hne⟩)
        linarith
    · refine ⟨1, one_pos, ?_⟩
      intro s hs hne
      exact absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hne⟩⟩ hF
  have hpos : 0 < 2 * M + 1 := by linarith
  refine ⟨δ / (2 * M + 1), div_pos hδ hpos, ?_⟩
  intro s1 hs1 s2 hs2 e1 e2 hq τ hτ0 hτr
  have hτ : 2 * τ * M ≤ δ := by
    rw [lt_div_iff₀ hpos] at hτr
    nlinarith
  have habs : ∀ s ∈ S, -M ≤ dot w s ∧ dot w s ≤ M := fun s hs => abs_le.mp (hMs s hs)
  constructor
  · apply le_antisymm
    · apply hh_le
      intro s hs
      rw [dot_add_l, dot_smul_l]
      by_cases hse : dot u0 s = hh S hS u0
      · have h3 := mul_le_mul_of_nonneg_left (hq s hs hse).2 hτ0
        linarith
      · have g := hgap s hs hse
        have b1 := mul_le_mul_of_nonneg_left (habs s hs).2 hτ0
        have b2 := mul_le_mul_of_nonneg_left (habs s2 hs2).1 hτ0
        nlinarith
    · have h3 := le_hh S hS (u0 + τ • w) hs2
      rw [dot_add_l, dot_smul_l, e2] at h3
      exact h3
  · apply le_antisymm
    · apply hh_le
      intro s hs
      rw [dot_sub_l, dot_smul_l]
      by_cases hse : dot u0 s = hh S hS u0
      · have h3 := mul_le_mul_of_nonneg_left (hq s hs hse).1 hτ0
        linarith
      · have g := hgap s hs hse
        have b1 := mul_le_mul_of_nonneg_left (habs s hs).1 hτ0
        have b2 := mul_le_mul_of_nonneg_left (habs s1 hs1).2 hτ0
        nlinarith
    · have h3 := le_hh S hS (u0 - τ • w) hs1
      rw [dot_sub_l, dot_smul_l, e1] at h3
      exact h3

lemma la (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (W : ∀ (u w s1 s2 t1 t2 : ℝ × ℝ), s1 ∈ S → s2 ∈ S → t1 ∈ S → t2 ∈ S →
      dot u s1 = hh S hS u → dot u s2 = hh S hS u →
      dot (-u) t1 = hh S hS (-u) → dot (-u) t2 = hh S hS (-u) →
      (∀ s ∈ S, dot u s = hh S hS u → dot w s1 ≤ dot w s ∧ dot w s ≤ dot w s2) →
      (∀ s ∈ S, dot (-u) s = hh S hS (-u) → dot w t1 ≤ dot w s ∧ dot w s ≤ dot w t2) →
      dot w s2 - dot w s1 = dot w t2 - dot w t1)
    (u0 w : ℝ × ℝ) :
    ∃ m r : ℝ, 0 < r ∧ ∀ τ : ℝ, |τ| < r → kk S hS (u0 + τ • w) = kk S hS u0 + τ * m := by
  obtain ⟨s1, hs1, s2, hs2, es1, es2, hs⟩ := ex_arg S hS u0 w
  obtain ⟨t1, ht1, t2, ht2, et1, et2, ht⟩ := ex_arg S hS (-u0) w
  obtain ⟨r1, hr1, H1⟩ := hloc S hS u0 w
  obtain ⟨r2, hr2, H2⟩ := hloc S hS (-u0) w
  have hW := W u0 w s1 s2 t1 t2 hs1 hs2 ht1 ht2 es1 es2 et1 et2 hs ht
  have hW' : dot w s1 + dot w t2 = dot w s2 + dot w t1 := by linarith
  refine ⟨dot w s2 + dot w t1, min r1 r2, lt_min hr1 hr2, ?_⟩
  intro τ hτ
  have hτ1 : |τ| < r1 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ2 : |τ| < r2 := lt_of_lt_of_le hτ (min_le_right _ _)
  unfold kk
  rcases le_or_gt 0 τ with h0 | h0
  · rw [abs_of_nonneg h0] at hτ1 hτ2
    have a := (H1 s1 hs1 s2 hs2 es1 es2 hs τ h0 hτ1).1
    have b := (H2 t1 ht1 t2 ht2 et1 et2 ht τ h0 hτ2).2
    have e : -(u0 + τ • w) = -u0 - τ • w := by rw [neg_add, sub_eq_add_neg]
    rw [e, a, b]
    ring
  · rw [abs_of_neg h0] at hτ1 hτ2
    have a := (H1 s1 hs1 s2 hs2 es1 es2 hs (-τ) (by linarith) hτ1).2
    have b := (H2 t1 ht1 t2 ht2 et1 et2 ht (-τ) (by linarith) hτ2).1
    have e1 : u0 + τ • w = u0 - (-τ) • w := by rw [neg_smul, sub_neg_eq_add]
    have e2 : -(u0 + τ • w) = -u0 + (-τ) • w := by rw [neg_add, neg_smul]
    rw [e2, b, e1, a]
    linear_combination τ * hW'

lemma locaff (θ : ℝ → ℝ)
    (H : ∀ t0 : ℝ, ∃ m r : ℝ, 0 < r ∧ ∀ τ : ℝ, |τ| < r → θ (t0 + τ) = θ t0 + τ * m) :
    ∀ t, θ t = θ 0 + t * (θ 1 - θ 0) := by
  choose m r hr hH using H
  have hev : ∀ t0, ∀ᶠ t in 𝓝 t0, θ t = θ t0 + (t - t0) * m t0 := by
    intro t0
    filter_upwards [Metric.ball_mem_nhds t0 (hr t0)] with t ht
    have h1 : |t - t0| < r t0 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    have h2 := hH t0 (t - t0) h1
    have e : t0 + (t - t0) = t := by ring
    rw [e] at h2
    exact h2
  have haff : ∀ t0 t : ℝ, HasDerivAt (fun y : ℝ => θ t0 + (y - t0) * m t0) (m t0) t := by
    intro t0 t
    have h := (((hasDerivAt_id' t).sub_const t0).mul_const (m t0)).const_add (θ t0)
    rw [one_mul] at h
    exact h
  have hder : ∀ t0, HasDerivAt θ (m t0) t0 := by
    intro t0
    exact (haff t0 t0).congr_of_eventuallyEq (hev t0)
  have hlc : ∀ t0, ∀ᶠ t in 𝓝 t0, m t = m t0 := by
    intro t0
    have h2 := (hev t0).eventually_nhds
    filter_upwards [h2] with t ht
    exact (hder t).unique ((haff t0 t).congr_of_eventuallyEq ht)
  have hconst : ∀ t, m t = m 0 := fun t =>
    ((IsLocallyConstant.iff_eventually_eq m).mpr hlc).apply_eq_of_preconnectedSpace t 0
  have hd2 : ∀ t, HasDerivAt (fun t : ℝ => θ t - t * m 0) 0 t := by
    intro t
    have h := (hder t).sub ((hasDerivAt_id' t).mul_const (m 0))
    rw [hconst t, one_mul, sub_self] at h
    exact h
  have hc : ∀ t, θ t - t * m 0 = θ 0 - 0 * m 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hd2 t).differentiableAt) (fun t => (hd2 t).deriv) t 0
  intro t
  have h1 := hc 1
  have ht := hc t
  have h5 : m 0 = θ 1 - θ 0 := by linarith
  rw [← h5]
  linarith

lemma kk_line (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (LA : ∀ u0 w : ℝ × ℝ, ∃ m r : ℝ, 0 < r ∧
      ∀ τ : ℝ, |τ| < r → kk S hS (u0 + τ • w) = kk S hS u0 + τ * m)
    (u w : ℝ × ℝ) (t : ℝ) :
    kk S hS (u + t • w) = kk S hS u + t * (kk S hS (u + w) - kk S hS u) := by
  have h := locaff (fun t => kk S hS (u + t • w)) (by
    intro t0
    obtain ⟨m, r, hr, h⟩ := LA (u + t0 • w) w
    refine ⟨m, r, hr, ?_⟩
    intro τ hτ
    have h3 := h τ hτ
    have e : u + (t0 + τ) • w = u + t0 • w + τ • w := by rw [add_smul, add_assoc]
    show kk S hS (u + (t0 + τ) • w) = kk S hS (u + t0 • w) + τ * m
    rw [e]
    exact h3) t
  have h' : kk S hS (u + t • w) = kk S hS (u + (0:ℝ) • w)
      + t * (kk S hS (u + (1:ℝ) • w) - kk S hS (u + (0:ℝ) • w)) := h
  rw [zero_smul, add_zero, one_smul] at h'
  exact h'

lemma kk_zero (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : kk S hS 0 = 0 := by
  unfold kk
  rw [neg_zero, sub_self]

lemma kk_smul (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (LA : ∀ u0 w : ℝ × ℝ, ∃ m r : ℝ, 0 < r ∧
      ∀ τ : ℝ, |τ| < r → kk S hS (u0 + τ • w) = kk S hS u0 + τ * m)
    (t : ℝ) (w : ℝ × ℝ) : kk S hS (t • w) = t * kk S hS w := by
  have h := kk_line S hS LA 0 w t
  rw [zero_add, zero_add, kk_zero, sub_zero, zero_add] at h
  exact h

lemma kk_add (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (LA : ∀ u0 w : ℝ × ℝ, ∃ m r : ℝ, 0 < r ∧
      ∀ τ : ℝ, |τ| < r → kk S hS (u0 + τ • w) = kk S hS u0 + τ * m)
    (x y : ℝ × ℝ) : kk S hS (x + y) = kk S hS x + kk S hS y := by
  have h1 := kk_line S hS LA x (y - x) (1 / 2)
  have e1 : x + (y - x) = y := by abel
  have e2 : x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • (x + y) := by module
  rw [e1, e2, kk_smul S hS LA] at h1
  linarith

lemma sym_of (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (LA : ∀ u0 w : ℝ × ℝ, ∃ m r : ℝ, 0 < r ∧
      ∀ τ : ℝ, |τ| < r → kk S hS (u0 + τ • w) = kk S hS u0 + τ * m) :
    ∃ c : ℝ × ℝ, ∀ x ∈ convexHull ℝ (S : Set (ℝ × ℝ)),
      (2:ℝ) • c - x ∈ convexHull ℝ (S : Set (ℝ × ℝ)) := by
  have hadd := kk_add S hS LA
  have hsm := kk_smul S hS LA
  refine ⟨(kk S hS (1, 0) / 2, kk S hS (0, 1) / 2), ?_⟩
  intro x hx
  by_contra hy
  obtain ⟨f, s, hf1, hf2⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S : Set (ℝ × ℝ)))
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet).isClosed hy
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, u = (f (1, 0), f (0, 1)) := ⟨_, rfl⟩
  have hfu : ∀ z : ℝ × ℝ, f z = dot u z := by
    intro z
    have hz : z = z.1 • ((1:ℝ), (0:ℝ)) + z.2 • ((0:ℝ), (1:ℝ)) := by
      apply Prod.ext <;> simp
    have h3 : f z = f (z.1 • ((1:ℝ), (0:ℝ)) + z.2 • ((0:ℝ), (1:ℝ))) := by rw [← hz]
    rw [h3, map_add, map_smul, map_smul, hu]
    show z.1 * f (1, 0) + z.2 * f (0, 1) = f (1, 0) * z.1 + f (0, 1) * z.2
    ring
  have hku : kk S hS u = u.1 * kk S hS (1, 0) + u.2 * kk S hS (0, 1) := by
    have hz : u = u.1 • ((1:ℝ), (0:ℝ)) + u.2 • ((0:ℝ), (1:ℝ)) := by
      apply Prod.ext <;> simp
    have h3 : kk S hS u = kk S hS (u.1 • ((1:ℝ), (0:ℝ)) + u.2 • ((0:ℝ), (1:ℝ))) := by rw [← hz]
    rw [h3, hadd, hsm, hsm]
  obtain ⟨p, hp, hpe⟩ := ex_hh S hS u
  have h1 := hf1 p (subset_convexHull ℝ _ hp)
  rw [hfu, hpe] at h1
  rw [hfu] at hf2
  have h3 : dot u ((2:ℝ) • (kk S hS (1, 0) / 2, kk S hS (0, 1) / 2) - x)
      = kk S hS u - dot u x := by
    rw [hku]
    show u.1 * (2 * (kk S hS (1, 0) / 2) - x.1) + u.2 * (2 * (kk S hS (0, 1) / 2) - x.2)
      = u.1 * kk S hS (1, 0) + u.2 * kk S hS (0, 1) - (u.1 * x.1 + u.2 * x.2)
    ring
  have h4 := hull_le S hS (-u) hx
  rw [dot_neg] at h4
  rw [h3] at hf2
  unfold kk at hf2
  linarith

theorem zon_main {n : ℕ} (Q : Fin n → Set (ℝ × ℝ)) (P : Set (ℝ × ℝ)) (hU : (⋃ i, Q i) = P)
    (hPc : Convex ℝ P) (hPi : (interior P).Nonempty)
    (Sf : Fin n → Finset (ℝ × ℝ))
    (hSf : ∀ i, Q i = convexHull ℝ ((Sf i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (hQi : ∀ i, (interior (Q i)).Nonempty)
    (cs : Fin n → ℝ × ℝ) (hcs : ∀ i, ∀ x ∈ Q i, (2:ℝ) • cs i - x ∈ Q i)
    (hdisj : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j))) :
    ∃ S : Finset (ℝ × ℝ), P = convexHull ℝ (S : Set (ℝ × ℝ)) ∧
      ∃ c : ℝ × ℝ, ∀ x ∈ P, (2:ℝ) • c - x ∈ P := by
  classical
  have hSne : ∀ i, (Sf i).Nonempty := by
    intro i
    have h1 : (Q i).Nonempty := (hQi i).mono interior_subset
    rw [hSf i, convexHull_nonempty_iff] at h1
    exact Finset.coe_nonempty.mp h1
  obtain ⟨x0, hx0⟩ := hPi.mono interior_subset
  rw [← hU] at hx0
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hx0
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (ℝ × ℝ), S = Finset.univ.biUnion Sf := ⟨_, rfl⟩
  have hS : S.Nonempty := by
    obtain ⟨s, hs⟩ := hSne i0
    exact ⟨s, by rw [hSdef]; exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, hs⟩⟩
  have hQsub : ∀ i, Q i ⊆ P := fun i => by rw [← hU]; exact Set.subset_iUnion Q i
  have hPS : P = convexHull ℝ (S : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · rw [← hU]
      apply Set.iUnion_subset
      intro i
      rw [hSf i]
      apply convexHull_mono
      intro s hs
      rw [hSdef]
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hs⟩)
    · apply convexHull_min _ hPc
      intro s hs
      rw [hSdef] at hs
      obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hs)
      apply hQsub i
      rw [hSf i]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hsi)
  have hQc : ∀ i, Convex ℝ (Q i) := fun i => by rw [hSf i]; exact convex_convexHull ℝ _
  have hnull : ∀ i j, i ≠ j → volume (Q i ∩ Q j) = 0 := by
    intro i j hij
    apply measure_mono_null _ (Convex.addHaar_frontier (μ := volume) (hQc i))
    intro x hx
    show x ∈ closure (Q i) \ interior (Q i)
    refine ⟨subset_closure hx.1, ?_⟩
    intro hxi
    have h1 : x ∈ closure (interior (Q j)) := by
      rw [(hQc j).closure_interior_eq_closure_of_nonempty_interior (hQi j)]
      exact subset_closure hx.2
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp h1 _ isOpen_interior hxi
    exact Set.disjoint_left.mp (hdisj hij) hy1 hy2
  have hPbody : ∀ u : ℝ × ℝ, Body P u (-(hh S hS (-u))) (hh S hS u) := by
    intro u
    rw [hPS]
    exact body_hull S hS u
  have hlt : ∀ u : ℝ × ℝ, u ≠ 0 → -(hh S hS (-u)) < hh S hS u :=
    fun u hu => lt_of_int (hPbody u) hu hPi
  have RH : ∀ u : ℝ × ℝ, u ≠ 0 → Tendsto (fun ε =>
      (tp (convexHull ℝ (S : Set (ℝ × ℝ))) (-u) (hh S hS (-u) - ε)
      - tp (convexHull ℝ (S : Set (ℝ × ℝ))) u (hh S hS u - ε)) / ε) (𝓝[>] 0) (𝓝 0) := by
    intro u hu
    have hQb : ∀ i, Body (Q i) u (-(hh (Sf i) (hSne i) (-u))) (hh (Sf i) (hSne i) u) := by
      intro i
      rw [hSf i]
      exact body_hull _ _ u
    have hlt2 := fun i => lt_of_int (hQb i) hu (hQi i)
    have h := main_R' Q P hU.symm u hu _ _ (hPbody u) (hlt u hu) _ _ hQb hlt2 cs hcs hnull
    rw [hPS] at h
    simp only [neg_neg] at h
    exact h
  have LA := la S hS (weq S hS RH hlt)
  obtain ⟨c, hc⟩ := sym_of S hS LA
  refine ⟨S, hPS, c, ?_⟩
  rw [hPS]
  exact hc

end Zon

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381781.main) := by
  rintro ⟨P, hPc, hPi, hnz, n, Q, hQ, hU, hdisj⟩
  apply hnz
  have hQ1 : ∀ i, ∃ S : Finset (ℝ × ℝ),
      Q i = convexHull ℝ (S : Set (ℝ × ℝ)) ∧ (interior (Q i)).Nonempty := fun i => (hQ i).1
  have hQ2 : ∀ i, ∃ c : ℝ × ℝ, ∀ x ∈ Q i, (2 : ℝ) • c - x ∈ Q i := fun i => (hQ i).2
  choose Sf hSf hQi using hQ1
  choose cs hcs using hQ2
  obtain ⟨S, hS, c, hc⟩ := Zon.zon_main Q P hU hPc hPi Sf hSf hQi cs hcs hdisj
  exact ⟨⟨S, hS, hPi⟩, ⟨c, hc⟩⟩
