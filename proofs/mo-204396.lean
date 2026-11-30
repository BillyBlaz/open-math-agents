import OMAStatements.S_mo_204396
import Mathlib

open OMA.S_mo_204396

namespace MO204396

def GB : Nat := 224256651014696724616624325216

def Gr : SimpleGraph (Fin 10) where
  Adj i j := Nat.testBit GB (10 * i.val + j.val) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Gr.Adj := fun i j =>
  inferInstanceAs (Decidable (Nat.testBit GB (10 * i.val + j.val) = true))

def cntB (f : Fin 10 → Bool) : Nat := ∑ i, if f i = true then 1 else 0

def degB (A : Fin 10 → Fin 10 → Prop) [DecidableRel A] (f : Fin 10 → Bool) (v : Fin 10) : Nat :=
  ∑ u, if f u = true ∧ A v u then 1 else 0

theorem cntB_eq (s : Finset (Fin 10)) : cntB (fun i => decide (i ∈ s)) = s.card := by
  simp [cntB]

theorem degB_eq (A : Fin 10 → Fin 10 → Prop) [DecidableRel A] (s : Finset (Fin 10)) (v : Fin 10) :
    degB A (fun i => decide (i ∈ s)) v = (s.filter (A v)).card := by
  simp [degB, Finset.sum_boole, Finset.filter_and]
  congr 1; ext; simp

theorem holeC_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    5 ≤ cntB ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] →
    (∀ v, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] v = true →
      degB Grᶜ.Adj ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] v = 2) → False := by
  decide +kernel


instance instApart (a b c d : Fin 10) : Decidable (Apart Gr a b c d) :=
  inferInstanceAs (Decidable (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ¬ Gr.Adj a c ∧ ¬ Gr.Adj a d ∧ ¬ Gr.Adj b c ∧ ¬ Gr.Adj b d))

theorem matching_key : ∀ a b : Fin 10, Gr.Adj a b → ∀ c d : Fin 10, Gr.Adj c d →
    Apart Gr a b c d → ∀ p q : Fin 10, Gr.Adj p q → Apart Gr a b p q → ¬ Apart Gr c d p q := by
  decide +kernel

theorem matching : MatchingAtMostTwo Gr := by
  intro a b c d p q h1 h2
  exact matching_key a b h1.1 c d h1.2.1 h1.2.2 p q h2.1.2.1 h2.1.2.2 h2.2.2.2

theorem copair_of {V : Type} (G : SimpleGraph V) (a b : V) (C : V → Prop) (hab : G.Adj a b)
    (hA : C a) (hB : ¬ C b)
    (hcl : ∀ x y, C x → Gᶜ.Adj x y → ¬ (Gᶜ.Adj a y ∧ Gᶜ.Adj y b) → C y) : CoPair G a b := by
  refine ⟨hab, ?_⟩
  rintro ⟨m, p, hm, h0, hl, hp⟩
  have key : ∀ k (hk : k ≤ m), C (p ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [this, h0]; exact hA
    | succ k ih =>
      intro hk
      have hx := ih (by omega)
      refine hcl _ _ hx ((hp _ _).2 (Or.inl rfl)) ?_
      rintro ⟨h1, h2⟩
      rw [← h0] at h1
      rw [← hl] at h2
      have e1 := (hp _ _).1 h1
      have e2 := (hp _ _).1 h2
      simp only [Fin.val_zero, Fin.val_last] at e1 e2
      omega
  have := key m le_rfl
  have e : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [e, hl] at this
  exact hB this

def C05 (x : Fin 10) : Prop := x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 9
instance : DecidablePred C05 := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 9))

theorem copair05 : CoPair Gr 0 5 :=
  copair_of Gr 0 5 C05 (by decide) (by decide) (by decide) (by decide +kernel)

theorem copair27 : CoPair Gr 2 7 :=
  copair_of Gr 2 7 (fun x => x = 2) (by decide) (by decide) (by decide) (by decide +kernel)

theorem conn_cut {V : Type} (G : SimpleGraph V) (s : Finset V)
    (hc : (G.induce (s : Set V)).Connected) (T : V → Prop)
    (x : V) (hx : x ∈ s) (hTx : T x) (y : V) (hy : y ∈ s) (hTy : ¬ T y) :
    ∃ u ∈ s, ∃ v ∈ s, T u ∧ ¬ T v ∧ G.Adj u v := by
  obtain ⟨w⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {z | T z.1} hTx hTy
  exact ⟨d.fst.1, d.fst.2, d.snd.1, d.snd.2, hd1, hd2, by simpa using d.adj⟩

theorem deg_eq {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) :
    ((s : Set V) ∩ G.neighborSet v).ncard = (s.filter (G.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborSet]


def T0 (x : Fin 10) : Prop := x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6

instance : DecidablePred T0 := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6))

theorem holeG_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    5 ≤ cntB ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] →
    (∀ v, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] v = true →
      degB Gr.Adj ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] v = 2) →
    (∃ x, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] x = true ∧ T0 x) ∧
    (∃ y, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] y = true ∧ ¬ T0 y) ∧
    ∀ x y, ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] x = true →
      ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] y = true → T0 x → ¬ T0 y → ¬ Gr.Adj x y := by
  decide +kernel

theorem noHoleC : ¬ HasLongHole Grᶜ := by
  rintro ⟨s, hcard, -, hdeg⟩
  have h := holeC_bool (decide ((0 : Fin 10) ∈ s)) (decide ((1 : Fin 10) ∈ s)) (decide ((2 : Fin 10) ∈ s)) (decide ((3 : Fin 10) ∈ s)) (decide ((4 : Fin 10) ∈ s)) (decide ((5 : Fin 10) ∈ s)) (decide ((6 : Fin 10) ∈ s)) (decide ((7 : Fin 10) ∈ s)) (decide ((8 : Fin 10) ∈ s)) (decide ((9 : Fin 10) ∈ s))
  have hf : ![decide ((0 : Fin 10) ∈ s), decide ((1 : Fin 10) ∈ s), decide ((2 : Fin 10) ∈ s), decide ((3 : Fin 10) ∈ s), decide ((4 : Fin 10) ∈ s), decide ((5 : Fin 10) ∈ s), decide ((6 : Fin 10) ∈ s), decide ((7 : Fin 10) ∈ s), decide ((8 : Fin 10) ∈ s), decide ((9 : Fin 10) ∈ s)] = fun i => decide (i ∈ s) := by
    funext i; fin_cases i <;> rfl
  rw [hf, cntB_eq] at h
  refine h hcard (fun v hv => ?_)
  rw [degB_eq, ← deg_eq]
  exact hdeg v (by simpa using hv)

theorem noHoleG : ¬ HasLongHole Gr := by
  rintro ⟨s, hcard, hconn, hdeg⟩
  have h := holeG_bool (decide ((0 : Fin 10) ∈ s)) (decide ((1 : Fin 10) ∈ s)) (decide ((2 : Fin 10) ∈ s)) (decide ((3 : Fin 10) ∈ s)) (decide ((4 : Fin 10) ∈ s)) (decide ((5 : Fin 10) ∈ s)) (decide ((6 : Fin 10) ∈ s)) (decide ((7 : Fin 10) ∈ s)) (decide ((8 : Fin 10) ∈ s)) (decide ((9 : Fin 10) ∈ s))
  have hf : ![decide ((0 : Fin 10) ∈ s), decide ((1 : Fin 10) ∈ s), decide ((2 : Fin 10) ∈ s), decide ((3 : Fin 10) ∈ s), decide ((4 : Fin 10) ∈ s), decide ((5 : Fin 10) ∈ s), decide ((6 : Fin 10) ∈ s), decide ((7 : Fin 10) ∈ s), decide ((8 : Fin 10) ∈ s), decide ((9 : Fin 10) ∈ s)] = fun i => decide (i ∈ s) := by
    funext i; fin_cases i <;> rfl
  rw [hf, cntB_eq] at h
  obtain ⟨⟨x, hx, hTx⟩, ⟨y, hy, hTy⟩, hcut⟩ := h hcard (fun v hv => by
    rw [degB_eq, ← deg_eq]
    exact hdeg v (by simpa using hv))
  obtain ⟨u, hu, w, hw, hTu, hTw, huw⟩ :=
    conn_cut Gr s hconn T0 x (by simpa using hx) hTx y (by simpa using hy) hTy
  exact hcut u w (by simpa using hu) (by simpa using hw) hTu hTw huw

theorem ipair : InducedPair Gr 0 5 2 7 := by
  unfold InducedPair
  exact ⟨by decide, by decide, by decide⟩

theorem sat (H K : SimpleGraph (Fin 10)) (hsup : H ⊔ K = Gr) (hdisj : Disjoint H K)
    (hH : ∀ a b c d : Fin 10, ¬ InducedPair H a b c d)
    (hK : ∀ a b c d : Fin 10, ¬ InducedPair K a b c d)
    (h05 : H.Adj 0 5) (_h27 : K.Adj 2 7) : False := by
  have hle : ∀ u v, H.Adj u v → Gr.Adj u v := fun u v h => by
    rw [← hsup, SimpleGraph.sup_adj]; exact Or.inl h
  have hKle : ∀ u v, K.Adj u v → Gr.Adj u v := fun u v h => by
    rw [← hsup, SimpleGraph.sup_adj]; exact Or.inr h
  have hcov : ∀ u v, Gr.Adj u v → ¬ H.Adj u v → K.Adj u v := fun u v h hn => by
    rw [← hsup, SimpleGraph.sup_adj] at h; exact h.resolve_left hn
  have hdis : ∀ u v, H.Adj u v → ¬ K.Adj u v := fun u v h1 h2 => by
    simpa using hdisj.le_bot ((SimpleGraph.inf_adj H K u v).2 ⟨h1, h2⟩)
  unfold InducedPair Apart at hH hK
  by_cases x0 : H.Adj 0 5
  · by_cases x6 : H.Adj 2 3
    · exact hH 0 5 2 3 ⟨x0, x6, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
    · by_cases x7 : H.Adj 2 7
      · exact hH 0 5 2 7 ⟨x0, x7, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
      · by_cases x8 : H.Adj 2 8
        · exact hH 0 5 2 8 ⟨x0, x8, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
        · by_cases x10 : H.Adj 3 4
          · exact hH 0 5 3 4 ⟨x0, x10, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
          · by_cases x11 : H.Adj 3 8
            · exact hH 0 5 3 8 ⟨x0, x11, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
            · by_cases x13 : H.Adj 4 8
              · exact hH 0 5 4 8 ⟨x0, x13, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
              · by_cases x17 : H.Adj 7 8
                · exact hH 0 5 7 8 ⟨x0, x17, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
                · by_cases x1 : H.Adj 0 6
                  · by_cases x2 : H.Adj 0 9
                    · by_cases x3 : H.Adj 1 4
                      · by_cases x4 : H.Adj 1 5
                        · by_cases x14 : H.Adj 4 9
                          · by_cases x5 : H.Adj 1 6
                            · by_cases x9 : H.Adj 2 9
                              · exact hH 1 6 2 9 ⟨x5, x9, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
                              · by_cases x18 : H.Adj 7 9
                                · exact hH 1 6 7 9 ⟨x5, x18, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide))⟩
                                · exact hK 3 4 7 9 ⟨hcov 3 4 (by decide) x10, hcov 7 9 (by decide) x18, by decide, by decide, by decide, by decide, (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (hdis 4 9 x14)⟩
                            · exact hK 1 6 2 3 ⟨hcov 1 6 (by decide) x5, hcov 2 3 (by decide) x6, by decide, by decide, by decide, by decide, (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide))⟩
                          · exact hH 0 9 1 4 ⟨x2, x3, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => x14 h.symm)⟩
                        · exact hH 0 5 1 4 ⟨x0, x3, by decide, by decide, by decide, by decide, (fun h => absurd (hle _ _ h) (by decide)), (fun h => absurd (hle _ _ h) (by decide)), (fun h => x4 h.symm), (fun h => absurd (hle _ _ h) (by decide))⟩
                      · exact hK 1 4 2 7 ⟨hcov 1 4 (by decide) x3, hcov 2 7 (by decide) x7, by decide, by decide, by decide, by decide, (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide))⟩
                    · exact hK 0 9 3 8 ⟨hcov 0 9 (by decide) x2, hcov 3 8 (by decide) x11, by decide, by decide, by decide, by decide, (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide))⟩
                  · exact hK 0 6 2 3 ⟨hcov 0 6 (by decide) x1, hcov 2 3 (by decide) x6, by decide, by decide, by decide, by decide, (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide)), (fun h => absurd (hKle _ _ h) (by decide))⟩
  · exact x0 h05

end MO204396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204396.main) := by
  intro h
  obtain ⟨H, K, hsup, ⟨-, hH⟩, ⟨-, hK⟩, h05, h27, hdisj, -⟩ :=
    h (Fin 10) MO204396.Gr 0 5 2 7 MO204396.noHoleG MO204396.noHoleC MO204396.matching
      MO204396.ipair MO204396.copair05 MO204396.copair27
  exact MO204396.sat H K hsup hdisj hH hK h05 h27
