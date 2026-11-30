import OMAStatements.S_mo_16978
import Mathlib

namespace OMA.S_mo_16978.Sol
open Finset

lemma fermat_pow {p : ℕ} (hp : p.Prime) (x : ℤ) (v : ℕ) : (p:ℤ) ∣ x ^ (p ^ v) - x := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

lemma neck {p : ℕ} (hp : p.Prime) (x : ℤ) : ∀ K : ℕ,
    (p:ℤ) ^ K ∣ ∑ j ∈ range (K + 1), (Nat.totient (p ^ j) : ℤ) * x ^ (p ^ (K - j)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have A : ∑ j ∈ range (K + 1 + 1), (Nat.totient (p ^ j) : ℤ) * x ^ (p ^ (K + 1 - j))
        = ∑ j ∈ range K, (Nat.totient (p ^ (j + 1 + 1)) : ℤ) * x ^ (p ^ (K + 1 - (j + 1 + 1)))
          + (Nat.totient (p ^ (0 + 1)) : ℤ) * x ^ (p ^ (K + 1 - (0 + 1)))
          + (Nat.totient (p ^ 0) : ℤ) * x ^ (p ^ (K + 1 - 0)) := by
      rw [sum_range_succ', sum_range_succ']
    have B : ∑ j ∈ range (K + 1), (Nat.totient (p ^ j) : ℤ) * x ^ (p ^ (K - j))
        = ∑ j ∈ range K, (Nat.totient (p ^ (j + 1)) : ℤ) * x ^ (p ^ (K - (j + 1)))
          + (Nat.totient (p ^ 0) : ℤ) * x ^ (p ^ (K - 0)) := by
      rw [sum_range_succ']
    have h1 : ∀ j ∈ range K, (Nat.totient (p ^ (j + 1 + 1)) : ℤ) * x ^ (p ^ (K + 1 - (j + 1 + 1)))
        = p * ((Nat.totient (p ^ (j + 1)) : ℤ) * x ^ (p ^ (K - (j + 1)))) := by
      intro j _
      have e1 : K + 1 - (j + 1 + 1) = K - (j + 1) := by omega
      rw [e1, pow_succ' p (j + 1),
        Nat.totient_mul_of_prime_of_dvd hp (dvd_pow_self p (Nat.succ_ne_zero j))]
      push_cast; ring
    have hφ : (Nat.totient (p ^ (0 + 1)) : ℤ) = p - 1 := by
      rw [zero_add, pow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_le]; simp
    have key : ∑ j ∈ range (K + 1 + 1), (Nat.totient (p ^ j) : ℤ) * x ^ (p ^ (K + 1 - j))
        = (p:ℤ) * ∑ j ∈ range (K + 1), (Nat.totient (p ^ j) : ℤ) * x ^ (p ^ (K - j))
          + (x ^ (p ^ (K + 1)) - x ^ (p ^ K)) := by
      rw [A, B, sum_congr rfl h1, ← mul_sum, hφ]
      have e2 : K + 1 - (0 + 1) = K := by omega
      rw [e2]
      simp only [pow_zero, Nat.totient_one, Nat.cast_one, one_mul, Nat.sub_zero]
      ring
    rw [key]
    refine dvd_add ?_ ?_
    · rw [pow_succ']; exact mul_dvd_mul_left _ ih
    · have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := x ^ p) (b := x)
        (by simpa using fermat_pow hp x 1) K
      rw [← pow_mul, ← pow_succ'] at this
      exact this

def S (b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d.totient : ℤ) * b d ^ (n / d)

lemma cop {p M e : ℕ} (j : ℕ) (hp : p.Prime) (hM : ¬ p ∣ M) (he : e ∣ M) :
    Nat.Coprime (p ^ j) e :=
  Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hM (h.trans he)))

lemma expo {p K M j e : ℕ} (hp : p.Prime) (hj : j ≤ K) (he : e ∣ M) (hM : 0 < M) :
    (p ^ K * M) / (p ^ j * e) = p ^ (K - j) * (M / e) := by
  obtain ⟨c, rfl⟩ := he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have hp0 := hp.pos
  rw [Nat.mul_div_cancel_left c he0]
  have : p ^ K * (e * c) = (p ^ j * e) * (p ^ (K - j) * c) := by
    rw [show p ^ K = p ^ j * p ^ (K - j) by rw [← pow_add, Nat.add_sub_cancel' hj]]; ring
  rw [this, Nat.mul_div_cancel_left _ (by positivity)]

lemma S_split {p K M : ℕ} (hp : p.Prime) (hM : ¬ p ∣ M) (b : ℕ → ℤ) :
    S b (p ^ K * M) = ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
      ((p ^ j * e).totient : ℤ) * b (p ^ j * e) ^ ((p ^ K * M) / (p ^ j * e)) := by
  have hc : Nat.Coprime (p ^ K) M :=
    Nat.Coprime.pow_left K ((Nat.Prime.coprime_iff_not_dvd hp).mpr hM)
  unfold S
  rw [Nat.Coprime.divisors_mul hc, sum_map]
  change ∑ x ∈ ((p ^ K).divisors ×ˢ M.divisors).attach, (fun y : ℕ × ℕ => ((y.1 * y.2).totient : ℤ) *
    b (y.1 * y.2) ^ ((p ^ K * M) / (y.1 * y.2))) x.val = _
  refine (Finset.sum_attach ((p ^ K).divisors ×ˢ M.divisors) (fun y : ℕ × ℕ =>
    ((y.1 * y.2).totient : ℤ) * b (y.1 * y.2) ^ ((p ^ K * M) / (y.1 * y.2)))).trans ?_
  rw [sum_product, Nat.sum_divisors_prime_pow hp]

lemma core {p K M : ℕ} (hp : p.Prime) (hM0 : 0 < M) (hM : ¬ p ∣ M) (b : ℕ → ℤ) :
    (p:ℤ) ^ K ∣ S b (p ^ K * M) - ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
      ((p ^ j * e).totient : ℤ) * (b (p ^ j * e) ^ (p ^ (K - j) * (M / e))
        - b e ^ (p ^ (K - j) * (M / e))) := by
  rw [S_split hp hM]
  have : ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
        ((p ^ j * e).totient : ℤ) * b (p ^ j * e) ^ ((p ^ K * M) / (p ^ j * e))
      - ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
        ((p ^ j * e).totient : ℤ) * (b (p ^ j * e) ^ (p ^ (K - j) * (M / e))
          - b e ^ (p ^ (K - j) * (M / e)))
      = ∑ e ∈ M.divisors, (e.totient : ℤ) * ∑ j ∈ range (K + 1),
          ((p ^ j).totient : ℤ) * (b e ^ (M / e)) ^ (p ^ (K - j)) := by
    calc _ = ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
            ((p ^ j * e).totient : ℤ) * b e ^ (p ^ (K - j) * (M / e)) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl (fun j hj => ?_)
          rw [← sum_sub_distrib]
          refine sum_congr rfl (fun e he => ?_)
          rw [expo hp (by simp at hj; omega) (Nat.dvd_of_mem_divisors he) hM0]
          ring
      _ = ∑ e ∈ M.divisors, ∑ j ∈ range (K + 1),
            ((p ^ j * e).totient : ℤ) * b e ^ (p ^ (K - j) * (M / e)) := sum_comm
      _ = _ := by
          refine sum_congr rfl (fun e he => ?_)
          rw [mul_sum]
          refine sum_congr rfl (fun j _ => ?_)
          rw [Nat.totient_mul (cop j hp hM (Nat.dvd_of_mem_divisors he)), ← pow_mul]
          push_cast; ring
  rw [this]
  exact dvd_sum (fun e _ => dvd_mul_of_dvd_right (neck hp _ K) _)

def Cong (b : ℕ → ℤ) : Prop := ∀ p d : ℕ, p.Prime → 0 < d → (p:ℤ) ∣ b (p * d) - b d

lemma chain {b : ℕ → ℤ} {p e n : ℕ}
    (h : ∀ i < n, (p:ℤ) ∣ b (p ^ (i + 1) * e) - b (p ^ i * e)) :
    ∀ j ≤ n, (p:ℤ) ∣ b (p ^ j * e) - b e
  | 0, _ => by simp
  | j + 1, hj => by
    have := dvd_add (h j (by omega)) (chain h j (by omega))
    rwa [sub_add_sub_cancel] at this

lemma termB {p j K e s : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hjK : j ≤ K)
    (hcop : Nat.Coprime (p ^ j) e) (x y : ℤ) (hxy : (p:ℤ) ∣ x - y) :
    (p:ℤ) ^ K ∣ ((p ^ j * e).totient : ℤ) * (x ^ (p ^ (K - j) * s) - y ^ (p ^ (K - j) * s)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
  have h1 : (p:ℤ) ^ (K - (i + 1) + 1) ∣ (x ^ s) ^ (p ^ (K - (i + 1))) - (y ^ s) ^ (p ^ (K - (i + 1))) :=
    dvd_sub_pow_of_dvd_sub (dvd_trans hxy ((Commute.all x y).sub_dvd_pow_sub_pow s)) _
  rw [← pow_mul, ← pow_mul, mul_comm s] at h1
  have : (p:ℤ) ^ K = p ^ i * p ^ (K - (i + 1) + 1) := by rw [← pow_add]; congr 1; omega
  rw [this]
  push_cast
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h1

lemma ppart {b : ℕ → ℤ} (hb : Cong b) {p K M : ℕ} (hp : p.Prime) (hM0 : 0 < M) (hM : ¬ p ∣ M) :
    (p:ℤ) ^ K ∣ S b (p ^ K * M) := by
  have hc := core (K := K) hp hM0 hM b
  have hs : (p:ℤ) ^ K ∣ ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
      ((p ^ j * e).totient : ℤ) * (b (p ^ j * e) ^ (p ^ (K - j) * (M / e))
        - b e ^ (p ^ (K - j) * (M / e))) := by
    refine dvd_sum (fun j hj => dvd_sum (fun e he => ?_))
    have hj' : j ≤ K := by simp at hj; omega
    have heM := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    · refine termB hp hj1 hj' (cop j hp hM heM) _ _ ?_
      refine chain (n := j) (fun i _ => ?_) j le_rfl
      have := hb p (p ^ i * e) hp (by have := hp.pos; positivity)
      rwa [← mul_assoc, ← pow_succ'] at this
  have := dvd_add hc hs
  rwa [sub_add_cancel] at this

def GB (b : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ d ∈ n.divisors, (d.totient : ℤ) * b d ^ (n / d)

lemma glue {n : ℕ} (hn : 0 < n) (z : ℤ)
    (h : ∀ p : ℕ, p.Prime → ((p ^ (n.factorization p) : ℕ) : ℤ) ∣ z) : (n:ℤ) ∣ z := by
  rw [Int.natCast_dvd]
  rcases eq_or_ne z.natAbs 0 with hz | hz
  · rw [hz]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hn.ne' hz, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · have := h p hp
    rw [Int.natCast_dvd] at this
    exact (hp.pow_dvd_iff_le_factorization hz).mp this
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma suff {b : ℕ → ℤ} (hb : Cong b) : GB b := by
  intro n hn
  refine glue hn _ (fun p hp => ?_)
  have hn' : n ≠ 0 := hn.ne'
  have e := Nat.ordProj_mul_ordCompl_eq_self n p
  have := ppart hb (K := n.factorization p) hp (Nat.ordCompl_pos p hn') (Nat.not_dvd_ordCompl hp hn')
  rw [e] at this
  unfold S at this
  exact_mod_cast this

lemma nec {b : ℕ → ℤ} (hb : GB b) {p : ℕ} (hp : p.Prime) :
    ∀ M, 0 < M → ¬ p ∣ M → ∀ k, (p:ℤ) ∣ b (p ^ (k + 1) * M) - b (p ^ k * M) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro hM0 hM k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  have hp0 := hp.pos
  have hφ0 : M.totient ≠ 0 := (Nat.totient_pos.mpr hM0).ne'
  set v := (M.totient).factorization p with hv
  set w := M.totient / p ^ v with hw
  have hφ : M.totient = p ^ v * w := (Nat.ordProj_mul_ordCompl_eq_self _ p).symm
  have hwp : ¬ p ∣ w := Nat.not_dvd_ordCompl hp hφ0
  set K := k + 1 + v with hK
  have hc := core (K := K) hp hM0 hM b
  have hG : (p:ℤ) ^ K ∣ S b (p ^ K * M) := by
    have := hb (p ^ K * M) (by positivity)
    unfold S
    refine dvd_trans ?_ this
    push_cast; exact dvd_mul_right _ _
  have hchainM : ∀ j ≤ k, (p:ℤ) ∣ b (p ^ j * M) - b M :=
    chain (n := k) (fun i hi => ihk i hi)
  set T : ℕ × ℕ → ℤ := fun x => ((p ^ x.1 * x.2).totient : ℤ) *
    (b (p ^ x.1 * x.2) ^ (p ^ (K - x.1) * (M / x.2)) - b x.2 ^ (p ^ (K - x.1) * (M / x.2)))
    with hT
  have hsum : ∑ j ∈ range (K + 1), ∑ e ∈ M.divisors,
      ((p ^ j * e).totient : ℤ) * (b (p ^ j * e) ^ (p ^ (K - j) * (M / e))
        - b e ^ (p ^ (K - j) * (M / e)))
      = ∑ x ∈ range (K + 1) ×ˢ M.divisors, T x := by
    rw [sum_product]
  have hmem : (k + 1, M) ∈ range (K + 1) ×ˢ M.divisors := by
    simp only [mem_product, mem_range, Nat.mem_divisors]; exact ⟨by omega, dvd_rfl, hM0.ne'⟩
  have hrest : (p:ℤ) ^ K ∣ ∑ x ∈ (range (K + 1) ×ˢ M.divisors).erase (k + 1, M), T x := by
    refine dvd_sum (fun x hx => ?_)
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    obtain ⟨j, e⟩ := x
    simp only [mem_product, mem_range] at hx
    obtain ⟨hjK, he⟩ := hx
    have heM := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    simp only [hT]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    by_cases heq : e = M
    · subst heq
      have hjk : j ≠ k + 1 := fun h => hne (by rw [h])
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact termB hp hj1 (by omega) (cop j hp hM heM) _ _ (hchainM j (by omega))
      · -- j ≥ k + 2: totient divisible by p ^ K
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        apply dvd_mul_of_dvd_left
        rw [Nat.totient_mul (cop _ hp hM heM), Nat.totient_prime_pow_succ hp, hφ]
        have : (p:ℤ) ^ K ∣ (p:ℤ) ^ i * p ^ v := by
          rw [← pow_add]; exact pow_dvd_pow _ (by omega)
        refine dvd_trans this ?_
        push_cast
        exact ⟨((p - 1 : ℕ) : ℤ) * w, by ring⟩
    · have heM' : e < M := lt_of_le_of_ne (Nat.le_of_dvd hM0 heM) heq
      have hpe : ¬ p ∣ e := fun h => hM (h.trans heM)
      refine termB hp hj1 (by omega) (cop j hp hM heM) _ _ ?_
      exact chain (n := j) (fun i _ => ihM e heM' he0 hpe i) j le_rfl
  have hsplit := add_sum_erase _ T hmem
  -- p^K ∣ T (k+1, M)
  have hTk : (p:ℤ) ^ K ∣ T (k + 1, M) := by
    have h1 : (p:ℤ) ^ K ∣ S b (p ^ K * M) - (S b (p ^ K * M) - ∑ x ∈ range (K + 1) ×ˢ M.divisors, T x) :=
      dvd_sub hG (by rw [← hsum]; exact hc)
    rw [sub_sub_cancel, ← hsplit] at h1
    have h2 := dvd_sub h1 hrest
    rwa [add_sub_cancel_right] at h2
  simp only [hT] at hTk
  have eK : K - (k + 1) = v := by omega
  rw [eK, Nat.div_self hM0, mul_one, Nat.totient_mul (cop _ hp hM dvd_rfl),
    Nat.totient_prime_pow_succ hp, hφ] at hTk
  have hK' : (p:ℤ) ^ K = p ^ (k + v) * p := by rw [← pow_succ]; congr 1; omega
  have hrw : (((p ^ k * (p - 1) * (p ^ v * w) : ℕ)) : ℤ) *
      (b (p ^ (k + 1) * M) ^ p ^ v - b M ^ p ^ v)
      = (p:ℤ) ^ (k + v) * (((p - 1 : ℕ) : ℤ) * (w : ℤ) *
        (b (p ^ (k + 1) * M) ^ p ^ v - b M ^ p ^ v)) := by
    push_cast; ring
  rw [hrw, hK'] at hTk
  have hpk : (p:ℤ) ^ (k + v) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h3 := (mul_dvd_mul_iff_left hpk).mp hTk
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hD : (p:ℤ) ∣ b (p ^ (k + 1) * M) ^ p ^ v - b M ^ p ^ v := by
    rcases hpi.dvd_or_dvd h3 with h | h
    · exfalso
      rcases hpi.dvd_or_dvd h with h' | h'
      · have h'' : p ∣ p - 1 := by exact_mod_cast h'
        have := Nat.le_of_dvd (by have := hp.two_le; omega) h''
        omega
      · exact hwp (by exact_mod_cast h')
    · exact h
  have hxy : (p:ℤ) ∣ b (p ^ (k + 1) * M) - b M := by
    have := dvd_add (dvd_sub hD (fermat_pow hp (b (p ^ (k + 1) * M)) v)) (fermat_pow hp (b M) v)
    have e : b (p ^ (k + 1) * M) ^ p ^ v - b M ^ p ^ v
        - (b (p ^ (k + 1) * M) ^ p ^ v - b (p ^ (k + 1) * M)) + (b M ^ p ^ v - b M)
        = b (p ^ (k + 1) * M) - b M := by ring
    rwa [e] at this
  have := dvd_sub hxy (hchainM k le_rfl)
  rwa [sub_sub_sub_cancel_right] at this

lemma GB_cong {b : ℕ → ℤ} (hb : GB b) : Cong b := by
  intro p d hp hd
  have hd' : d ≠ 0 := hd.ne'
  have e := Nat.ordProj_mul_ordCompl_eq_self d p
  have := nec hb hp _ (Nat.ordCompl_pos p hd') (Nat.not_dvd_ordCompl hp hd') (d.factorization p)
  rw [pow_succ', mul_assoc, e] at this
  exact this

end OMA.S_mo_16978.Sol

open OMA.S_mo_16978.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_16978.main := by
  intro b c hb hc
  have hb' := GB_cong hb
  have hc' := GB_cong hc
  refine ⟨suff ?_, suff ?_⟩
  · intro p d hp hd
    have := dvd_add (hb' p d hp hd) (hc' p d hp hd)
    simp only [Pi.add_apply]
    have e : b (p * d) + c (p * d) - (b d + c d) = (b (p * d) - b d) + (c (p * d) - c d) := by ring
    rw [e]; exact this
  · intro p d hp hd
    simp only [Pi.mul_apply]
    have e : b (p * d) * c (p * d) - b d * c d
        = (b (p * d) - b d) * c (p * d) + b d * (c (p * d) - c d) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (hb' p d hp hd) _) (dvd_mul_of_dvd_right (hc' p d hp hd) _)

