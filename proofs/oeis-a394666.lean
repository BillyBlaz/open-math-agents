import OMAStatements.S_oeis_a394666

open OMA.S_oeis_a394666 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a394666.main := by
  have key : ∀ d e n, 0 < d → d < e → e ≤ n → d * e ∣ n ! := fun d e n hd hde hen =>
    (mul_dvd_mul_right (dvd_factorial hd (by omega : d ≤ e - 1)) e).trans
      (by rw [mul_comm, mul_factorial_pred (by omega)]; exact factorial_dvd_factorial hen)
  intro n hn
  unfold a
  refine ⟨fun h0 => ⟨by_contra fun h => ?_, fun hp => ?_⟩, fun ⟨_, hnp⟩ => mod_eq_zero_of_dvd ?_⟩
  · interval_cases n <;> simp_all [factorial]
  · have := hp.dvd_factorial.mp (dvd_of_mod_eq_zero h0)
    omega
  obtain ⟨d, ⟨e, he⟩, hd2, hdm⟩ := exists_dvd_of_not_prime2 (by omega) hnp
  obtain ⟨⟨x, rfl⟩, _ | y, rfl⟩ := odd_mul.mp (he ▸ ⟨n - 1, by omega⟩ : Odd (d * e))
  · omega
  have : 2 * n = (2 * x + 1) * (2 * (y + 1) + 1) + 1 := by omega
  rw [he]
  rcases lt_trichotomy x (y + 1) with h | rfl | h
  · exact key _ _ _ (by omega) (by omega) (by nlinarith)
  · exact (mul_dvd_mul_left _ (dvd_mul_left _ 2)).trans (key _ _ _ (by omega) (by omega) (by nlinarith))
  · rw [mul_comm]
    exact key _ _ _ (by omega) (by omega) (by nlinarith)
