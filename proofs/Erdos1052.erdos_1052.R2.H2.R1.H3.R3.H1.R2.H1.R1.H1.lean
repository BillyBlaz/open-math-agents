import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R1

theorem dz_g4 : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e; simp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R1.H1 := dz_g4
