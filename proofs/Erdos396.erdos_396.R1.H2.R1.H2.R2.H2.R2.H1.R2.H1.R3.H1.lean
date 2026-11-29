import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R3.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro m p j hp hj h
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (p := p) (n := m) (k := m) (b := max j (Nat.log p (m + m)) + 1) hp
      (Nat.lt_succ_of_le (le_max_right _ _))]
  apply Finset.card_ne_zero_of_mem (a := j)
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hj, Nat.lt_succ_of_le (le_max_left _ _)⟩, by omega⟩
