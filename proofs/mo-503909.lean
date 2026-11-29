import OMAStatements.S_mo_503909

-- Problem: mo-503909
-- Credit: @Kaarssteun

/-- `49…9`: the cofactor of `2` in `10ⁿ - 2`. -/
def mo503909_a : ℕ → ℕ
  | 0 => 49
  | k + 1 => 9 + 10 * mo503909_a k

/-- `11…1`: the cofactor of `9` in `10ⁿ - 1`. -/
def mo503909_r : ℕ → ℕ
  | 0 => 11
  | k + 1 => 1 + 10 * mo503909_r k

/-- `50…0`: the cofactor of `2` in `10ⁿ`. -/
def mo503909_c : ℕ → ℕ
  | 0 => 50
  | k + 1 => 0 + 10 * mo503909_c k

theorem mo503909_a_digits (k : ℕ) : ∀ d ∈ Nat.digits 10 (mo503909_a k), d = 9 ∨ d = 4 := by
  induction k with
  | zero => norm_num [mo503909_a]
  | succ k ih =>
    intro d hd
    rw [mo503909_a, Nat.digits_add 10 (by norm_num) 9 _ (by norm_num) (Or.inl (by norm_num))] at hd
    rcases List.mem_cons.mp hd with h | h
    · exact Or.inl h
    · exact ih d h

theorem mo503909_r_digits (k : ℕ) : ∀ d ∈ Nat.digits 10 (mo503909_r k), d = 1 := by
  induction k with
  | zero => norm_num [mo503909_r]
  | succ k ih =>
    intro d hd
    rw [mo503909_r, Nat.digits_add 10 (by norm_num) 1 _ (by norm_num) (Or.inl (by norm_num))] at hd
    rcases List.mem_cons.mp hd with h | h
    · exact h
    · exact ih d h

theorem mo503909_c_pos (k : ℕ) : 50 ≤ mo503909_c k := by
  induction k with
  | zero => simp [mo503909_c]
  | succ k ih => rw [mo503909_c]; omega

theorem mo503909_c_digits (k : ℕ) : ∀ d ∈ Nat.digits 10 (mo503909_c k), d = 0 ∨ d = 5 := by
  induction k with
  | zero => norm_num [mo503909_c]
  | succ k ih =>
    intro d hd
    have hpos := mo503909_c_pos k
    rw [mo503909_c, Nat.digits_add 10 (by norm_num) 0 _ (by norm_num) (Or.inr (by omega))] at hd
    rcases List.mem_cons.mp hd with h | h
    · exact Or.inl h
    · exact ih d h

theorem mo503909_rel (k : ℕ) :
    2 * mo503909_a k + 1 = 9 * mo503909_r k ∧ 2 * mo503909_a k + 2 = 2 * mo503909_c k ∧
      k + 49 ≤ mo503909_a k ∧ 11 ≤ mo503909_r k := by
  induction k with
  | zero => simp [mo503909_a, mo503909_r, mo503909_c]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [mo503909_a, mo503909_r, mo503909_c]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_503909.main := by
  intro N
  obtain ⟨h1, h2, h3, h4⟩ := mo503909_rel N
  have hc := mo503909_c_pos N
  refine ⟨2 * mo503909_a N, by omega, ?_, ?_, ?_⟩
  · refine ⟨2, mo503909_a N, by norm_num, by omega, rfl, ?_⟩
    intro d hd hd'
    have hd2 : d = 2 := by simpa using hd
    rcases mo503909_a_digits N d hd' with h | h <;> omega
  · refine ⟨9, mo503909_r N, by norm_num, by omega, h1, ?_⟩
    intro d hd hd'
    have hd9 : d = 9 := by simpa using hd
    have := mo503909_r_digits N d hd'
    omega
  · refine ⟨2, mo503909_c N, by norm_num, by omega, h2, ?_⟩
    intro d hd hd'
    have hd2 : d = 2 := by simpa using hd
    rcases mo503909_c_digits N d hd' with h | h <;> omega
