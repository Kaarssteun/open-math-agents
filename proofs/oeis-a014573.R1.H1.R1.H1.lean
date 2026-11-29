import OMAReductions.R_oeis_a014573_R1_H1_R1

-- Step oeis-a014573.R1.H1.R1.H1
-- Credit: @Kaarssteun

/-- If every prime factor of `d` divides `m`, then `φ(d * m) = d * φ(m)`. -/
theorem a014573_totient_mul (d m : ℕ) (hd : d ≠ 0) (hm : m ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ m) : (d * m).totient = d * m.totient := by
  have hpf : (d * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul hd hm]
    apply Finset.union_eq_right.mpr
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1, h q hq.1 hq.2.1, hm⟩
  rw [Nat.totient_eq_div_primeFactors_mul (d * m), Nat.totient_eq_div_primeFactors_mul m, hpf,
    Nat.mul_div_assoc d (Nat.prod_primeFactors_dvd m), mul_assoc]

/-- Each listed prime `p` has `p - 1` built from the primes of `1806 = 2 * 3 * 7 * 43` and does not divide `1806`. -/
theorem a014573_list (p : ℕ)
    (hp : p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ)) :
    p.Prime ∧ (p - 1) ∣ 1806 ^ 8 ∧ ¬ p ∣ 1806 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a014573_R1_H1_R1.H1 := by
  intro x p hx h1806 h8 hp hpx hp2
  obtain ⟨hprime, hdvd, hnd⟩ := a014573_list p hp
  obtain ⟨m, rfl⟩ := hpx
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hx
  have hpm : ¬ p ∣ m := by
    intro h
    apply hp2
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p h
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hpm
  have hsupp : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ m := by
    intro q hq hqd
    have h1 : q ∣ 1806 := hq.dvd_of_dvd_pow (dvd_trans hqd hdvd)
    have h2 : q ∣ p * m := dvd_trans h1 (dvd_trans (dvd_pow_self 1806 (by norm_num)) h1806)
    rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
    · exfalso
      have h4 : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp h3
      rw [h4] at h1
      exact hnd h1
    · exact h3
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hprime.one_lt
  refine ⟨(p - 1) * m, Nat.mul_pos (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hm0), ?_, ?_⟩
  · intro h
    have hlt : (p - 1) * m < p * m :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_one_lt hprime.ne_zero) (Nat.pos_of_ne_zero hm0)
    exact absurd h (Nat.ne_of_lt hlt)
  · rw [a014573_totient_mul (p - 1) m hp1 hm0 hsupp, Nat.totient_mul hcop, Nat.totient_prime hprime]
