import Analisi1.Sez1.N02_Archimede

/-!
# Nodo 3 · Densità di ℚ in ℝ

Dipende da: `N02_Archimede`.
Tra due reali distinti `x < y` esiste sempre un numero razionale `q` con `x < q < y`.
-/

namespace Analisi1

/-- Lemma ausiliario: per ogni `t : ℝ` esiste un intero `k : ℤ` tale che `t < k ≤ t + 1`. -/
private lemma esiste_intero_tra (t : ℝ) : ∃ k : ℤ, t < k ∧ (k : ℝ) ≤ t + 1 := by
  classical
  have h_pos : ∀ s : ℝ, 0 ≤ s → ∃ m : ℕ, s < m ∧ (m : ℝ) ≤ s + 1 := by
    intro s hs
    have hex : ∃ m : ℕ, s < m := proprieta_archimedea s
    let m := Nat.find hex
    have hm : s < m := Nat.find_spec hex
    refine ⟨m, hm, ?_⟩
    cases hm_eq : m with
    | zero =>
      simp only [hm_eq, Nat.cast_zero] at hm ⊢
      linarith
    | succ r =>
      have hmin : ¬ (s < r) := Nat.find_min hex (by omega)
      push Not at hmin
      simp only [Nat.cast_succ]
      linarith
  by_cases ht : 0 ≤ t
  · obtain ⟨m, h1, h2⟩ := h_pos t ht
    exact ⟨m, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · push Not at ht
    obtain ⟨n, hn⟩ := proprieta_archimedea (-t)
    have hshift : 0 ≤ t + n := by linarith
    obtain ⟨m, h1, h2⟩ := h_pos (t + n) hshift
    refine ⟨(m : ℤ) - n, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

/-- Densità di ℚ in ℝ: se `x < y`, esiste `q : ℚ` tale che `x < q < y`. -/
theorem densita_razionali {x y : ℝ} (hxy : x < y) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y := by
  have hdiff : 0 < y - x := by linarith
  obtain ⟨n, hnpos, hn⟩ := esiste_inv_nat_lt hdiff
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hgap : (n : ℝ) * x + 1 < (n : ℝ) * y := by
    have := (div_lt_iff₀ hnR).mp hn
    linarith
  obtain ⟨k, hk1, hk2⟩ := esiste_intero_tra ((n : ℝ) * x)
  refine ⟨(k : ℚ) / (n : ℚ), ?_, ?_⟩
  · push_cast
    exact (lt_div_iff₀ hnR).mpr (by linarith)
  · push_cast
    exact (div_lt_iff₀ hnR).mpr (by linarith)

end Analisi1
