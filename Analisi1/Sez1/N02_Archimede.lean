import Analisi1.Sez1.N01_Completezza

/-!
# Nodo 2 · Proprietà di Archimede

Dipende da: `N01_Completezza`.
Dimostrata per assurdo usando direttamente `completezza_sup` sull'insieme dei numeri naturali `ℕ ⊆ ℝ`.
-/

namespace Analisi1

/-- Proprietà archimedea: per ogni `x : ℝ` esiste `n : ℕ` tale che `x < n`. -/
theorem proprieta_archimedea (x : ℝ) : ∃ n : ℕ, x < n := by
  by_contra h
  push Not at h
  let S : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))
  have hne : S.Nonempty := ⟨0, ⟨0, by simp⟩⟩
  have hbdd : BddAbove S := ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩
  obtain ⟨s, hs⟩ := completezza_sup hne hbdd
  have hnot : ¬ (∀ r ∈ S, r ≤ s - 1) := by
    intro hle
    have := hs.2 hle
    linarith
  push Not at hnot
  obtain ⟨_, ⟨n, rfl⟩, hlt⟩ := hnot
  have hmem : ((n + 1 : ℕ) : ℝ) ∈ S := ⟨n + 1, rfl⟩
  have hle' : ((n + 1 : ℕ) : ℝ) ≤ s := hs.1 hmem
  push_cast at hle'
  linarith

/-- Forma epsilon-N: per ogni `ε > 0` esiste `n : ℕ` positivo con `1 / n < ε`. -/
theorem esiste_inv_nat_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ (1 : ℝ) / n < ε := by
  obtain ⟨n, hn⟩ := proprieta_archimedea (1 / ε)
  have hpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnpos : 0 < n := Nat.cast_pos.mp hpos
  refine ⟨n, hnpos, ?_⟩
  rw [div_lt_iff₀ hpos]
  have := (div_lt_iff₀ hε).mp hn
  linarith

/-- Forma moltiplicativa: se `x > 0`, per ogni `y : ℝ` esiste `n : ℕ` tale che `y < n * x`. -/
theorem esiste_nat_mul_gt {x : ℝ} (hx : 0 < x) (y : ℝ) : ∃ n : ℕ, y < n * x := by
  obtain ⟨n, hn⟩ := proprieta_archimedea (y / x)
  exact ⟨n, (div_lt_iff₀ hx).mp hn⟩

end Analisi1
