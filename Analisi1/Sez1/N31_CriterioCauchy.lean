import Analisi1.Sez1.N06_BolzanoWeierstrass

/-!
# Nodo 31 · Criterio di Cauchy per le successioni reali

Dipende da: `N06_BolzanoWeierstrass`.
Una successione reale `(a_n)` converge in `ℝ` se e solo se è di Cauchy:
- `convergente_imp_cauchy`: ogni successione convergente è di Cauchy;
- `cauchy_limitata`: ogni successione di Cauchy è limitata;
- `criterio_cauchy_converge`: ogni successione di Cauchy converge (estrae una sottosuccessione
  convergente tramite `bolzano_weierstrass` e trasferisce il limite all'intera successione);
- `criterio_cauchy`: equivalenza completa.
-/

open Filter Topology

namespace Analisi1

/-- Definizione `ε–N` di successione di Cauchy in `ℝ`. -/
def IsCauchySeq (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

/-- Ogni successione convergente è di Cauchy. -/
theorem convergente_imp_cauchy {a : ℕ → ℝ} {L : ℝ} (hlim : Tendsto a atTop (nhds L)) :
    IsCauchySeq a := by
  rw [Metric.tendsto_atTop] at hlim
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 : |a m - L| < ε / 2 := by simpa [Real.dist_eq] using hN m hm
  have h2 : |a n - L| < ε / 2 := by simpa [Real.dist_eq] using hN n hn
  calc |a m - a n| = |(a m - L) - (a n - L)| := by ring_nf
    _ ≤ |a m - L| + |a n - L| := abs_sub _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Ogni successione di Cauchy è limitata. -/
theorem cauchy_limitata {a : ℕ → ℝ} (hc : IsCauchySeq a) :
    ∃ M : ℝ, ∀ n : ℕ, |a n| ≤ M := by
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k => |a k|)
  refine ⟨max B (|a N| + 1), fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hle : |a n| ≤ B :=
      Finset.le_sup' (f := fun k => |a k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    exact le_trans hle (le_max_left _ _)
  · have hge : N ≤ n := by omega
    have hdiff : |a n - a N| < 1 := hN n hge N le_rfl
    have htri : |a n| ≤ |a n - a N| + |a N| := by
      calc |a n| = |(a n - a N) + a N| := by ring_nf
        _ ≤ |a n - a N| + |a N| := abs_add_le _ _
    exact le_trans (by linarith) (le_max_right _ _)

/-- Ogni successione di Cauchy in `ℝ` converge (dimostrazione via `bolzano_weierstrass`). -/
theorem criterio_cauchy_converge {a : ℕ → ℝ} (hc : IsCauchySeq a) :
    ∃ L : ℝ, Tendsto a atTop (nhds L) := by
  obtain ⟨φ, hφ, L, hL⟩ := bolzano_weierstrass (cauchy_limitata hc)
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hc (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := hL (ε / 2) (by linarith)
  let k₀ : ℕ := max N₁ K
  have hφ_ge : N₁ ≤ φ k₀ := le_trans (le_max_left _ _) (hφ.id_le k₀)
  have hk0_ge : K ≤ k₀ := le_max_right _ _
  have hsub : |a (φ k₀) - L| < ε / 2 := by simpa [Real.dist_eq] using hK k₀ hk0_ge
  refine ⟨N₁, fun n hn => ?_⟩
  have hdist : |a n - a (φ k₀)| < ε / 2 := hN₁ n hn (φ k₀) hφ_ge
  rw [Real.dist_eq]
  calc |a n - L| = |(a n - a (φ k₀)) + (a (φ k₀) - L)| := by ring_nf
    _ ≤ |a n - a (φ k₀)| + |a (φ k₀) - L| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Criterio di Cauchy completo: in `ℝ` una successione converge se e solo se è di Cauchy. -/
theorem criterio_cauchy (a : ℕ → ℝ) :
    (∃ L : ℝ, Tendsto a atTop (nhds L)) ↔ IsCauchySeq a :=
  ⟨fun ⟨_, hlim⟩ => convergente_imp_cauchy hlim, criterio_cauchy_converge⟩

end Analisi1
