import Analisi1.Sez1.N02_Archimede
import Analisi1.Sez2.N08_Weierstrass
import Analisi1.Sez4.N23_HeineCantor

/-!
# Nodo 24 · Funzione continua ⇒ integrabile (secondo Darboux e Riemann/IntervalIntegrable)

Dipende da: `N02_Archimede` (`proprieta_archimedea`), `N08_Weierstrass` (`teorema_weierstrass`
per massimo e minimo raggiunti su ogni sottointervallo) e `N23_HeineCantor` (`heine_cantor_eps_delta`).
Dimostriamo esplicitamente che per ogni `ε > 0` esiste una partizione uniforme di `[a, b]` in
`n` sottointervalli tale che la differenza tra somma superiore e somma inferiore di Darboux è `< ε`
(`continua_darboux_integrabile`), e includiamo il ponte verso `IntervalIntegrable` di Mathlib.
-/

open Set Finset MeasureTheory

namespace Analisi1

/-- `k`-esimo estremo della partizione uniforme di `[a, b]` in `n` sottointervalli. -/
noncomputable def nodoUniforme (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * (b - a) / n

/-- `k`-esimo sottointervallo `[x_k, x_{k+1}]` della partizione uniforme. -/
noncomputable def subIntervallo (a b : ℝ) (n k : ℕ) : Set ℝ :=
  Icc (nodoUniforme a b n k) (nodoUniforme a b n (k + 1))

/-- Somma superiore di Darboux sulla partizione uniforme di `[a, b]` in `n` parti. -/
noncomputable def sommaSuperiore (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, sSup (f '' subIntervallo a b n k) * ((b - a) / n)

/-- Somma inferiore di Darboux sulla partizione uniforme di `[a, b]` in `n` parti. -/
noncomputable def sommaInferiore (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, sInf (f '' subIntervallo a b n k) * ((b - a) / n)

/-- Definizione di integrabilità secondo Darboux (con partizioni uniformi). -/
def DarbouxIntegrabileOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ sommaSuperiore f a b n - sommaInferiore f a b n < ε

/-- Teorema: ogni funzione continua su `[a, b]` è integrabile secondo Darboux.
Dimostrazione esplicita tramite `heine_cantor_eps_delta`. -/
theorem continua_darboux_integrabile {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    DarbouxIntegrabileOn f a b := by
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨1, by omega, ?_⟩
    simp [sommaSuperiore, sommaInferiore, hε]
  · have hba_pos : 0 < b - a := by linarith
    obtain ⟨δ, hδ, huc⟩ := heine_cantor_eps_delta hf (ε / (2 * (b - a))) (by positivity)
    obtain ⟨n, hn⟩ := proprieta_archimedea ((b - a) / δ)
    have hn_pos_R : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_R
    have hstep_lt : (b - a) / n < δ := by
      rw [div_lt_iff₀ hn_pos_R]
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    refine ⟨n, hn_pos, ?_⟩
    have hsub_le : ∀ k ∈ Finset.range n,
        sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k) ≤
          ε / (2 * (b - a)) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub_Icc : subIntervallo a b n k ⊆ Icc a b := by
        intro x hx
        have hlo : a ≤ nodoUniforme a b n k := by
          unfold nodoUniforme
          have : 0 ≤ (k : ℝ) * (b - a) / n := by positivity
          linarith
        have hhi : nodoUniforme a b n (k + 1) ≤ b := by
          unfold nodoUniforme
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
          have hfrac : ((k + 1 : ℕ) : ℝ) * (b - a) / n ≤ b - a := by
            rw [div_le_iff₀ hn_pos_R]
            nlinarith
          linarith
        exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
      have hlen : nodoUniforme a b n (k + 1) - nodoUniforme a b n k = (b - a) / n := by
        unfold nodoUniforme; push_cast; ring
      have hsub_le_len : nodoUniforme a b n k ≤ nodoUniforme a b n (k + 1) := by
        unfold nodoUniforme
        have : (k : ℝ) * (b - a) / n ≤ ((k + 1 : ℕ) : ℝ) * (b - a) / n := by
          apply div_le_div_of_nonneg_right _ hn_pos_R.le
          push_cast; nlinarith [hba_pos]
        linarith
      obtain ⟨⟨x₂, hx₂, hmin⟩, ⟨x₁, hx₁, hmax⟩⟩ :=
        teorema_weierstrass hsub_le_len (hf.mono hsub_Icc)
      have hsup_eq : sSup (f '' subIntervallo a b n k) = f x₁ :=
        IsLUB.csSup_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hmax t ht,
          fun u hu => hu ⟨x₁, hx₁, rfl⟩⟩ ⟨f x₁, x₁, hx₁, rfl⟩
      have hinf_eq : sInf (f '' subIntervallo a b n k) = f x₂ :=
        IsGLB.csInf_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hmin t ht,
          fun u hu => hu ⟨x₂, hx₂, rfl⟩⟩ ⟨f x₂, x₂, hx₂, rfl⟩
      have hdx : |x₁ - x₂| < δ := by
        have hle : |x₁ - x₂| ≤ (b - a) / n := by
          rw [abs_le]
          constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
        exact lt_of_le_of_lt hle hstep_lt
      have hdf := huc x₁ (hsub_Icc hx₁) x₂ (hsub_Icc hx₂) hdx
      rw [hsup_eq, hinf_eq]
      exact le_trans (le_abs_self _) hdf.le
    calc sommaSuperiore f a b n - sommaInferiore f a b n
        = ∑ k ∈ Finset.range n,
            (sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k)) *
              ((b - a) / n) := by
          unfold sommaSuperiore sommaInferiore
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ _k ∈ Finset.range n, (ε / (2 * (b - a))) * ((b - a) / n) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hsub_le k hk) (by positivity)
      _ = (n : ℝ) * ((ε / (2 * (b - a))) * ((b - a) / n)) := by
          simp
      _ = ε / 2 := by
          have hba_ne : b - a ≠ 0 := by linarith
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos_R.ne'
          field_simp
      _ < ε := by linarith

/-- Ponte verso l'integrabilità di Mathlib (`IntervalIntegrable`). -/
theorem continua_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hf.integrableOn_Icc

end Analisi1
