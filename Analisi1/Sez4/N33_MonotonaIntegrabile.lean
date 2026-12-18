import Analisi1.Sez1.N02_Archimede
import Analisi1.Sez4.N24_ContinuaIntegrabile

/-!
# Nodo 33 · Funzione monotona ⇒ integrabile (secondo Darboux e Riemann)

Dipende da: `N02_Archimede` (`proprieta_archimedea`) e `N24_ContinuaIntegrabile`
(riutilizza direttamente `sommaSuperiore`, `sommaInferiore` e `DarbouxIntegrabileOn`).
Su una partizione uniforme di `[a, b]` in `n` parti, per una funzione monotona crescente
si ha `sup_{I_k} f = f(x_{k+1})` e `inf_{I_k} f = f(x_k)`: la differenza delle somme di Darboux
è quindi una somma telescopica uguale a `(f b - f a) * (b - a) / n`, che si rende `< ε`
scegliendo `n` abbastanza grande tramite Archimede.
-/

open Set Finset MeasureTheory

namespace Analisi1

/-- Teorema: ogni funzione monotona crescente su `[a, b]` (`a ≤ b`) è integrabile secondo Darboux.
Dimostrazione telescopica esplicita sulle somme di Darboux uniformi. -/
theorem monotona_darboux_integrabile {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b)) :
    DarbouxIntegrabileOn f a b := by
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨1, by omega, ?_⟩
    simp [sommaSuperiore, sommaInferiore, hε]
  · have hba_pos : 0 < b - a := by linarith
    have hfab : 0 ≤ f b - f a := by
      linarith [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
    obtain ⟨n, hn⟩ := proprieta_archimedea (((f b - f a) * (b - a) + 1) / ε)
    have hn_pos_R : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_R
    refine ⟨n, hn_pos, ?_⟩
    have hterm : ∀ k ∈ Finset.range n,
        sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k) =
          f (nodoUniforme a b n (k + 1)) - f (nodoUniforme a b n k) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hlo : a ≤ nodoUniforme a b n k := by
        unfold nodoUniforme
        have : 0 ≤ (k : ℝ) * (b - a) / n := by positivity
        linarith
      have hhi : nodoUniforme a b n (k + 1) ≤ b := by
        unfold nodoUniforme
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
        have hfrac : ((k + 1 : ℕ) : ℝ) * (b - a) / n ≤ b - a := by
          rw [div_le_iff₀ hn_pos_R]; nlinarith
        linarith
      have hstep_le : nodoUniforme a b n k ≤ nodoUniforme a b n (k + 1) := by
        unfold nodoUniforme
        have : (k : ℝ) * (b - a) / n ≤ ((k + 1 : ℕ) : ℝ) * (b - a) / n := by
          apply div_le_div_of_nonneg_right _ hn_pos_R.le
          push_cast; nlinarith [hba_pos]
        linarith
      have hxk_mem : nodoUniforme a b n k ∈ Icc a b := ⟨hlo, le_trans hstep_le hhi⟩
      have hxk1_mem : nodoUniforme a b n (k + 1) ∈ Icc a b := ⟨le_trans hlo hstep_le, hhi⟩
      have hsub_Icc : subIntervallo a b n k ⊆ Icc a b := fun x hx =>
        ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
      have hsup_eq : sSup (f '' subIntervallo a b n k) = f (nodoUniforme a b n (k + 1)) := by
        refine IsLUB.csSup_eq ⟨?_, ?_⟩
          ⟨f (nodoUniforme a b n (k + 1)), nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩
        · rintro _ ⟨t, ht, rfl⟩
          exact hmono (hsub_Icc ht) hxk1_mem ht.2
        · intro u hu
          exact hu ⟨nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩
      have hinf_eq : sInf (f '' subIntervallo a b n k) = f (nodoUniforme a b n k) := by
        refine IsGLB.csInf_eq ⟨?_, ?_⟩
          ⟨f (nodoUniforme a b n k), nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩
        · rintro _ ⟨t, ht, rfl⟩
          exact hmono hxk_mem (hsub_Icc ht) ht.1
        · intro u hu
          exact hu ⟨nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩
      rw [hsup_eq, hinf_eq]
    have htele : ∑ k ∈ Finset.range n,
        (f (nodoUniforme a b n (k + 1)) - f (nodoUniforme a b n k)) = f b - f a := by
      have hsum := Finset.sum_range_sub (fun k => f (nodoUniforme a b n k)) n
      have h0 : nodoUniforme a b n 0 = a := by simp [nodoUniforme]
      have hn_eq : nodoUniforme a b n n = b := by
        unfold nodoUniforme
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos_R.ne'
        field_simp; ring
      rw [hsum, h0, hn_eq]
    have hdiff_eq : sommaSuperiore f a b n - sommaInferiore f a b n =
        (f b - f a) * ((b - a) / n) := by
      unfold sommaSuperiore sommaInferiore
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.range n,
            (sSup (f '' subIntervallo a b n k) * ((b - a) / n) -
              sInf (f '' subIntervallo a b n k) * ((b - a) / n))
          = (∑ k ∈ Finset.range n,
              (sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k))) *
              ((b - a) / n) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k ∈ Finset.range n,
              (f (nodoUniforme a b n (k + 1)) - f (nodoUniforme a b n k))) * ((b - a) / n) := by
            congr 1
            exact Finset.sum_congr rfl hterm
        _ = (f b - f a) * ((b - a) / n) := by rw [htele]
    rw [hdiff_eq]
    have hlt1 : (f b - f a) * (b - a) + 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    have hlt2 : (f b - f a) * (b - a) < (n : ℝ) * ε := by linarith
    calc (f b - f a) * ((b - a) / n)
        = (f b - f a) * (b - a) / n := by ring
      _ < ε := (div_lt_iff₀ hn_pos_R).mpr (by linarith)

/-- Versione per funzioni monotone decrescenti: dedotta passando a `-f`. -/
theorem antitona_darboux_integrabile {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hanti : AntitoneOn f (Icc a b)) :
    DarbouxIntegrabileOn f a b := by
  have hmono : MonotoneOn (fun x => -f x) (Icc a b) := fun x hx y hy hxy =>
    neg_le_neg (hanti hx hy hxy)
  intro ε hε
  obtain ⟨n, hnpos, hn⟩ := monotona_darboux_integrabile hab hmono ε hε
  refine ⟨n, hnpos, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [sommaSuperiore, sommaInferiore, hε]
  · have hswap : ∀ k ∈ Finset.range n,
        sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k) =
          sSup ((fun x => -f x) '' subIntervallo a b n k) -
          sInf ((fun x => -f x) '' subIntervallo a b n k) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hn_pos_R : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      have hba_pos : 0 < b - a := by linarith
      have hlo : a ≤ nodoUniforme a b n k := by
        unfold nodoUniforme
        have : 0 ≤ (k : ℝ) * (b - a) / n := by positivity
        linarith
      have hhi : nodoUniforme a b n (k + 1) ≤ b := by
        unfold nodoUniforme
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
        have hfrac : ((k + 1 : ℕ) : ℝ) * (b - a) / n ≤ b - a := by
          rw [div_le_iff₀ hn_pos_R]; nlinarith
        linarith
      have hstep_le : nodoUniforme a b n k ≤ nodoUniforme a b n (k + 1) := by
        unfold nodoUniforme
        have : (k : ℝ) * (b - a) / n ≤ ((k + 1 : ℕ) : ℝ) * (b - a) / n := by
          apply div_le_div_of_nonneg_right _ hn_pos_R.le
          push_cast; nlinarith [hba_pos]
        linarith
      have hsub_Icc : subIntervallo a b n k ⊆ Icc a b := fun x hx =>
        ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
      have hxk_mem : nodoUniforme a b n k ∈ Icc a b := ⟨hlo, le_trans hstep_le hhi⟩
      have hxk1_mem : nodoUniforme a b n (k + 1) ∈ Icc a b := ⟨le_trans hlo hstep_le, hhi⟩
      have h1 : sSup (f '' subIntervallo a b n k) = f (nodoUniforme a b n k) :=
        IsLUB.csSup_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hanti hxk_mem (hsub_Icc ht) ht.1,
          fun u hu => hu ⟨nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩⟩
          ⟨f (nodoUniforme a b n k), nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩
      have h2 : sInf (f '' subIntervallo a b n k) = f (nodoUniforme a b n (k + 1)) :=
        IsGLB.csInf_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hanti (hsub_Icc ht) hxk1_mem ht.2,
          fun u hu => hu ⟨nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩⟩
          ⟨f (nodoUniforme a b n (k + 1)), nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩
      have h3 : sSup ((fun x => -f x) '' subIntervallo a b n k) = -f (nodoUniforme a b n (k + 1)) :=
        IsLUB.csSup_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hmono (hsub_Icc ht) hxk1_mem ht.2,
          fun u hu => hu ⟨nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩⟩
          ⟨-f (nodoUniforme a b n (k + 1)), nodoUniforme a b n (k + 1), right_mem_Icc.mpr hstep_le, rfl⟩
      have h4 : sInf ((fun x => -f x) '' subIntervallo a b n k) = -f (nodoUniforme a b n k) :=
        IsGLB.csInf_eq ⟨by rintro _ ⟨t, ht, rfl⟩; exact hmono hxk_mem (hsub_Icc ht) ht.1,
          fun u hu => hu ⟨nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩⟩
          ⟨-f (nodoUniforme a b n k), nodoUniforme a b n k, left_mem_Icc.mpr hstep_le, rfl⟩
      rw [h1, h2, h3, h4]; ring
    have heq : sommaSuperiore f a b n - sommaInferiore f a b n =
        sommaSuperiore (fun x => -f x) a b n - sommaInferiore (fun x => -f x) a b n := by
      unfold sommaSuperiore sommaInferiore
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := hswap k hk
      calc sSup (f '' subIntervallo a b n k) * ((b - a) / n) -
              sInf (f '' subIntervallo a b n k) * ((b - a) / n)
          = (sSup (f '' subIntervallo a b n k) - sInf (f '' subIntervallo a b n k)) * ((b - a) / n) := by ring
        _ = (sSup ((fun x => -f x) '' subIntervallo a b n k) -
              sInf ((fun x => -f x) '' subIntervallo a b n k)) * ((b - a) / n) := by rw [this]
        _ = sSup ((fun x => -f x) '' subIntervallo a b n k) * ((b - a) / n) -
              sInf ((fun x => -f x) '' subIntervallo a b n k) * ((b - a) / n) := by ring
    rwa [heq]

/-- Ponte verso l'integrabilità di Mathlib (`IntervalIntegrable`) per funzioni monotone su `[a, b]`. -/
theorem monotona_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  have h : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  exact h.intervalIntegrable

end Analisi1
