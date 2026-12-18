import Analisi1.Sez1.N05_MonotonaRegolare

/-!
# Nodo 6 · Teorema di Bolzano–Weierstrass

Dipende da: `N05_MonotonaRegolare`.
Ogni successione reale limitata ammette una sottosuccessione convergente.
Dimostrazione classica tramite **punti di picco**: si estrae sempre una sottosuccessione monotona
e poi si applica `monotona_limitata_converge_sup` o `antitona_limitata_converge_inf`.
-/

open Filter Topology

namespace Analisi1

/-- Un indice `n` è un *punto di picco* della successione `a` se `a m ≤ a n` per ogni `m ≥ n`. -/
def IsPeak (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, n ≤ m → a m ≤ a n

/-- Lemma di estrazione: ogni successione reale ammette una sottosuccessione monotona
(crescente o decrescente). -/
theorem esiste_sottosuccessione_monotona (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (a ∘ φ) ∨ Antitone (a ∘ φ)) := by
  classical
  by_cases hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsPeak a n
  · -- Infiniti picchi ⇒ sottosuccessione decrescente
    let next : ℕ → ℕ := fun n => Classical.choose (hinf (n + 1))
    have hnext_ge : ∀ n, n + 1 ≤ next n := fun n => (Classical.choose_spec (hinf (n + 1))).1
    have hnext_peak : ∀ n, IsPeak a (next n) := fun n => (Classical.choose_spec (hinf (n + 1))).2
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0)) (fun _ prev => next prev)
    have hφ_peak : ∀ k, IsPeak a (φ k) := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ j => exact hnext_peak (φ j)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      have := hnext_ge (φ k)
      change φ k < next (φ k)
      omega
    have hanti : Antitone (a ∘ φ) := fun i j hij =>
      hφ_peak i (φ j) (hφ_strict.monotone hij)
    exact ⟨φ, hφ_strict, Or.inr hanti⟩
  · -- Finiti picchi ⇒ oltre un certo N nessun indice è un picco ⇒ sottosuccessione crescente
    push_neg at hinf
    obtain ⟨N, hN⟩ := hinf
    have hup : ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n < m ∧ a n < a m := by
      intro n hn
      have hnp : ¬ IsPeak a n := hN n hn
      unfold IsPeak at hnp
      push_neg at hnp
      obtain ⟨m, hm_ge, hm_gt⟩ := hnp
      refine ⟨m, ?_, hm_gt⟩
      rcases eq_or_lt_of_le hm_ge with rfl | hlt
      · linarith
      · exact hlt
    let step : { n : ℕ // N ≤ n } → { n : ℕ // N ≤ n } := fun ⟨n, hn⟩ =>
      let m := Classical.choose (hup n hn)
      let hm := Classical.choose_spec (hup n hn)
      ⟨m, le_trans hn hm.1.le⟩
    let ψ : ℕ → { n : ℕ // N ≤ n } := Nat.rec ⟨N, le_rfl⟩ (fun _ prev => step prev)
    let φ : ℕ → ℕ := fun k => (ψ k).1
    have hstep_lt : ∀ k, φ k < φ (k + 1) ∧ a (φ k) < a (φ (k + 1)) := fun k =>
      Classical.choose_spec (hup (ψ k).1 (ψ k).2)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hstep_lt k).1
    have hmono : Monotone (a ∘ φ) := monotone_nat_of_le_succ fun k => (hstep_lt k).2.le
    exact ⟨φ, hφ_strict, Or.inl hmono⟩

/-- Teorema di Bolzano–Weierstrass: ogni successione limitata ammette una
sottosuccessione convergente. -/
theorem bolzano_weierstrass {a : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ n : ℕ, |a n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℝ, Tendsto (a ∘ φ) atTop (nhds L) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨φ, hφ, hcase⟩ := esiste_sottosuccessione_monotona a
  rcases hcase with hmono | hanti
  · have hup : BddAbove (Set.range (a ∘ φ)) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hM (φ k))).2⟩
    obtain ⟨L, _, ht⟩ := monotona_limitata_converge_sup hmono hup
    exact ⟨φ, hφ, L, ht⟩
  · have hlow : BddBelow (Set.range (a ∘ φ)) :=
      ⟨-M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hM (φ k))).1⟩
    obtain ⟨L, _, ht⟩ := antitona_limitata_converge_inf hanti hlow
    exact ⟨φ, hφ, L, ht⟩

end Analisi1
