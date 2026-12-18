import Analisi1.Sez1.N01_Completezza

/-!
# Nodo 5 · Teorema di regolarità delle successioni monotone

Dipende da: `N01_Completezza`.
Ogni successione monotona ammette limite (finito oppure ±∞).
-/

open Filter Topology

namespace Analisi1

/-- Una successione crescente e superiormente limitata converge al suo estremo superiore. -/
theorem monotona_limitata_converge_sup {a : ℕ → ℝ} (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    ∃ L : ℝ, IsLUB (Set.range a) L ∧ Tendsto a atTop (nhds L) := by
  obtain ⟨L, hL⟩ := completezza_sup (Set.range_nonempty a) hbdd
  refine ⟨L, hL, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnot : ¬ (∀ r ∈ Set.range a, r ≤ L - ε) := by
    intro hle
    have := hL.2 hle
    linarith
  push Not at hnot
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hnot
  refine ⟨N, fun n hn => ?_⟩
  have hle1 : a N ≤ a n := hmono hn
  have hle2 : a n ≤ L := hL.1 ⟨n, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Una successione decrescente e inferiormente limitata converge al suo estremo inferiore. -/
theorem antitona_limitata_converge_inf {a : ℕ → ℝ} (hanti : Antitone a)
    (hbdd : BddBelow (Set.range a)) :
    ∃ L : ℝ, IsGLB (Set.range a) L ∧ Tendsto a atTop (nhds L) := by
  have hmono : Monotone (fun n => -a n) := fun i j hij => neg_le_neg (hanti hij)
  have hbdd' : BddAbove (Set.range (fun n => -a n)) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le_neg (hm ⟨n, rfl⟩)⟩
  obtain ⟨L', hL', htend⟩ := monotona_limitata_converge_sup hmono hbdd'
  refine ⟨-L', ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have := hL'.1 ⟨n, rfl⟩
    linarith
  · intro m hm
    have : L' ≤ -m := hL'.2 (by rintro _ ⟨n, rfl⟩; exact neg_le_neg (hm ⟨n, rfl⟩))
    linarith
  · simpa using htend.neg

/-- Una successione crescente non limitata superiormente diverge a `+∞`. -/
theorem monotona_non_limitata_diverge {a : ℕ → ℝ} (hmono : Monotone a)
    (hnbdd : ¬ BddAbove (Set.range a)) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hnot : ¬ (∀ r ∈ Set.range a, r ≤ M) := fun h => hnbdd ⟨M, h⟩
  push Not at hnot
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hnot
  exact eventually_atTop.mpr ⟨N, fun n hn => le_trans hN.le (hmono hn)⟩

/-- Teorema completo di regolarità: ogni successione monotona ammette limite in `ℝ ∪ {+∞}`. -/
theorem monotona_regolare {a : ℕ → ℝ} (hmono : Monotone a) :
    (∃ L : ℝ, Tendsto a atTop (nhds L)) ∨ Tendsto a atTop atTop := by
  by_cases hbdd : BddAbove (Set.range a)
  · left
    obtain ⟨L, _, ht⟩ := monotona_limitata_converge_sup hmono hbdd
    exact ⟨L, ht⟩
  · right
    exact monotona_non_limitata_diverge hmono hbdd

/-- Una successione decrescente non limitata inferiormente diverge a `-∞`. -/
theorem antitona_non_limitata_diverge {a : ℕ → ℝ} (hanti : Antitone a)
    (hnbdd : ¬ BddBelow (Set.range a)) :
    Tendsto a atTop atBot := by
  have hmono : Monotone (fun n => -a n) := fun i j hij => neg_le_neg (hanti hij)
  have hnbdd' : ¬ BddAbove (Set.range (fun n => -a n)) := by
    rintro ⟨M, hM⟩
    apply hnbdd
    refine ⟨-M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hM ⟨n, rfl⟩
    linarith
  have hdiv : Tendsto (fun n => -a n) atTop atTop := monotona_non_limitata_diverge hmono hnbdd'
  exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun n => by simp

/-- Teorema completo di regolarità per successioni decrescenti: ogni successione decrescente
ammette limite in `ℝ ∪ {-∞}`. -/
theorem antitona_regolare {a : ℕ → ℝ} (hanti : Antitone a) :
    (∃ L : ℝ, Tendsto a atTop (nhds L)) ∨ Tendsto a atTop atBot := by
  by_cases hbdd : BddBelow (Set.range a)
  · left
    obtain ⟨L, _, ht⟩ := antitona_limitata_converge_inf hanti hbdd
    exact ⟨L, ht⟩
  · right
    exact antitona_non_limitata_diverge hanti hbdd

end Analisi1
