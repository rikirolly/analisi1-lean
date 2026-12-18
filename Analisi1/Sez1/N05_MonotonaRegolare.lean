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

/-- Limite destro di una funzione monotona crescente su `(a, b)` in un punto interno `x₀ ∈ (a, b)`:
esiste `L⁺ = inf {f x | x ∈ (x₀, b)}` finito con `f x₀ ≤ L⁺` e `f(x) → L⁺` per `x → x₀⁺`. -/
theorem funzione_monotona_limite_destro {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmono : MonotoneOn f (Set.Ioo a b)) :
    ∃ L : ℝ, f x₀ ≤ L ∧ Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds L) := by
  let S : Set ℝ := f '' Set.Ioo x₀ b
  have hne : S.Nonempty := ⟨f ((x₀ + b) / 2), (x₀ + b) / 2, ⟨by linarith [hx₀.2], by linarith [hx₀.2]⟩, rfl⟩
  have hbdd : BddBelow S := ⟨f x₀, by
    rintro _ ⟨x, hx, rfl⟩
    exact hmono hx₀ ⟨lt_trans hx₀.1 hx.1, hx.2⟩ hx.1.le⟩
  obtain ⟨L, hL⟩ := completezza_inf hne hbdd
  have hle : f x₀ ≤ L := hL.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact hmono hx₀ ⟨lt_trans hx₀.1 hx.1, hx.2⟩ hx.1.le
  refine ⟨L, hle, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hnot : ¬ (∀ y ∈ S, L + ε ≤ y) := fun h => by linarith [hL.2 h]
  push Not at hnot
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := hnot
  refine ⟨x₁ - x₀, by linarith [hx₁.1], fun x hx hdist => ?_⟩
  have hx_gt : x₀ < x := hx
  have hx_lt : x < x₁ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist
    linarith
  have hx_mem : x ∈ Set.Ioo x₀ b := ⟨hx_gt, lt_trans hx_lt hx₁.2⟩
  have hlow : L ≤ f x := hL.1 ⟨x, hx_mem, rfl⟩
  have hup : f x ≤ f x₁ := hmono ⟨lt_trans hx₀.1 hx_gt, hx_mem.2⟩ ⟨lt_trans hx₀.1 hx₁.1, hx₁.2⟩ hx_lt.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Limite sinistro di una funzione monotona crescente su `(a, b)` in un punto interno `x₀ ∈ (a, b)`:
esiste `L⁻ = sup {f x | x ∈ (a, x₀)}` finito con `L⁻ ≤ f x₀` e `f(x) → L⁻` per `x → x₀⁻`. -/
theorem funzione_monotona_limite_sinistro {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmono : MonotoneOn f (Set.Ioo a b)) :
    ∃ L : ℝ, L ≤ f x₀ ∧ Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds L) := by
  let S : Set ℝ := f '' Set.Ioo a x₀
  have hne : S.Nonempty := ⟨f ((a + x₀) / 2), (a + x₀) / 2, ⟨by linarith [hx₀.1], by linarith [hx₀.1]⟩, rfl⟩
  have hbdd : BddAbove S := ⟨f x₀, by
    rintro _ ⟨x, hx, rfl⟩
    exact hmono ⟨hx.1, lt_trans hx.2 hx₀.2⟩ hx₀ hx.2.le⟩
  obtain ⟨L, hL⟩ := completezza_sup hne hbdd
  have hle : L ≤ f x₀ := hL.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact hmono ⟨hx.1, lt_trans hx.2 hx₀.2⟩ hx₀ hx.2.le
  refine ⟨L, hle, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hnot : ¬ (∀ y ∈ S, y ≤ L - ε) := fun h => by linarith [hL.2 h]
  push Not at hnot
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_gt⟩ := hnot
  refine ⟨x₀ - x₁, by linarith [hx₁.2], fun x hx hdist => ?_⟩
  have hx_lt : x < x₀ := hx
  have hx_gt : x₁ < x := by
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
    linarith
  have hx_mem : x ∈ Set.Ioo a x₀ := ⟨lt_trans hx₁.1 hx_gt, hx_lt⟩
  have hup : f x ≤ L := hL.1 ⟨x, hx_mem, rfl⟩
  have hlow : f x₁ ≤ f x := hmono ⟨hx₁.1, lt_trans hx₁.2 hx₀.2⟩ ⟨hx_mem.1, lt_trans hx_lt hx₀.2⟩ hx_gt.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Funzione monotona su `(a, b)`: ha solo discontinuità di salto (i limiti destro e sinistro
esistono finiti con `L⁻ ≤ f x₀ ≤ L⁺`, e `f` è continua in `x₀` se e solo se `L⁻ = L⁺`). -/
theorem funzione_monotona_solo_salto {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmono : MonotoneOn f (Set.Ioo a b)) :
    ∃ L_sin L_des : ℝ,
      L_sin ≤ f x₀ ∧ f x₀ ≤ L_des ∧
      Tendsto f (nhdsWithin x₀ (Set.Iio x₀)) (nhds L_sin) ∧
      Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds L_des) ∧
      (ContinuousAt f x₀ ↔ L_sin = L_des) := by
  obtain ⟨L_sin, hle1, ht_sin⟩ := funzione_monotona_limite_sinistro hx₀ hmono
  obtain ⟨L_des, hle2, ht_des⟩ := funzione_monotona_limite_destro hx₀ hmono
  refine ⟨L_sin, L_des, hle1, hle2, ht_sin, ht_des, ?_⟩
  constructor
  · intro hcont
    have hL : L_sin = f x₀ := tendsto_nhds_unique ht_sin (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hR : L_des = f x₀ := tendsto_nhds_unique ht_des (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    linarith
  · intro heq
    have hfx : f x₀ = L_sin := le_antisymm (by linarith) hle1
    rw [ContinuousAt, hfx]
    have hR : Tendsto f (nhdsWithin x₀ (Set.Ioi x₀)) (nhds L_sin) := heq ▸ ht_des
    have hne : Tendsto f (nhdsWithin x₀ ({x₀}ᶜ)) (nhds L_sin) := by
      have hu : ({x₀}ᶜ : Set ℝ) = Set.Iio x₀ ∪ Set.Ioi x₀ := by
        ext x; constructor
        · intro h; exact lt_or_gt_of_ne h
        · rintro (h | h); exact ne_of_lt h; exact ne_of_gt h
      rw [hu, nhdsWithin_union]
      exact ht_sin.sup hR
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have h1 : ∀ᶠ x in nhdsWithin x₀ ({x₀}ᶜ), dist (f x) L_sin < ε :=
      hne.eventually (Metric.ball_mem_nhds L_sin hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, h⟩ := h1
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hxeq : x = x₀
    · subst hxeq; simp [hfx, hε]
    · exact h hx hxeq

end Analisi1
