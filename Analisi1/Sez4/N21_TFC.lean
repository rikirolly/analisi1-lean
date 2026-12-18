import Analisi1.Sez4.N20_MediaIntegrale

/-!
# Nodo 21 · Teorema Fondamentale del Calcolo (TFC: `F' = f`)

Dipende da: `N20_MediaIntegrale`.
Se `f` è continua su `[a, b]`, allora la funzione integrale `F(x) = ∫ t in a..x, f t`
è derivabile in ogni punto interno `x₀ ∈ (a, b)` con derivata `F'(x₀) = f(x₀)`.
-/

open Filter Topology Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Teorema fondamentale del calcolo (`F' = f`), dimostrato direttamente da
`teorema_media_integrale_ne`. -/
theorem teorema_fondamentale_calcolo {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hx₀ : x₀ ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f x₀) x₀ := by
  have hint : ∀ x ∈ Icc a b, IntervalIntegrable f volume a x := fun x hx => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
    exact (hcont.mono (Icc_subset_Icc_right hx.2)).integrableOn_Icc
  have hint_sub : ∀ x ∈ Icc a b, IntervalIntegrable f volume x₀ x := fun x hx => by
    rcases le_total x₀ x with hle | hle
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (hcont.mono (Icc_subset_Icc hx₀.1.le hx.2)).integrableOn_Icc
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
        (hcont.mono (Icc_subset_Icc hx.1 hx₀.2.le)).integrableOn_Icc).symm
  have hfc : ContinuousAt f x₀ := hcont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
  rw [hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ_f⟩ := Metric.continuousAt_iff.mp hfc ε hε
  refine ⟨min δ₁ (min (x₀ - a) (b - x₀)),
    lt_min hδ₁ (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])), ?_⟩
  intro x hne hdist
  have hx_lt_d1 : |x - x₀| < δ₁ := by
    rw [Real.dist_eq] at hdist
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hx_mem : x ∈ Icc a b := by
    rw [Real.dist_eq] at hdist
    have h1 : |x - x₀| < x₀ - a :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : |x - x₀| < b - x₀ :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  have hdiff_int : (∫ t in a..x, f t) - (∫ t in a..x₀, f t) = ∫ t in x₀..x, f t := by
    have hadd := integral_add_adjacent_intervals (hint x₀ (Ioo_subset_Icc_self hx₀)) (hint_sub x hx_mem)
    linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := teorema_media_integrale_ne hcont (Ioo_subset_Icc_self hx₀) hx_mem hne
  have hc_dist : dist c x₀ < δ₁ := by
    rw [Real.dist_eq]
    have hle : |c - x₀| ≤ |x - x₀| := by
      rcases le_total x₀ x with hle | hle
      · rw [uIcc_of_le hle] at hc_mem
        rw [abs_of_nonneg (by linarith [hc_mem.1]), abs_of_nonneg (by linarith)]
        linarith [hc_mem.2]
      · rw [uIcc_of_ge hle] at hc_mem
        rw [abs_of_nonpos (by linarith [hc_mem.2]), abs_of_nonpos (by linarith)]
        linarith [hc_mem.1]
    exact lt_of_le_of_lt hle hx_lt_d1
  have hslope : slope (fun x => ∫ t in a..x, f t) x₀ x = f c := by
    rw [slope_def_field, hdiff_int, hc_eq]
  rw [hslope]
  exact hδ_f hc_dist

/-- Continuità della funzione integrale `F(x) = ∫ t in a..x, f t` su `[a, b]`
(utile per Torricelli–Barrow). -/
theorem continua_funzione_integrale {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
  have hint : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hcont.integrableOn_Icc
  have h := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hint
  simpa [uIcc_of_le hab] using h

end Analisi1
