import Analisi1.Sez2.N08_Weierstrass
import Analisi1.Sez4.N19_BolzanoValoriIntermedi

/-!
# Nodo 20 · Teorema della media integrale

Dipende da: `N19_BolzanoValoriIntermedi` (e `N08_Weierstrass` per minimo e massimo su `[a, b]`).
Se `f` è continua su `[a, b]` (`a < b`), esiste `c ∈ [a, b]` tale che
`∫ x in a..b, f x = f c * (b - a)`.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Teorema della media integrale per funzioni continue su `[a, b]`:
esiste `c ∈ [a, b]` tale che `∫ x in a..b, f x = f c * (b - a)`. -/
theorem teorema_media_integrale {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∫ x in a..b, f x = f c * (b - a) := by
  obtain ⟨⟨xm, hxm, hmin⟩, ⟨xM, hxM, hmax⟩⟩ := teorema_weierstrass hab.le hcont
  have hint : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hcont.integrableOn_Icc
  have hlow : f xm * (b - a) ≤ ∫ x in a..b, f x := by
    calc f xm * (b - a) = ∫ _ in a..b, f xm := by simp [mul_comm]
      _ ≤ ∫ x in a..b, f x :=
          integral_mono_on hab.le intervalIntegrable_const hint (fun x hx => hmin x hx)
  have hhigh : ∫ x in a..b, f x ≤ f xM * (b - a) := by
    calc ∫ x in a..b, f x ≤ ∫ _ in a..b, f xM :=
          integral_mono_on hab.le hint intervalIntegrable_const (fun x hx => hmax x hx)
      _ = f xM * (b - a) := by simp [mul_comm]
  set avg : ℝ := (∫ x in a..b, f x) / (b - a)
  have hba_pos : 0 < b - a := by linarith
  have havg_low : f xm ≤ avg := (le_div_iff₀ hba_pos).mpr hlow
  have havg_high : avg ≤ f xM := (div_le_iff₀ hba_pos).mpr hhigh
  have hsub : ∃ c ∈ Icc a b, f c = avg := by
    rcases le_total xm xM with hle | hle
    · obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hle
        (hcont.mono (Icc_subset_Icc hxm.1 hxM.2))
        (Or.inl ⟨havg_low, havg_high⟩)
      exact ⟨c, ⟨le_trans hxm.1 hc.1, le_trans hc.2 hxM.2⟩, hfc⟩
    · obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hle
        (hcont.mono (Icc_subset_Icc hxM.1 hxm.2))
        (Or.inr ⟨havg_low, havg_high⟩)
      exact ⟨c, ⟨le_trans hxM.1 hc.1, le_trans hc.2 hxm.2⟩, hfc⟩
  obtain ⟨c, hc, hfc⟩ := hsub
  refine ⟨c, hc, ?_⟩
  rw [hfc]
  simp only [avg]
  field_simp

/-- Versione simmetrica: funziona anche se `x < a` o `a < x`, utile per il TFC. -/
theorem teorema_media_integrale_ne {f : ℝ → ℝ} {a b x₀ x : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hne : x ≠ x₀) :
    ∃ c ∈ uIcc x₀ x, (∫ t in x₀..x, f t) / (x - x₀) = f c := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, heq⟩ := teorema_media_integrale hlt
      (hcont.mono (Icc_subset_Icc hx.1 hx₀.2))
    refine ⟨c, ?_, ?_⟩
    · rw [uIcc_of_ge hlt.le]; exact hc
    · rw [integral_symm, heq]
      have : x - x₀ ≠ 0 := by linarith
      field_simp; ring
  · obtain ⟨c, hc, heq⟩ := teorema_media_integrale hgt
      (hcont.mono (Icc_subset_Icc hx₀.1 hx.2))
    refine ⟨c, ?_, ?_⟩
    · rw [uIcc_of_le hgt.le]; exact hc
    · rw [heq]
      have : x - x₀ ≠ 0 := by linarith
      field_simp

/-- Immagine continua di un compatto `[a, b]`: `f` assume ogni valore compreso tra il suo minimo
e il suo massimo assoluto, ossia `f '' Icc a b = Icc m M`. -/
theorem immagine_compatto_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) :
    ∃ xm ∈ Icc a b, ∃ xM ∈ Icc a b, f '' Icc a b = Icc (f xm) (f xM) := by
  obtain ⟨⟨xm, hxm, hmin⟩, ⟨xM, hxM, hmax⟩⟩ := teorema_weierstrass hab hcont
  refine ⟨xm, hxm, xM, hxM, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmin x hx, hmax x hx⟩
  · rintro ⟨hy1, hy2⟩
    rcases le_total xm xM with hle | hle
    · obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hle
        (hcont.mono (Icc_subset_Icc hxm.1 hxM.2)) (Or.inl ⟨hy1, hy2⟩)
      exact ⟨c, ⟨le_trans hxm.1 hc.1, le_trans hc.2 hxM.2⟩, hfc⟩
    · obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hle
        (hcont.mono (Icc_subset_Icc hxM.1 hxm.2)) (Or.inr ⟨hy1, hy2⟩)
      exact ⟨c, ⟨le_trans hxM.1 hc.1, le_trans hc.2 hxm.2⟩, hfc⟩

end Analisi1
