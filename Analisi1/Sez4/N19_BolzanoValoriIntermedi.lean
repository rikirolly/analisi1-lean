import Analisi1.Sez1.N01_Completezza

/-!
# Nodo 19 · Teorema di Bolzano (degli zeri) e dei valori intermedi

Dipende da: `N01_Completezza`.
- `teorema_bolzano`: se `f` è continua su `[a, b]` con `f a ≤ 0` e `0 ≤ f b`, esiste `c ∈ [a, b]`
  tale che `f c = 0`. Dimostrato direttamente con `completezza_sup` su `{x ∈ [a, b] | f x ≤ 0}`.
- `teorema_valori_intermedi`: se `f` è continua su `[a, b]`, `f` assume tutti i valori compresi
  tra `f a` e `f b`.
-/

open Filter Topology Set

namespace Analisi1

/-- Teorema di Bolzano (degli zeri): se `f` è continua su `[a, b]`, `f a ≤ 0` e `0 ≤ f b`,
esiste `c ∈ [a, b]` con `f c = 0`. -/
theorem teorema_bolzano {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c ∈ Icc a b, f c = 0 := by
  let S : Set ℝ := {x ∈ Icc a b | f x ≤ 0}
  have hne : S.Nonempty := ⟨a, left_mem_Icc.mpr hab, ha⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  obtain ⟨c, hc⟩ := completezza_sup hne hbdd
  have hc_ge : a ≤ c := hc.1 ⟨left_mem_Icc.mpr hab, ha⟩
  have hc_le : c ≤ b := hc.2 fun x hx => hx.1.2
  have hc_mem : c ∈ Icc a b := ⟨hc_ge, hc_le⟩
  have hfc_le : f c ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ x in nhdsWithin c (Icc a b), 0 < f x :=
      (hcont c hc_mem).tendsto.eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    have hnot : ¬ (∀ x ∈ S, x ≤ c - δ) := fun hle => by linarith [hc.2 hle]
    push Not at hnot
    obtain ⟨x, hxS, hx_gt⟩ := hnot
    have hx_le : x ≤ c := hc.1 hxS
    have hdist : dist x c < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    linarith [h hdist hxS.1, hxS.2]
  have hfc_ge : 0 ≤ f c := by
    by_contra hneg
    push Not at hneg
    have hcb : c < b := by
      rcases eq_or_lt_of_le hc_le with heq | hlt
      · exfalso; rw [heq] at hneg; linarith
      · exact hlt
    have hev : ∀ᶠ x in nhdsWithin c (Icc a b), f x < 0 :=
      (hcont c hc_mem).tendsto.eventually (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    let x := min (c + δ / 2) b
    have hx_gt : c < x := lt_min (by linarith) hcb
    have hx_mem : x ∈ Icc a b := ⟨by linarith, min_le_right _ _⟩
    have hdist : dist x c < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (c + δ / 2) b]
    have hfx : f x < 0 := h hdist hx_mem
    have hxS : x ∈ S := ⟨hx_mem, hfx.le⟩
    linarith [hc.1 hxS]
  exact ⟨c, hc_mem, le_antisymm hfc_le hfc_ge⟩

/-- Teorema dei valori intermedi: per ogni `y` compreso tra `f a` e `f b` (in qualsiasi ordine),
esiste `c ∈ [a, b]` tale che `f c = y`. -/
theorem teorema_valori_intermedi {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hy : (f a ≤ y ∧ y ≤ f b) ∨ (f b ≤ y ∧ y ≤ f a)) :
    ∃ c ∈ Icc a b, f c = y := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, h0⟩ := teorema_bolzano (f := fun x => f x - y) hab
      (hcont.sub continuousOn_const) (by linarith) (by linarith)
    exact ⟨c, hc, by linarith⟩
  · obtain ⟨c, hc, h0⟩ := teorema_bolzano (f := fun x => y - f x) hab
      (continuousOn_const.sub hcont) (by linarith) (by linarith)
    exact ⟨c, hc, by linarith⟩

/-- Immagine continua di un intervallo: se `I` è un intervallo (`OrdConnected`) e `f` è continua
su `I`, allora `f '' I` è un intervallo (contiene ogni valore compreso tra due suoi punti). -/
theorem immagine_intervallo_ordConnected {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hcont : ContinuousOn f I) :
    (f '' I).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ y ⟨hy1, hy2⟩
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ I := hI.out ha hb
    obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hab (hcont.mono hsub) (Or.inl ⟨hy1, hy2⟩)
    exact ⟨c, hsub hc, hfc⟩
  · have hsub : Icc b a ⊆ I := hI.out hb ha
    obtain ⟨c, hc, hfc⟩ := teorema_valori_intermedi hba (hcont.mono hsub) (Or.inr ⟨hy1, hy2⟩)
    exact ⟨c, hsub hc, hfc⟩

end Analisi1
