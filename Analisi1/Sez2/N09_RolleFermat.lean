import Analisi1.Sez2.N08_Weierstrass

/-!
# Nodo 9 · Teorema di Fermat e Teorema di Rolle

Dipende da: `N08_Weierstrass`.
- `teorema_fermat`: se `f` è derivabile in un punto di massimo o minimo locale `x₀`, allora `f'(x₀) = 0`.
- `teorema_rolle`: se `f` è continua su `[a, b]`, derivabile su `(a, b)` e `f a = f b`, allora
  esiste `c ∈ (a, b)` tale che `f'(c) = 0`.
-/

open Filter Topology Set

namespace Analisi1

/-- Teorema di Fermat sui punti stazionari (caso massimo locale). -/
theorem teorema_fermat_max {f : ℝ → ℝ} {x₀ d : ℝ}
    (hmax : IsLocalMax f x₀) (hd : HasDerivAt f d x₀) : d = 0 := by
  have hslope : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x => by
      simp [slope_def_field]
  have hle_zero : d ≤ 0 := by
    have hR : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ (Ioi x₀)) (nhds d) :=
      hslope.mono_left (nhdsWithin_mono x₀ (fun x hx => ne_of_gt hx))
    have hev : ∀ᶠ x in nhdsWithin x₀ (Ioi x₀), (f x - f x₀) / (x - x₀) ≤ 0 := by
      filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hgt
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [show x₀ < x from hgt])
    exact le_of_tendsto hR hev
  have hge_zero : 0 ≤ d := by
    have hL : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ (Iio x₀)) (nhds d) :=
      hslope.mono_left (nhdsWithin_mono x₀ (fun x hx => ne_of_lt hx))
    have hev : ∀ᶠ x in nhdsWithin x₀ (Iio x₀), 0 ≤ (f x - f x₀) / (x - x₀) := by
      filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hlt
      exact div_nonneg_of_nonpos (by linarith) (by linarith [show x < x₀ from hlt])
    exact ge_of_tendsto hL hev
  linarith

/-- Teorema di Fermat (caso minimo locale). -/
theorem teorema_fermat_min {f : ℝ → ℝ} {x₀ d : ℝ}
    (hmin : IsLocalMin f x₀) (hd : HasDerivAt f d x₀) : d = 0 := by
  have h := teorema_fermat_max (f := fun x => -f x) (d := -d) hmin.neg hd.neg
  linarith

/-- Teorema di Rolle, dimostrato direttamente da `teorema_weierstrass` e `teorema_fermat`. -/
theorem teorema_rolle {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (heq : f a = f b) :
    ∃ c ∈ Ioo a b, HasDerivAt f 0 c := by
  obtain ⟨⟨xm, hxm, hmin⟩, ⟨xM, hxM, hmax⟩⟩ := teorema_weierstrass hab.le hcont
  by_cases hM_int : xM ∈ Ioo a b
  · have hloc : IsLocalMax f xM := by
      filter_upwards [Ioo_mem_nhds hM_int.1 hM_int.2] with x hx
      exact hmax x (Ioo_subset_Icc_self hx)
    have hd : HasDerivAt f (deriv f xM) xM :=
      (hdiff.differentiableAt (Ioo_mem_nhds hM_int.1 hM_int.2)).hasDerivAt
    have hzero : deriv f xM = 0 := teorema_fermat_max hloc hd
    exact ⟨xM, hM_int, hzero ▸ hd⟩
  · by_cases hm_int : xm ∈ Ioo a b
    · have hloc : IsLocalMin f xm := by
        filter_upwards [Ioo_mem_nhds hm_int.1 hm_int.2] with x hx
        exact hmin x (Ioo_subset_Icc_self hx)
      have hd : HasDerivAt f (deriv f xm) xm :=
        (hdiff.differentiableAt (Ioo_mem_nhds hm_int.1 hm_int.2)).hasDerivAt
      have hzero : deriv f xm = 0 := teorema_fermat_min hloc hd
      exact ⟨xm, hm_int, hzero ▸ hd⟩
    · -- Sia il massimo sia il minimo cadono agli estremi, dove f a = f b ⇒ f è costante su [a, b]
      have hfM : f xM = f a := by
        rcases eq_or_lt_of_le hxM.1 with rfl | hgt
        · rfl
        · have : xM = b := by
            by_contra hne
            exact hM_int ⟨hgt, lt_of_le_of_ne hxM.2 hne⟩
          rw [this, ← heq]
      have hfm : f xm = f a := by
        rcases eq_or_lt_of_le hxm.1 with rfl | hgt
        · rfl
        · have : xm = b := by
            by_contra hne
            exact hm_int ⟨hgt, lt_of_le_of_ne hxm.2 hne⟩
          rw [this, ← heq]
      let c := (a + b) / 2
      have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      refine ⟨c, hc, ?_⟩
      have hconst : f =ᶠ[nhds c] (fun _ => f a) := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
        have hx' := Ioo_subset_Icc_self hx
        linarith [hmin x hx', hmax x hx', hfM, hfm]
      exact (hasDerivAt_const c (f a)).congr_of_eventuallyEq hconst

end Analisi1
