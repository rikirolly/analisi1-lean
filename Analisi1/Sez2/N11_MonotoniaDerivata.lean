import Analisi1.Sez2.N10_Lagrange

/-!
# Nodo 11 · Conseguenze di Lagrange: `f' ≥ 0 ⇒ crescente`, `f' = 0 ⇒ costante`

Dipende da: `N10_Lagrange`.
Tutti gli enunciati sono dedotti direttamente da `teorema_lagrange_deriv`.
-/

open Set

namespace Analisi1

/-- Se `f' ≥ 0` su `(a, b)` e `f` è continua su `[a, b]`, allora `f` è crescente su `[a, b]`. -/
theorem crescente_di_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ deriv f x) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub_cc : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hsub_oo : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hlt (hcont.mono hsub_cc) (hdiff.mono hsub_oo)
    have hge : 0 ≤ (f y - f x) / (y - x) := hdc ▸ hpos c (hsub_oo hc)
    have hmul : 0 ≤ f y - f x := (div_nonneg_iff.mp hge).resolve_right (by intro h; linarith) |>.1
    linarith

/-- Se `f' > 0` su `(a, b)` e `f` è continua su `[a, b]`, allora `f` è strettamente crescente su `[a, b]`. -/
theorem strett_crescente_di_deriv_pos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hlt
  have hsub_cc : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hsub_oo : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hlt (hcont.mono hsub_cc) (hdiff.mono hsub_oo)
  have hgt : 0 < (f y - f x) / (y - x) := hdc ▸ hpos c (hsub_oo hc)
  have hmul : 0 < f y - f x := (div_pos_iff_of_pos_right (by linarith)).mp hgt
  linarith

/-- Se `f' ≤ 0` su `(a, b)` e `f` è continua su `[a, b]`, allora `f` è decrescente su `[a, b]`. -/
theorem decrescente_di_deriv_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hneg : ∀ x ∈ Ioo a b, deriv f x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have hmono : MonotoneOn (fun x => -f x) (Icc a b) :=
    crescente_di_deriv_nonneg hcont.neg hdiff.neg fun x hx => by
      change 0 ≤ deriv (-f) x
      rw [deriv.neg]
      linarith [hneg x hx]
  intro x hx y hy hxy
  linarith [hmono hx hy hxy]

/-- Se `f' = 0` su `(a, b)` e `f` è continua su `[a, b]`, allora `f` è costante su `[a, b]`. -/
theorem costante_di_deriv_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hzero : ∀ x ∈ Ioo a b, deriv f x = 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  have hmono : MonotoneOn f (Icc a b) :=
    crescente_di_deriv_nonneg hcont hdiff fun x hx => by rw [hzero x hx]
  have hanti : AntitoneOn f (Icc a b) :=
    decrescente_di_deriv_nonpos hcont hdiff fun x hx => by rw [hzero x hx]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

end Analisi1
