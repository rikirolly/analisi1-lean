import Analisi1.Sez4.N22_TorricelliBarrow

/-!
# Nodo 25 · Equazioni differenziali a variabili separabili

Dipende da: `N22_TorricelliBarrow`.
Per l'EDO `y'(t) = a(t) * b(y(t))` con `b(y(t)) ≠ 0`:
- se `H` è una primitiva di `1 / b` e `A` è una primitiva di `a`, allora
  `H(y(t)) - H(y(t₀)) = A(t) - A(t₀)` (forma implicita generale via Torricelli–Barrow);
- viceversa, ogni funzione derivabile `y` che soddisfa `H(y(t)) - H(y₀) = A(t) - A(t₀)`
  risolve l'EDO `y'(t) = a(t) * b(y(t))`.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Teorema di separazione delle variabili (implicazione diretta):
se `y'(s) = a(s) * b(y(s))` su `[t₀, t]` con `b(y(s)) ≠ 0`, `H` è una primitiva di `1 / b`
e `A` è una primitiva di `a`, allora `H(y(t)) - H(y(t₀)) = A(t) - A(t₀)`. -/
theorem variabili_separabili_implicita {a b y H A : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (ha_cont : ContinuousOn a (Icc t₀ t))
    (hA_cont : ContinuousOn A (Icc t₀ t))
    (hA_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt A (a s) s)
    (hy_cont : ContinuousOn y (Icc t₀ t))
    (hy_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt y (a s * b (y s)) s)
    (hb_ne : ∀ s ∈ Ioo t₀ t, b (y s) ≠ 0)
    (hH_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt H (1 / b (y s)) (y s))
    (hH_cont : ContinuousOn (fun s => H (y s)) (Icc t₀ t)) :
    H (y t) - H (y t₀) = A t - A t₀ := by
  have hcomp_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt (fun r => H (y r)) (a s) s := by
    intro s hs
    have hcomp := (hH_deriv s hs).comp s (hy_deriv s hs)
    refine hcomp.congr_deriv ?_
    have hne := hb_ne s hs
    field_simp
  have h1 : ∫ s in t₀..t, a s = H (y t) - H (y t₀) :=
    teorema_torricelli_barrow ht ha_cont hH_cont hcomp_deriv
  have h2 : ∫ s in t₀..t, a s = A t - A t₀ :=
    teorema_torricelli_barrow ht ha_cont hA_cont hA_deriv
  linarith

/-- Inverso: se `y` è derivabile in `t` e verifica l'equazione implicita
`H (y s) - H y₀ = A s - A t₀` su un intorno di `t`, con `H'(y t) = 1 / b (y t)`,
`b (y t) ≠ 0` e `A'(t) = a t`, allora `y'(t) = a t * b (y t)`. -/
theorem variabili_separabili_verifica {a b y H A : ℝ → ℝ} {t₀ t y₀ : ℝ}
    (himp : (fun s => H (y s) - H y₀) =ᶠ[nhds t] (fun s => A s - A t₀))
    (hy_d : DifferentiableAt ℝ y t)
    (hH_d : HasDerivAt H (1 / b (y t)) (y t))
    (hA_d : HasDerivAt A (a t) t)
    (hb_ne : b (y t) ≠ 0) :
    HasDerivAt y (a t * b (y t)) t := by
  have hlhs : HasDerivAt (fun s => H (y s) - H y₀) ((1 / b (y t)) * deriv y t) t := by
    simpa using (hH_d.comp t hy_d.hasDerivAt).sub_const (H y₀)
  have hrhs : HasDerivAt (fun s => A s - A t₀) (a t) t := by
    simpa using hA_d.sub_const (A t₀)
  have heq : (1 / b (y t)) * deriv y t = a t :=
    (hlhs.congr_of_eventuallyEq himp.symm).unique hrhs
  have hdy : deriv y t = a t * b (y t) := by
    have := congrArg (fun r => r * b (y t)) heq
    field_simp at this
    linarith
  exact hdy ▸ hy_d.hasDerivAt

end Analisi1
