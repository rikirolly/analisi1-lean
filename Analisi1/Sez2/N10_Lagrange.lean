import Analisi1.Sez2.N09_RolleFermat

/-!
# Nodo 10 · Teorema di Lagrange (del valor medio)

Dipende da: `N09_RolleFermat`.
Se `f` è continua su `[a, b]` e derivabile su `(a, b)`, esiste `c ∈ (a, b)` tale che
`f'(c) = (f b - f a) / (b - a)`.
-/

open Set

namespace Analisi1

/-- Teorema di Lagrange, dimostrato applicando `teorema_rolle` alla funzione ausiliaria
`g(x) = f(x) - f(a) - ((f b - f a) / (b - a)) * (x - a)`. -/
theorem teorema_lagrange {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, HasDerivAt f ((f b - f a) / (b - a)) c := by
  set m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - f a - m * (x - a)
  have hg_cont : ContinuousOn g (Icc a b) := by
    refine (hcont.sub continuousOn_const).sub ?_
    exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hg_diff : DifferentiableOn ℝ g (Ioo a b) := by
    refine (hdiff.sub (differentiableOn_const _)).sub ?_
    exact (differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _))
  have hg_eq : g a = g b := by
    simp only [g, m]
    have hne : b - a ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨c, hc, hgc⟩ := teorema_rolle hab hg_cont hg_diff hg_eq
  refine ⟨c, hc, ?_⟩
  have hlin : HasDerivAt (fun x => f a + m * (x - a)) m c := by
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 c := (hasDerivAt_id c).sub_const a
    have h2 : HasDerivAt (fun x : ℝ => m * (x - a)) (m * 1) c := h1.const_mul m
    have h := (hasDerivAt_const c (f a)).add h2
    exact h.congr_deriv (by ring)
  have hadd : HasDerivAt (fun x => g x + (f a + m * (x - a))) (0 + m) c := hgc.add hlin
  simpa [g] using hadd

/-- Forma con `deriv f c = (f b - f a) / (b - a)`. -/
theorem teorema_lagrange_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc, hd⟩ := teorema_lagrange hab hcont hdiff
  exact ⟨c, hc, hd.deriv⟩

end Analisi1
