import Analisi1.Sez2.N09_RolleFermat

/-!
# Nodo 12 · Teorema di Cauchy (valor medio generalizzato)

Dipende da: `N09_RolleFermat`.
Se `f, g` sono continue su `[a, b]` e derivabili su `(a, b)`, allora esiste `c ∈ (a, b)` tale che
`(f b - f a) * g'(c) = (g b - g a) * f'(c)`.
-/

open Set

namespace Analisi1

/-- Teorema di Cauchy, dimostrato applicando `teorema_rolle` alla funzione ausiliaria
`h(x) = (f b - f a) * g(x) - (g b - g a) * f(x)`. -/
theorem teorema_cauchy {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ c ∈ Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by
  let h : ℝ → ℝ := fun x => (f b - f a) * g x - (g b - g a) * f x
  have hh_cont : ContinuousOn h (Icc a b) :=
    (continuousOn_const.mul hg_cont).sub (continuousOn_const.mul hf_cont)
  have hh_diff : DifferentiableOn ℝ h (Ioo a b) :=
    ((differentiableOn_const _).mul hg_diff).sub ((differentiableOn_const _).mul hf_diff)
  have hh_eq : h a = h b := by
    simp only [h]; ring
  obtain ⟨c, hc, hhc⟩ := teorema_rolle hab hh_cont hh_diff hh_eq
  refine ⟨c, hc, ?_⟩
  have hfc : HasDerivAt f (deriv f c) c :=
    (hf_diff.differentiableAt (Ioo_mem_nhds hc.1 hc.2)).hasDerivAt
  have hgc : HasDerivAt g (deriv g c) c :=
    (hg_diff.differentiableAt (Ioo_mem_nhds hc.1 hc.2)).hasDerivAt
  have hh_d : HasDerivAt h ((f b - f a) * deriv g c - (g b - g a) * deriv f c) c :=
    (hgc.const_mul (f b - f a)).sub (hfc.const_mul (g b - g a))
  have hzero : (f b - f a) * deriv g c - (g b - g a) * deriv f c = 0 :=
    hh_d.unique hhc
  linarith

/-- Forma frazionaria del teorema di Cauchy quando `g' ≠ 0` su `(a, b)`. -/
theorem teorema_cauchy_ratio {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg'_ne : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    g b ≠ g a ∧ ∃ c ∈ Ioo a b, (f b - f a) / (g b - g a) = deriv f c / deriv g c := by
  have hgb_ne : g b ≠ g a := by
    intro heq
    obtain ⟨c, hc, hgc⟩ := teorema_rolle hab hg_cont hg_diff heq.symm
    exact hg'_ne c hc hgc.deriv
  refine ⟨hgb_ne, ?_⟩
  obtain ⟨c, hc, hmul⟩ := teorema_cauchy hab hf_cont hg_cont hf_diff hg_diff
  refine ⟨c, hc, ?_⟩
  have hd1 : g b - g a ≠ 0 := sub_ne_zero.mpr hgb_ne
  have hd2 : deriv g c ≠ 0 := hg'_ne c hc
  rw [div_eq_div_iff hd1 hd2]
  linarith

end Analisi1
