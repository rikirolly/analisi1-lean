import Analisi1.Sez3.N17_TaylorPeano

/-!
# Nodo 18 · `f''(x₀) > 0 ⇒ convessa in x₀` (sopra la retta tangente)

Dipende da: `N17_TaylorPeano`.
Applicando `test_pari_minimo` (con `n = 2`) allo scarto dalla retta tangente
`g(x) = f(x) - f(x₀) - f'(x₀) * (x - x₀)`, si dimostra che in un intorno forato di `x₀`
il grafico di `f` sta strettamente sopra la retta tangente (e sotto se `f''(x₀) < 0`).
-/

namespace Analisi1

/-- Se `f''(x₀) > 0`, allora in un intorno forato di `x₀` il grafico di `f` sta strettamente
sopra la retta tangente: `f(x₀) + f'(x₀) * (x - x₀) < f(x)`. -/
theorem convessa_in_x0 {f : ℝ → ℝ} {x₀ : ℝ}
    (hdiff0 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ f x)
    (hdiff1 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (deriv f) x)
    (hf'' : 0 < iteratedDeriv 2 f x₀) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ →
      f x₀ + deriv f x₀ * (x - x₀) < f x := by
  let g : ℝ → ℝ := fun x => f x - (f x₀ + deriv f x₀ * (x - x₀))
  obtain ⟨δ₀, hδ₀, hd0⟩ := hdiff0
  obtain ⟨δ₁, hδ₁, hd1⟩ := hdiff1
  have hg_d : ∀ x, |x - x₀| < δ₀ → HasDerivAt g (deriv f x - deriv f x₀) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => f x₀ + deriv f x₀ * (t - x₀)) (deriv f x₀) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      exact ((hasDerivAt_const x (f x₀)).add (h1.const_mul (deriv f x₀))).congr_deriv (by ring)
    exact (hd0 x hx).hasDerivAt.sub hlin
  have hg_deriv_eq : ∀ x, |x - x₀| < δ₀ → deriv g x = deriv f x - deriv f x₀ :=
    fun x hx => (hg_d x hx).deriv
  have hg_deriv_ev : deriv g =ᶠ[nhds x₀] fun x => deriv f x - deriv f x₀ := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ₀] with x hx
    exact hg_deriv_eq x (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  have hg_loc : ∀ k : ℕ, k < 2 → ∃ δ > 0, ∀ x, |x - x₀| < δ →
      DifferentiableAt ℝ (iteratedDeriv k g) x := by
    intro k hk
    interval_cases k
    · exact ⟨δ₀, hδ₀, fun x hx => by simpa [iteratedDeriv_zero] using (hg_d x hx).differentiableAt⟩
    · refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx => ?_⟩
      rw [iteratedDeriv_one]
      have hx0 : |x - x₀| < δ₀ := lt_of_lt_of_le hx (min_le_left _ _)
      have hx1 : |x - x₀| < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
      have hev : deriv g =ᶠ[nhds x] fun t => deriv f t - deriv f x₀ := by
        filter_upwards [Metric.ball_mem_nhds x (show 0 < δ₀ - |x - x₀| by linarith)] with t ht
        have htd : |t - x₀| < δ₀ := by
          have : |t - x| < δ₀ - |x - x₀| := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          calc |t - x₀| = |(t - x) + (x - x₀)| := by ring_nf
            _ ≤ |t - x| + |x - x₀| := abs_add_le _ _
            _ < δ₀ := by linarith
        exact hg_deriv_eq t htd
      exact ((hd1 x hx1).sub_const (deriv f x₀)).congr_of_eventuallyEq hev
  have hg_last : DifferentiableAt ℝ (iteratedDeriv 1 g) x₀ := by
    rw [iteratedDeriv_one]
    exact ((hd1 x₀ (by simp [hδ₁])).sub_const (deriv f x₀)).congr_of_eventuallyEq hg_deriv_ev
  have hg_van : ∀ k : ℕ, 1 ≤ k → k < 2 → iteratedDeriv k g x₀ = 0 := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    rw [iteratedDeriv_one, hg_deriv_eq x₀ (by simp [hδ₀]), sub_self]
  have hg_2 : iteratedDeriv 2 g x₀ = iteratedDeriv 2 f x₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hg_deriv_ev.deriv_eq, deriv_sub_const]
  obtain ⟨δ, hδ, hmin⟩ := test_pari_minimo (f := g) (n := 2) (by omega) ⟨1, by omega⟩
    hg_loc hg_last hg_van (by rw [hg_2]; exact hf'')
  refine ⟨δ, hδ, fun x hne hdist => ?_⟩
  have h0 : g x₀ = 0 := by simp [g]
  have hgt := hmin x hne hdist
  rw [h0] at hgt
  simp only [g] at hgt
  linarith

/-- Se `f''(x₀) < 0`, allora in un intorno forato di `x₀` il grafico di `f` sta strettamente
sotto la retta tangente: `f(x) < f(x₀) + f'(x₀) * (x - x₀)`. -/
theorem concava_in_x0 {f : ℝ → ℝ} {x₀ : ℝ}
    (hdiff0 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ f x)
    (hdiff1 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (deriv f) x)
    (hf'' : iteratedDeriv 2 f x₀ < 0) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ →
      f x < f x₀ + deriv f x₀ * (x - x₀) := by
  have hd0 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (fun t => -f t) x := by
    obtain ⟨δ, hδ, h⟩ := hdiff0; exact ⟨δ, hδ, fun x hx => (h x hx).neg⟩
  have hd1 : ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (deriv (-f)) x := by
    obtain ⟨δ, hδ, h⟩ := hdiff1
    exact ⟨δ, hδ, fun x hx => by
      have heq : deriv (-f) = fun t => -deriv f t := by ext t; exact deriv.neg
      rw [heq]; exact (h x hx).neg⟩
  have hf''_neg : 0 < iteratedDeriv 2 (-f) x₀ := by
    rw [iteratedDeriv_neg]; linarith
  obtain ⟨δ, hδ, h⟩ := convessa_in_x0 (f := -f) hd0 hd1 hf''_neg
  refine ⟨δ, hδ, fun x hne hdist => ?_⟩
  have := h x hne hdist
  have hdn : deriv (-f) x₀ = -deriv f x₀ := deriv.neg
  rw [hdn] at this
  simp only [Pi.neg_apply] at this
  linarith

end Analisi1
