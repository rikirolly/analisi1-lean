import Analisi1.Sez2.N11_MonotoniaDerivata
import Analisi1.Sez4.N21_TFC
import Analisi1.Sez4.N22_TorricelliBarrow

/-!
# Nodo 35 · Equazioni differenziali lineari del 1° ordine `y' + a(x) y = b(x)`

Dipende da: `N11_MonotoniaDerivata` (`costante_di_deriv_zero`),
`N21_TFC` (`teorema_fondamentale_calcolo`, `continua_funzione_integrale`) e
`N22_TorricelliBarrow` (`teorema_torricelli_barrow`).
- `edo_lineare1_omogenea`: tutte le soluzioni di `y' + a(x) y = 0` con `y(x₀) = y₀` sono
  date da `y(x) = y₀ * exp(-∫_{x₀}^x a(t) dt)`.
- `edo_lineare1_esistenza`: la formula del fattore integrante risolve `y' + a(x) y = b(x)`
  su `(t₁, t₂)` con `y(x₀) = y₀`.
- `edo_lineare1_unicita`: ogni soluzione di `y' + a(x) y = b(x)` su `[t₁, t₂]` con `y(x₀) = y₀`
  coincide con la formula risolutiva.
- `edo_lineare1_formula_risolutiva`: esistenza e unicità combinate.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Funzione integrale della primitiva di `a` centrata in `x₀`: `A(x) = ∫ t in x₀..x, a t`. -/
noncomputable def primitivaCentrata (a : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ t in x₀..x, a t

/-- Lemma ausiliario: continuità e derivabilità di `primitivaCentrata a x₀` su `[t₁, t₂]`. -/
private lemma primitivaCentrata_props {a : ℝ → ℝ} {t₁ t₂ x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc t₁ t₂) (ha : ContinuousOn a (Icc t₁ t₂)) :
    ContinuousOn (primitivaCentrata a x₀) (Icc t₁ t₂) ∧
    ∀ x ∈ Ioo t₁ t₂, HasDerivAt (primitivaCentrata a x₀) (a x) x := by
  have ht12 : t₁ ≤ t₂ := le_trans hx₀.1 hx₀.2
  have hF_cont : ContinuousOn (fun x => ∫ t in t₁..x, a t) (Icc t₁ t₂) :=
    continua_funzione_integrale ht12 ha
  have hsplit : ∀ x ∈ Icc t₁ t₂,
      primitivaCentrata a x₀ x = (∫ t in t₁..x, a t) - (∫ t in t₁..x₀, a t) := by
    intro x hx
    have hi1 : IntervalIntegrable a volume t₁ x₀ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx₀.1]
      exact (ha.mono (Icc_subset_Icc_right hx₀.2)).integrableOn_Icc
    have hi2 : IntervalIntegrable a volume x₀ x := by
      rcases le_total x₀ x with hle | hle
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
        exact (ha.mono (Icc_subset_Icc hx₀.1 hx.2)).integrableOn_Icc
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
          (ha.mono (Icc_subset_Icc hx.1 hx₀.2)).integrableOn_Icc).symm
    have hadd := integral_add_adjacent_intervals hi1 hi2
    unfold primitivaCentrata
    linarith
  constructor
  · exact (hF_cont.sub continuousOn_const).congr hsplit
  · intro x hx
    have hFd : HasDerivAt (fun u => (∫ t in t₁..u, a t) - (∫ t in t₁..x₀, a t)) (a x) x :=
      (teorema_fondamentale_calcolo ha hx).sub_const _
    refine hFd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
    exact hsplit u hu

/-- Formula esplicita della soluzione di `y' + a(x) y = b(x)` con `y(x₀) = y₀`:
`y(x) = exp(-A(x)) * (y₀ + ∫ t in x₀..x, b(t) * exp(A(t)) dt)`. -/
noncomputable def solLineare1 (a b : ℝ → ℝ) (x₀ y₀ x : ℝ) : ℝ :=
  Real.exp (-primitivaCentrata a x₀ x) *
    (y₀ + ∫ t in x₀..x, b t * Real.exp (primitivaCentrata a x₀ t))

/-- EDO lineare omogenea del 1° ordine `y'(x) + a(x) y(x) = 0` con `y(x₀) = y₀`:
unicità della soluzione `y(x) = y₀ * exp(-∫_{x₀}^x a(t) dt)` (via `costante_di_deriv_zero`). -/
theorem edo_lineare1_omogenea {a y : ℝ → ℝ} {t₁ t₂ x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Icc t₁ t₂) (ha : ContinuousOn a (Icc t₁ t₂))
    (hy_cont : ContinuousOn y (Icc t₁ t₂))
    (hy_ode : ∀ x ∈ Ioo t₁ t₂, HasDerivAt y (-a x * y x) x)
    (hinit : y x₀ = y₀) :
    ∀ x ∈ Icc t₁ t₂, y x = y₀ * Real.exp (-primitivaCentrata a x₀ x) := by
  obtain ⟨hA_cont, hA_d⟩ := primitivaCentrata_props hx₀ ha
  let z : ℝ → ℝ := fun x => y x * Real.exp (primitivaCentrata a x₀ x)
  have hz_cont : ContinuousOn z (Icc t₁ t₂) :=
    hy_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hz_d : ∀ x ∈ Ioo t₁ t₂, HasDerivAt z 0 x := by
    intro x hx
    refine ((hy_ode x hx).mul (hA_d x hx).exp).congr_deriv ?_
    ring
  have hconst := costante_di_deriv_zero hz_cont
    (fun x hx => (hz_d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hz_d x hx).deriv)
  intro x hx
  have heq : z x = z x₀ := hconst x hx x₀ hx₀
  have hz0 : z x₀ = y₀ := by simp [z, primitivaCentrata, hinit]
  rw [hz0] at heq
  calc y x = z x * Real.exp (-primitivaCentrata a x₀ x) := by
        simp only [z, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = y₀ * Real.exp (-primitivaCentrata a x₀ x) := by rw [heq]

/-- Esistenza della soluzione di `y' + a(x) y = b(x)` tramite la formula del fattore integrante. -/
theorem edo_lineare1_esistenza {a b : ℝ → ℝ} {t₁ t₂ x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Icc t₁ t₂)
    (ha : ContinuousOn a (Icc t₁ t₂))
    (hb : ContinuousOn b (Icc t₁ t₂)) :
    ContinuousOn (solLineare1 a b x₀ y₀) (Icc t₁ t₂) ∧
    solLineare1 a b x₀ y₀ x₀ = y₀ ∧
    ∀ x ∈ Ioo t₁ t₂,
      HasDerivAt (solLineare1 a b x₀ y₀) (-a x * solLineare1 a b x₀ y₀ x + b x) x := by
  obtain ⟨hA_cont, hA_d⟩ := primitivaCentrata_props hx₀ ha
  let g : ℝ → ℝ := fun t => b t * Real.exp (primitivaCentrata a x₀ t)
  have hg_cont : ContinuousOn g (Icc t₁ t₂) :=
    hb.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  obtain ⟨hB_cont, hB_d⟩ := primitivaCentrata_props hx₀ hg_cont
  have hsol_eq : solLineare1 a b x₀ y₀ =
      fun x => Real.exp (-primitivaCentrata a x₀ x) * (y₀ + primitivaCentrata g x₀ x) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsol_eq]
    exact (Real.continuous_exp.comp_continuousOn hA_cont.neg).mul (continuousOn_const.add hB_cont)
  · simp [solLineare1, primitivaCentrata]
  · intro x hx
    rw [hsol_eq]
    have h1 : HasDerivAt (fun u => Real.exp (-primitivaCentrata a x₀ u))
        (-a x * Real.exp (-primitivaCentrata a x₀ x)) x := by
      simpa [mul_comm] using (hA_d x hx).neg.exp
    have h2 : HasDerivAt (fun u => y₀ + primitivaCentrata g x₀ u) (g x) x :=
      (hasDerivAt_const x y₀).add (hB_d x hx) |>.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hexp : Real.exp (-primitivaCentrata a x₀ x) * Real.exp (primitivaCentrata a x₀ x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [g]
    calc -a x * Real.exp (-primitivaCentrata a x₀ x) * (y₀ + primitivaCentrata g x₀ x) +
          Real.exp (-primitivaCentrata a x₀ x) * (b x * Real.exp (primitivaCentrata a x₀ x))
        = -a x * (Real.exp (-primitivaCentrata a x₀ x) * (y₀ + primitivaCentrata g x₀ x)) +
          b x * (Real.exp (-primitivaCentrata a x₀ x) * Real.exp (primitivaCentrata a x₀ x)) := by ring
      _ = -a x * (Real.exp (-primitivaCentrata a x₀ x) * (y₀ + primitivaCentrata g x₀ x)) + b x := by
          rw [hexp, mul_one]

/-- Unicità della soluzione di `y' + a(x) y = b(x)` su `[t₁, t₂]` con `y(x₀) = y₀`
(dimostrata tramite fattore integrante e `teorema_torricelli_barrow`). -/
theorem edo_lineare1_unicita {a b y : ℝ → ℝ} {t₁ t₂ x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Icc t₁ t₂)
    (ha : ContinuousOn a (Icc t₁ t₂))
    (hb : ContinuousOn b (Icc t₁ t₂))
    (hy_cont : ContinuousOn y (Icc t₁ t₂))
    (hy_ode : ∀ x ∈ Ioo t₁ t₂, HasDerivAt y (-a x * y x + b x) x)
    (hinit : y x₀ = y₀) :
    ∀ x ∈ Icc t₁ t₂, y x = solLineare1 a b x₀ y₀ x := by
  obtain ⟨hA_cont, hA_d⟩ := primitivaCentrata_props hx₀ ha
  let g : ℝ → ℝ := fun t => b t * Real.exp (primitivaCentrata a x₀ t)
  let z : ℝ → ℝ := fun x => y x * Real.exp (primitivaCentrata a x₀ x)
  have hg_cont : ContinuousOn g (Icc t₁ t₂) :=
    hb.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hz_cont : ContinuousOn z (Icc t₁ t₂) :=
    hy_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hz_d : ∀ x ∈ Ioo t₁ t₂, HasDerivAt z (g x) x := by
    intro x hx
    refine ((hy_ode x hx).mul (hA_d x hx).exp).congr_deriv ?_
    dsimp only [g]; ring
  intro x hx
  have hz_eq : z x - z x₀ = ∫ t in x₀..x, g t := by
    rcases le_total x₀ x with hle | hle
    · have hsub : Icc x₀ x ⊆ Icc t₁ t₂ := Icc_subset_Icc hx₀.1 hx.2
      have hsub_oo : Ioo x₀ x ⊆ Ioo t₁ t₂ := fun t ht =>
        ⟨lt_of_le_of_lt hx₀.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      exact (teorema_torricelli_barrow hle (hg_cont.mono hsub) (hz_cont.mono hsub)
        (fun t ht => hz_d t (hsub_oo ht))).symm
    · have hsub : Icc x x₀ ⊆ Icc t₁ t₂ := Icc_subset_Icc hx.1 hx₀.2
      have hsub_oo : Ioo x x₀ ⊆ Ioo t₁ t₂ := fun t ht =>
        ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hx₀.2⟩
      have htb := teorema_torricelli_barrow hle (hg_cont.mono hsub) (hz_cont.mono hsub)
        (fun t ht => hz_d t (hsub_oo ht))
      rw [integral_symm x x₀]
      linarith
  have hz0 : z x₀ = y₀ := by simp [z, primitivaCentrata, hinit]
  have hzx : z x = y₀ + ∫ t in x₀..x, g t := by linarith
  calc y x = Real.exp (-primitivaCentrata a x₀ x) * z x := by
        simp only [z]
        calc y x = y x * (Real.exp (-primitivaCentrata a x₀ x) * Real.exp (primitivaCentrata a x₀ x)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ = Real.exp (-primitivaCentrata a x₀ x) * (y x * Real.exp (primitivaCentrata a x₀ x)) := by ring
    _ = solLineare1 a b x₀ y₀ x := by rw [hzx]; rfl

/-- Teorema completo (esistenza e unicità) per l'EDO lineare del 1° ordine `y' + a(x) y = b(x)`. -/
theorem edo_lineare1_formula_risolutiva {a b : ℝ → ℝ} {t₁ t₂ x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Icc t₁ t₂)
    (ha : ContinuousOn a (Icc t₁ t₂))
    (hb : ContinuousOn b (Icc t₁ t₂)) :
    (ContinuousOn (solLineare1 a b x₀ y₀) (Icc t₁ t₂) ∧
      solLineare1 a b x₀ y₀ x₀ = y₀ ∧
      ∀ x ∈ Ioo t₁ t₂,
        HasDerivAt (solLineare1 a b x₀ y₀) (-a x * solLineare1 a b x₀ y₀ x + b x) x) ∧
    (∀ y : ℝ → ℝ, ContinuousOn y (Icc t₁ t₂) →
      (∀ x ∈ Ioo t₁ t₂, HasDerivAt y (-a x * y x + b x) x) →
      y x₀ = y₀ → ∀ x ∈ Icc t₁ t₂, y x = solLineare1 a b x₀ y₀ x) :=
  ⟨edo_lineare1_esistenza hx₀ ha hb, fun _ h1 h2 h3 => edo_lineare1_unicita hx₀ ha hb h1 h2 h3⟩

end Analisi1
