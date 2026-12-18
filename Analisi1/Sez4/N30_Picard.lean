import Analisi1.Sez4.N29_Forzate

/-!
# Nodo 30 · Condizione di Lipschitz ⇒ unicità del problema di Cauchy (Picard–Lindelöf)

Collegato in coda alla sezione EDO (`N29_Forzate`) secondo lo schema; dal punto di vista
fondazionale fornisce l'unicità per tutte le EDO ordinarie del 1° ordine `y' = f(t, y)` con
`f` Lipschitziana rispetto a `y`.
- `lemma_gronwall`: versione integrale del lemma di Grönwall.
- `picard_unicita_avanti`: unicità su `[t₀, t₁]`.
- `picard_unicita`: unicità bilatera su `[a, b]` per `t₀ ∈ [a, b]`.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Lemma di Grönwall (forma integrale):
se `φ` è continua e non negativa su `[t₀, t₁]`, `L ≥ 0`, e
`φ t ≤ C + L * ∫ s in t₀..t, φ s` per ogni `t ∈ [t₀, t₁]`, allora
`φ t ≤ C * exp (L * (t - t₀))`. -/
theorem lemma_gronwall {φ : ℝ → ℝ} {t₀ t₁ C L : ℝ} (ht : t₀ ≤ t₁) (hL : 0 ≤ L)
    (hcont : ContinuousOn φ (Icc t₀ t₁))
    (hnonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ φ t)
    (hgron : ∀ t ∈ Icc t₀ t₁, φ t ≤ C + L * ∫ s in t₀..t, φ s) :
    ∀ t ∈ Icc t₀ t₁, φ t ≤ C * Real.exp (L * (t - t₀)) := by
  let G : ℝ → ℝ := fun t => C + L * ∫ s in t₀..t, φ s
  let H : ℝ → ℝ := fun t => G t * Real.exp (-L * (t - t₀))
  have hint : ∀ t ∈ Icc t₀ t₁, IntervalIntegrable φ volume t₀ t := fun t ht' => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1]
    exact (hcont.mono (Icc_subset_Icc_right ht'.2)).integrableOn_Icc
  have hG_cont : ContinuousOn G (Icc t₀ t₁) := by
    have hF : ContinuousOn (fun t => ∫ s in t₀..t, φ s) (Icc t₀ t₁) := by
      have hint_on : IntegrableOn φ (uIcc t₀ t₁) volume := by
        rw [uIcc_of_le ht]; exact hcont.integrableOn_Icc
      have h := intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := t₁) hint_on
      simpa [uIcc_of_le ht] using h
    exact continuousOn_const.add (continuousOn_const.mul hF)
  have hH_cont : ContinuousOn H (Icc t₀ t₁) :=
    hG_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hH_d : ∀ t ∈ Ioo t₀ t₁, HasDerivAt H (L * (φ t - G t) * Real.exp (-L * (t - t₀))) t := by
    intro t ht'
    have hF_d : HasDerivAt (fun x => ∫ s in t₀..x, φ s) (φ t) t := by
      have hca : ContinuousAt φ t := hcont.continuousAt (Icc_mem_nhds ht'.1 ht'.2)
      have hsm : StronglyMeasurableAtFilter φ (nhds t) volume :=
        (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht'
      have h := intervalIntegral.integral_hasStrictDerivAt_right
        (hint t (Ioo_subset_Icc_self ht')) hsm hca
      exact h.hasDerivAt
    have hG_d : HasDerivAt G (L * φ t) t :=
      ((hasDerivAt_const t C).add (hF_d.const_mul L)).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun x => Real.exp (-L * (x - t₀)))
        (-L * Real.exp (-L * (t - t₀))) t := by
      have hlin : HasDerivAt (fun x => -L * (x - t₀)) (-L) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-L)
      simpa [mul_comm] using hlin.exp
    refine (hG_d.mul hexp_d).congr_deriv ?_
    ring
  have hanti : AntitoneOn H (Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hH_cont
      (fun t ht' => (hH_d t (by simpa [interior_Icc] using ht')).differentiableAt.differentiableWithinAt)
      (fun t ht' => by
        have ht_oo : t ∈ Ioo t₀ t₁ := by simpa [interior_Icc] using ht'
        rw [(hH_d t ht_oo).deriv]
        have hle : φ t - G t ≤ 0 := by linarith [hgron t (Ioo_subset_Icc_self ht_oo)]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL hle)
          (Real.exp_pos _).le)
  intro t ht'
  have hHt : H t ≤ H t₀ := hanti (left_mem_Icc.mpr ht) ht' ht'.1
  have hHt0 : H t₀ = C := by simp [H, G]
  rw [hHt0] at hHt
  have hG_le : G t ≤ C * Real.exp (L * (t - t₀)) := by
    have hmul := mul_le_mul_of_nonneg_right hHt (Real.exp_pos (L * (t - t₀))).le
    have hcancel : Real.exp (-L * (t - t₀)) * Real.exp (L * (t - t₀)) = 1 := by
      rw [← Real.exp_add]; simp
    calc G t = G t * (Real.exp (-L * (t - t₀)) * Real.exp (L * (t - t₀))) := by rw [hcancel, mul_one]
      _ = H t * Real.exp (L * (t - t₀)) := by simp only [H]; ring
      _ ≤ C * Real.exp (L * (t - t₀)) := hmul
  exact le_trans (hgron t ht') hG_le

/-- Unicità di Picard–Lindelöf in avanti su `[t₀, t₁]`. -/
theorem picard_unicita_avanti {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {t₀ t₁ L : ℝ}
    (ht : t₀ ≤ t₁) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc t₀ t₁, ∀ u v : ℝ, |f t u - f t v| ≤ L * |u - v|)
    (h1_cont : ContinuousOn y₁ (Icc t₀ t₁))
    (h2_cont : ContinuousOn y₂ (Icc t₀ t₁))
    (h1_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc t₀ t₁))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc t₀ t₁))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t := by
  let φ : ℝ → ℝ := fun t => |y₁ t - y₂ t|
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) := (h1_cont.sub h2_cont).abs
  have hgron : ∀ t ∈ Icc t₀ t₁, φ t ≤ 0 + L * ∫ s in t₀..t, φ s := by
    intro t ht'
    have hdiff_d : ∀ s ∈ Icc t₀ t, HasDerivAt (fun r => y₁ r - y₂ r) (f s (y₁ s) - f s (y₂ s)) s :=
      fun s hs => (h1_d s ⟨hs.1, le_trans hs.2 ht'.2⟩).sub (h2_d s ⟨hs.1, le_trans hs.2 ht'.2⟩)
    have hdiff_int : IntervalIntegrable (fun s => f s (y₁ s) - f s (y₂ s)) volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1]
      exact ((hf1_cont.sub hf2_cont).mono (Icc_subset_Icc_right ht'.2)).integrableOn_Icc
    have hftc : ∫ s in t₀..t, (f s (y₁ s) - f s (y₂ s)) = (y₁ t - y₂ t) - (y₁ t₀ - y₂ t₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hdiff_d s (by rwa [uIcc_of_le ht'.1] at hs)) hdiff_int
    have hφ_int : IntervalIntegrable φ volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1]
      exact (hφ_cont.mono (Icc_subset_Icc_right ht'.2)).integrableOn_Icc
    calc φ t = |∫ s in t₀..t, (f s (y₁ s) - f s (y₂ s))| := by
            simp only [φ, hftc, hinit, sub_self, sub_zero]
      _ ≤ ∫ s in t₀..t, |f s (y₁ s) - f s (y₂ s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht'.1
      _ ≤ ∫ s in t₀..t, L * φ s := by
            refine intervalIntegral.integral_mono_on ht'.1 hdiff_int.abs (hφ_int.const_mul L) ?_
            intro s hs
            exact hlip s ⟨hs.1, le_trans hs.2 ht'.2⟩ (y₁ s) (y₂ s)
      _ = 0 + L * ∫ s in t₀..t, φ s := by
            rw [intervalIntegral.integral_const_mul, zero_add]
  have hle := lemma_gronwall ht hL hφ_cont (fun t _ => abs_nonneg _) hgron
  intro t ht'
  have h0 : |y₁ t - y₂ t| ≤ 0 := by simpa [φ] using hle t ht'
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Unicità di Picard–Lindelöf bilatera su `[a, b]` con dato iniziale in `t₀ ∈ [a, b]`. -/
theorem picard_unicita {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {a t₀ b L : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc a b, ∀ u v : ℝ, |f t u - f t v| ≤ L * |u - v|)
    (h1_cont : ContinuousOn y₁ (Icc a b))
    (h2_cont : ContinuousOn y₂ (Icc a b))
    (h1_d : ∀ t ∈ Icc a b, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc a b, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc a b))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc a b))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc a b, y₁ t = y₂ t := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact picard_unicita_avanti ht₀.2 hL
      (fun s hs => hlip s (Icc_subset_Icc_left ht₀.1 hs))
      (h1_cont.mono (Icc_subset_Icc_left ht₀.1))
      (h2_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => h1_d s (Icc_subset_Icc_left ht₀.1 hs))
      (fun s hs => h2_d s (Icc_subset_Icc_left ht₀.1 hs))
      (hf1_cont.mono (Icc_subset_Icc_left ht₀.1))
      (hf2_cont.mono (Icc_subset_Icc_left ht₀.1))
      hinit t ⟨hle, ht.2⟩
  · -- Caso t ≤ t₀: riflessione temporale s ↦ 2 * t₀ - s
    let refl : ℝ → ℝ := fun s => 2 * t₀ - s
    have hmaps : MapsTo refl (Icc t₀ (2 * t₀ - a)) (Icc a b) := fun s hs =>
      ⟨by simp only [refl]; linarith [hs.2], by simp only [refl]; linarith [hs.1, ht₀.2]⟩
    have hrefl_cont : ContinuousOn refl (Icc t₀ (2 * t₀ - a)) :=
      (continuousOn_const.sub continuousOn_id)
    have h := picard_unicita_avanti (show t₀ ≤ 2 * t₀ - a by linarith [ht₀.1]) hL
      (f := fun s u => -f (refl s) u)
      (y₁ := fun s => y₁ (refl s))
      (y₂ := fun s => y₂ (refl s))
      (fun s hs u v => by rw [show -f (refl s) u - -f (refl s) v = -(f (refl s) u - f (refl s) v) by ring, abs_neg]; exact hlip (refl s) (hmaps hs) u v)
      (h1_cont.comp hrefl_cont hmaps)
      (h2_cont.comp hrefl_cont hmaps)
      (fun s hs => by
        have hd : HasDerivAt refl (-1) s :=
          ((hasDerivAt_const s (2 * t₀)).sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact ((h1_d (refl s) (hmaps hs)).comp s hd).congr_deriv (by ring))
      (fun s hs => by
        have hd : HasDerivAt refl (-1) s :=
          ((hasDerivAt_const s (2 * t₀)).sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact ((h2_d (refl s) (hmaps hs)).comp s hd).congr_deriv (by ring))
      (hf1_cont.comp hrefl_cont hmaps).neg
      (hf2_cont.comp hrefl_cont hmaps).neg
      (by simp only [refl, show 2 * t₀ - t₀ = t₀ by ring, hinit])
      (2 * t₀ - t) ⟨by linarith, by linarith [ht.1]⟩
    have hr : refl (2 * t₀ - t) = t := by simp [refl]
    simpa [hr] using h

end Analisi1
