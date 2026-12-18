import Analisi1.Sez1.N04_BernoulliLimiti
import Analisi1.Sez1.N31_CriterioCauchy
import Analisi1.Sez2.N10_Lagrange
import Analisi1.Sez2.N11_MonotoniaDerivata
import Analisi1.Sez4.N21_TFC
import Analisi1.Sez4.N22_TorricelliBarrow

/-!
# Nodo 30 · Teorema di Picard–Lindelöf (esistenza locale e unicità del problema di Cauchy)

Dipende da:
- `N04_BernoulliLimiti` (`limite_potenza_lt_one` per la contrazione geometrica `q^m → 0`),
- `N31_CriterioCauchy` (`criterio_cauchy_converge` per la convergenza uniforme delle iterate di Picard),
- `N10_Lagrange` (`teorema_lagrange_deriv` per dedurre Lipschitz da `|∂_y f| ≤ H`),
- `N11_MonotoniaDerivata` (`decrescente_di_deriv_nonpos` per il lemma di Grönwall),
- `N21_TFC` (`continua_funzione_integrale`, `teorema_fondamentale_calcolo`),
- `N22_TorricelliBarrow` (`teorema_torricelli_barrow`).

Contiene:
- `lipschitz_da_derivata_limitata`: se `|∂_y f(t, y)| ≤ H`, allora `f` è `H`-Lipschitziana in `y`.
- `lemma_gronwall`: forma integrale del lemma di Grönwall.
- `picard_unicita_avanti` e `picard_unicita`: unicità globale/locale bilatera via Grönwall.
- `picard_esistenza_locale`: esistenza locale tramite la successione delle iterazioni di Picard.
- `teorema_picard_lindelof`: esistenza e unicità locale combinate nel rettangolo di sicurezza.
-/

open Filter Topology Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Criterio sufficiente di Lipschitzianità: se `y ↦ f t y` è derivabile su `[y₁, y₂]`
con `|∂_y f(t, y)| ≤ H`, allora `|f t u - f t v| ≤ H * |u - v|` (da `teorema_lagrange_deriv`). -/
theorem lipschitz_da_derivata_limitata {f : ℝ → ℝ → ℝ} {t y₁ y₂ H : ℝ}
    (hcont : ContinuousOn (fun y => f t y) (Icc y₁ y₂))
    (hdiff : DifferentiableOn ℝ (fun y => f t y) (Ioo y₁ y₂))
    (hbdd : ∀ y ∈ Ioo y₁ y₂, |deriv (fun s => f t s) y| ≤ H) :
    ∀ u ∈ Icc y₁ y₂, ∀ v ∈ Icc y₁ y₂, |f t u - f t v| ≤ H * |u - v| := by
  intro u hu v hv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hsub_cc : Icc u v ⊆ Icc y₁ y₂ := Icc_subset_Icc hu.1 hv.2
    have hsub_oo : Ioo u v ⊆ Ioo y₁ y₂ := Ioo_subset_Ioo hu.1 hv.2
    obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hlt (hcont.mono hsub_cc) (hdiff.mono hsub_oo)
    have hpos : 0 < v - u := by linarith
    have hdiff_eq : f t u - f t v = -deriv (fun s => f t s) c * (v - u) := by
      have hne : v - u ≠ 0 := hpos.ne'
      have := congrArg (fun r => r * (v - u)) hdc
      field_simp [hne] at this
      linarith
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hpos, abs_sub_comm, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbdd c (hsub_oo hc)) hpos.le
  · simp
  · have hsub_cc : Icc v u ⊆ Icc y₁ y₂ := Icc_subset_Icc hv.1 hu.2
    have hsub_oo : Ioo v u ⊆ Ioo y₁ y₂ := Ioo_subset_Ioo hv.1 hu.2
    obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hgt (hcont.mono hsub_cc) (hdiff.mono hsub_oo)
    have hpos : 0 < u - v := by linarith
    have hdiff_eq : f t u - f t v = deriv (fun s => f t s) c * (u - v) := by
      have hne : u - v ≠ 0 := hpos.ne'
      have := congrArg (fun r => r * (u - v)) hdc
      field_simp [hne] at this
      linarith
    rw [hdiff_eq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbdd c (hsub_oo hc)) hpos.le

/-- Lemma di Grönwall (forma integrale):
se `φ` è continua su `[t₀, t₁]`, `L ≥ 0`, e
`φ t ≤ C + L * ∫ s in t₀..t, φ s` per ogni `t ∈ [t₀, t₁]`, allora
`φ t ≤ C * exp (L * (t - t₀))`. -/
theorem lemma_gronwall {φ : ℝ → ℝ} {t₀ t₁ C L : ℝ} (ht : t₀ ≤ t₁) (hL : 0 ≤ L)
    (hcont : ContinuousOn φ (Icc t₀ t₁))
    (hgron : ∀ t ∈ Icc t₀ t₁, φ t ≤ C + L * ∫ s in t₀..t, φ s) :
    ∀ t ∈ Icc t₀ t₁, φ t ≤ C * Real.exp (L * (t - t₀)) := by
  let G : ℝ → ℝ := fun t => C + L * ∫ s in t₀..t, φ s
  let H : ℝ → ℝ := fun t => G t * Real.exp (-L * (t - t₀))
  have hG_cont : ContinuousOn G (Icc t₀ t₁) :=
    continuousOn_const.add (continuousOn_const.mul (continua_funzione_integrale ht hcont))
  have hH_cont : ContinuousOn H (Icc t₀ t₁) :=
    hG_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hH_d : ∀ t ∈ Ioo t₀ t₁, HasDerivAt H (L * (φ t - G t) * Real.exp (-L * (t - t₀))) t := by
    intro t ht'
    have hF_d : HasDerivAt (fun x => ∫ s in t₀..x, φ s) (φ t) t :=
      teorema_fondamentale_calcolo hcont ht'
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
    decrescente_di_deriv_nonpos hH_cont
      (fun t ht' => (hH_d t ht').differentiableAt.differentiableWithinAt)
      (fun t ht' => by
        rw [(hH_d t ht').deriv]
        have hle : φ t - G t ≤ 0 := by linarith [hgron t (Ioo_subset_Icc_self ht')]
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

/-- Unicità di Picard–Lindelöf in avanti su `[t₀, t₁]` per soluzioni contenute in un insieme `U`. -/
theorem picard_unicita_avanti_on {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {t₀ t₁ L : ℝ} {U : Set ℝ}
    (ht : t₀ ≤ t₁) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc t₀ t₁, ∀ u ∈ U, ∀ v ∈ U, |f t u - f t v| ≤ L * |u - v|)
    (h1_mem : ∀ t ∈ Icc t₀ t₁, y₁ t ∈ U)
    (h2_mem : ∀ t ∈ Icc t₀ t₁, y₂ t ∈ U)
    (h1_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc t₀ t₁))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc t₀ t₁))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t := by
  have h1_cont : ContinuousOn y₁ (Icc t₀ t₁) :=
    fun t ht' => (h1_d t ht').differentiableAt.continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn y₂ (Icc t₀ t₁) :=
    fun t ht' => (h2_d t ht').differentiableAt.continuousAt.continuousWithinAt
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
      teorema_torricelli_barrow ht'.1
        ((hf1_cont.sub hf2_cont).mono (Icc_subset_Icc_right ht'.2))
        ((h1_cont.sub h2_cont).mono (Icc_subset_Icc_right ht'.2))
        (fun s hs => hdiff_d s (Ioo_subset_Icc_self hs))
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
            have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1, le_trans hs.2 ht'.2⟩
            exact hlip s hs' (y₁ s) (h1_mem s hs') (y₂ s) (h2_mem s hs')
      _ = 0 + L * ∫ s in t₀..t, φ s := by
            rw [intervalIntegral.integral_const_mul, zero_add]
  have hle := lemma_gronwall ht hL hφ_cont hgron
  intro t ht'
  have h0 : |y₁ t - y₂ t| ≤ 0 := by simpa [φ] using hle t ht'
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Unicità di Picard–Lindelöf in avanti su `[t₀, t₁]` (caso Lipschitz globale in `y`). -/
theorem picard_unicita_avanti {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {t₀ t₁ L : ℝ}
    (ht : t₀ ≤ t₁) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc t₀ t₁, ∀ u v : ℝ, |f t u - f t v| ≤ L * |u - v|)
    (h1_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc t₀ t₁, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc t₀ t₁))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc t₀ t₁))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc t₀ t₁, y₁ t = y₂ t :=
  picard_unicita_avanti_on (U := Set.univ) ht hL
    (fun t ht u _ v _ => hlip t ht u v)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    h1_d h2_d hf1_cont hf2_cont hinit

/-- Unicità bilatera di Picard–Lindelöf su `[a, b]` per soluzioni in `U`. -/
theorem picard_unicita_on {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {a t₀ b L : ℝ} {U : Set ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc a b, ∀ u ∈ U, ∀ v ∈ U, |f t u - f t v| ≤ L * |u - v|)
    (h1_mem : ∀ t ∈ Icc a b, y₁ t ∈ U)
    (h2_mem : ∀ t ∈ Icc a b, y₂ t ∈ U)
    (h1_d : ∀ t ∈ Icc a b, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc a b, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc a b))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc a b))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc a b, y₁ t = y₂ t := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact picard_unicita_avanti_on ht₀.2 hL
      (fun s hs => hlip s (Icc_subset_Icc_left ht₀.1 hs))
      (fun s hs => h1_mem s (Icc_subset_Icc_left ht₀.1 hs))
      (fun s hs => h2_mem s (Icc_subset_Icc_left ht₀.1 hs))
      (fun s hs => h1_d s (Icc_subset_Icc_left ht₀.1 hs))
      (fun s hs => h2_d s (Icc_subset_Icc_left ht₀.1 hs))
      (hf1_cont.mono (Icc_subset_Icc_left ht₀.1))
      (hf2_cont.mono (Icc_subset_Icc_left ht₀.1))
      hinit t ⟨hle, ht.2⟩
  · let refl : ℝ → ℝ := fun s => 2 * t₀ - s
    have hmaps : MapsTo refl (Icc t₀ (2 * t₀ - a)) (Icc a b) := fun s hs =>
      ⟨by simp only [refl]; linarith [hs.2], by simp only [refl]; linarith [hs.1, ht₀.2]⟩
    have hrefl_cont : ContinuousOn refl (Icc t₀ (2 * t₀ - a)) :=
      (continuousOn_const.sub continuousOn_id)
    have h := picard_unicita_avanti_on (U := U) (show t₀ ≤ 2 * t₀ - a by linarith [ht₀.1]) hL
      (f := fun s u => -f (refl s) u)
      (y₁ := fun s => y₁ (refl s))
      (y₂ := fun s => y₂ (refl s))
      (fun s hs u hu v hv => by
        rw [show -f (refl s) u - -f (refl s) v = -(f (refl s) u - f (refl s) v) by ring, abs_neg]
        exact hlip (refl s) (hmaps hs) u hu v hv)
      (fun s hs => h1_mem (refl s) (hmaps hs))
      (fun s hs => h2_mem (refl s) (hmaps hs))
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

/-- Unicità di Picard–Lindelöf bilatera su `[a, b]` con dato iniziale in `t₀ ∈ [a, b]`. -/
theorem picard_unicita {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {a t₀ b L : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc a b, ∀ u v : ℝ, |f t u - f t v| ≤ L * |u - v|)
    (h1_d : ∀ t ∈ Icc a b, HasDerivAt y₁ (f t (y₁ t)) t)
    (h2_d : ∀ t ∈ Icc a b, HasDerivAt y₂ (f t (y₂ t)) t)
    (hf1_cont : ContinuousOn (fun t => f t (y₁ t)) (Icc a b))
    (hf2_cont : ContinuousOn (fun t => f t (y₂ t)) (Icc a b))
    (hinit : y₁ t₀ = y₂ t₀) :
    ∀ t ∈ Icc a b, y₁ t = y₂ t :=
  picard_unicita_on (U := Set.univ) ht₀ hL
    (fun t ht u _ v _ => hlip t ht u v)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    h1_d h2_d hf1_cont hf2_cont hinit

/-! ### Esistenza locale tramite iterazioni di Picard -/

/-- Successione delle iterate di Picard:
`y_0(t) = y₀`, `y_{k+1}(t) = y₀ + ∫_{t₀}^t f(s, y_k(s)) ds`. -/
noncomputable def picardIter (f : ℝ → ℝ → ℝ) (t₀ y₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => y₀
  | k + 1 => fun t => y₀ + ∫ s in t₀..t, f s (picardIter f t₀ y₀ k s)

/-- Lemma ausiliario: stima `|∫_{t₀}^t g| ≤ B * |t - t₀|` in entrambe le direzioni (`t₀ ≤ t` e `t ≤ t₀`). -/
private lemma abs_integral_le_of_bound {g : ℝ → ℝ} {a b t₀ t B : ℝ}
    (hcont : ContinuousOn g (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hB : ∀ s ∈ Icc a b, |g s| ≤ B) :
    |∫ s in t₀..t, g s| ≤ B * |t - t₀| := by
  rcases le_total t₀ t with hle | hle
  · have hi : IntervalIntegrable g volume t₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (hcont.mono (Icc_subset_Icc ht₀.1 ht.2)).integrableOn_Icc
    calc |∫ s in t₀..t, g s| ≤ ∫ s in t₀..t, |g s| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in t₀..t, B :=
          intervalIntegral.integral_mono_on hle hi.abs intervalIntegrable_const fun s hs =>
            hB s ⟨le_trans ht₀.1 hs.1, le_trans hs.2 ht.2⟩
      _ = B * (t - t₀) := by simp [mul_comm]
      _ = B * |t - t₀| := by rw [abs_of_nonneg (by linarith)]
  · have hi : IntervalIntegrable g volume t t₀ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (hcont.mono (Icc_subset_Icc ht.1 ht₀.2)).integrableOn_Icc
    rw [integral_symm t t₀, abs_neg]
    calc |∫ s in t..t₀, g s| ≤ ∫ s in t..t₀, |g s| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in t..t₀, B :=
          intervalIntegral.integral_mono_on hle hi.abs intervalIntegrable_const fun s hs =>
            hB s ⟨le_trans ht.1 hs.1, le_trans hs.2 ht₀.2⟩
      _ = B * (t₀ - t) := by simp [mul_comm]
      _ = B * |t - t₀| := by rw [abs_of_nonpos (by linarith)]; ring

/-- Lemma ausiliario: continuità e derivabilità della funzione integrale centrata in `t₀ ∈ [a, b]`. -/
private lemma centered_integral_props {g : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t => ∫ s in t₀..t, g s) (Icc a b) ∧
    ∀ t ∈ Ioo a b, HasDerivAt (fun x => ∫ s in t₀..x, g s) (g t) t := by
  have hab : a ≤ b := le_trans ht₀.1 ht₀.2
  have hF_cont : ContinuousOn (fun t => ∫ s in a..t, g s) (Icc a b) :=
    continua_funzione_integrale hab hg
  have hsplit : ∀ t ∈ Icc a b,
      (∫ s in t₀..t, g s) = (∫ s in a..t, g s) - (∫ s in a..t₀, g s) := by
    intro t ht
    have hi1 : IntervalIntegrable g volume a t₀ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1]
      exact (hg.mono (Icc_subset_Icc_right ht₀.2)).integrableOn_Icc
    have hi2 : IntervalIntegrable g volume t₀ t := by
      rcases le_total t₀ t with hle | hle
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
        exact (hg.mono (Icc_subset_Icc ht₀.1 ht.2)).integrableOn_Icc
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
          (hg.mono (Icc_subset_Icc ht.1 ht₀.2)).integrableOn_Icc).symm
    have hadd := integral_add_adjacent_intervals hi1 hi2
    linarith
  constructor
  · exact (hF_cont.sub continuousOn_const).congr hsplit
  · intro t ht
    have hFd : HasDerivAt (fun x => (∫ s in a..x, g s) - (∫ s in a..t₀, g s)) (g t) t :=
      (teorema_fondamentale_calcolo hg ht).sub_const _
    refine hFd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact hsplit x hx

/-- Lemma ausiliario: maggiorazione telescopica geometrica per successioni contrattive. -/
private lemma telescoping_geom_bound {seq : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k : ℕ, |seq (k + 1) - seq k| ≤ C * q ^ k) :
    ∀ m n : ℕ, m ≤ n → |seq n - seq m| ≤ C * q ^ m / (1 - q) := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h1q : 0 < 1 - q := by linarith
  have hind : ∀ d : ℕ, |seq (m + d) - seq m| ≤ C * q ^ m * (1 - q ^ d) / (1 - q) := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
      have htri : |seq (m + (k + 1)) - seq m| ≤
          |seq (m + k + 1) - seq (m + k)| + |seq (m + k) - seq m| := by
        rw [show m + (k + 1) = (m + k) + 1 by omega]
        calc |seq (m + k + 1) - seq m|
            = |(seq (m + k + 1) - seq (m + k)) + (seq (m + k) - seq m)| := by ring_nf
          _ ≤ |seq (m + k + 1) - seq (m + k)| + |seq (m + k) - seq m| := abs_add_le _ _
      have hs := hstep (m + k)
      have hcomb : C * q ^ (m + k) + C * q ^ m * (1 - q ^ k) / (1 - q) =
          C * q ^ m * (1 - q ^ (k + 1)) / (1 - q) := by
        rw [pow_add, pow_succ]
        field_simp [h1q.ne']
        ring
      linarith
  have hle := hind d
  have hq_nn : 0 ≤ q ^ d := pow_nonneg hq0 d
  have hnum : C * q ^ m * (1 - q ^ d) ≤ C * q ^ m := by
    have : 0 ≤ C * q ^ m := mul_nonneg hC (pow_nonneg hq0 m)
    nlinarith
  exact le_trans hle (div_le_div_of_nonneg_right hnum h1q.le)

/-- **Teorema di esistenza locale di Picard–Lindelöf**:
se `f` è continua, limitata da `M` e `L`-Lipschitziana in `y` sul rettangolo
`[t₀ - a, t₀ + a] × [y₀ - b, y₀ + b]`, allora esiste `δ > 0` (`δ ≤ a`) e una funzione
continua `y` su `[t₀ - δ, t₀ + δ]` a valori in `[y₀ - b, y₀ + b]` che soddisfa
`y(t₀) = y₀` e `y'(t) = f(t, y(t))` per ogni `t ∈ (t₀ - δ, t₀ + δ)`. -/
theorem picard_esistenza_locale {f : ℝ → ℝ → ℝ} {t₀ y₀ a b M L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Icc (t₀ - a) (t₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)))
    (hf_bdd : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ y ∈ Icc (y₀ - b) (y₀ + b), |f t y| ≤ M)
    (hf_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a),
      ∀ u ∈ Icc (y₀ - b) (y₀ + b), ∀ v ∈ Icc (y₀ - b) (y₀ + b),
        |f t u - f t v| ≤ L * |u - v|) :
    ∃ δ > 0, δ ≤ a ∧ ∃ y : ℝ → ℝ,
      ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ Icc (y₀ - b) (y₀ + b)) ∧
      y t₀ = y₀ ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) := by
  classical
  set δ : ℝ := min a (min (b / (M + 1)) (1 / (2 * (L + 1))))
  have hδ_pos : 0 < δ := lt_min ha (lt_min (by positivity) (by positivity))
  have hδ_le_a : δ ≤ a := min_le_left _ _
  have hMδ_le_b : M * δ ≤ b := by
    have h1 : δ ≤ b / (M + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : δ * (M + 1) ≤ b := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp h1
    nlinarith
  set q : ℝ := L * δ
  have hq_nn : 0 ≤ q := mul_nonneg hL hδ_pos.le
  have hq_lt1 : q < 1 := by
    have h1 : δ ≤ 1 / (2 * (L + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : δ * (2 * (L + 1)) ≤ 1 := (le_div_iff₀ (show 0 < 2 * (L + 1) by linarith)).mp h1
    dsimp [q]; nlinarith
  let I : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  let J : Set ℝ := Icc (y₀ - b) (y₀ + b)
  have hI_sub : I ⊆ Icc (t₀ - a) (t₀ + a) := Icc_subset_Icc (by linarith) (by linarith)
  have ht₀_I : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have hcomp_cont : ∀ g : ℝ → ℝ, ContinuousOn g I → (∀ t ∈ I, g t ∈ J) →
      ContinuousOn (fun s => f s (g s)) I := by
    intro g hg_cont hg_mem
    have hpair : ContinuousOn (fun s => (s, g s)) I := continuousOn_id.prodMk hg_cont
    have hmaps : MapsTo (fun s => (s, g s)) I (Icc (t₀ - a) (t₀ + a) ×ˢ J) :=
      fun s hs => ⟨hI_sub hs, hg_mem s hs⟩
    exact hf_cont.comp hpair hmaps
  -- 1. Ogni iterata è continua su I e resta nel rettangolo [y₀ - b, y₀ + b]
  have hiter_props : ∀ k : ℕ,
      ContinuousOn (picardIter f t₀ y₀ k) I ∧
      ∀ t ∈ I, |picardIter f t₀ y₀ k t - y₀| ≤ M * δ := by
    intro k
    induction k with
    | zero =>
      refine ⟨continuousOn_const, fun t _ => ?_⟩
      simp [picardIter, mul_nonneg hM hδ_pos.le]
    | succ k ih =>
      obtain ⟨hcont_k, hbdd_k⟩ := ih
      have hmem_k : ∀ t ∈ I, picardIter f t₀ y₀ k t ∈ J := fun t ht => by
        have h1 := abs_le.mp (le_trans (hbdd_k t ht) hMδ_le_b)
        exact ⟨by linarith, by linarith⟩
      have hf_k_cont : ContinuousOn (fun s => f s (picardIter f t₀ y₀ k s)) I :=
        hcomp_cont _ hcont_k hmem_k
      have hint_cont := (centered_integral_props ht₀_I hf_k_cont).1
      refine ⟨continuousOn_const.add hint_cont, fun t ht => ?_⟩
      have hdt : |t - t₀| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hbound := abs_integral_le_of_bound hf_k_cont ht₀_I ht fun s hs =>
        hf_bdd s (hI_sub hs) _ (hmem_k s hs)
      simp only [picardIter, add_sub_cancel_left]
      exact le_trans hbound (mul_le_mul_of_nonneg_left hdt hM)
  have hiter_mem : ∀ k : ℕ, ∀ t ∈ I, picardIter f t₀ y₀ k t ∈ J := fun k t ht => by
    have h1 := abs_le.mp (le_trans ((hiter_props k).2 t ht) hMδ_le_b)
    exact ⟨by linarith, by linarith⟩
  -- 2. Stima contrattiva: |y_{k+1}(t) - y_k(t)| ≤ (M * δ) * q^k
  have hstep_bound : ∀ k : ℕ, ∀ t ∈ I,
      |picardIter f t₀ y₀ (k + 1) t - picardIter f t₀ y₀ k t| ≤ (M * δ) * q ^ k := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa [picardIter] using (hiter_props 1).2 t ht
    | succ k ih =>
      intro t ht
      have hf1 := hcomp_cont _ (hiter_props (k + 1)).1 (hiter_mem (k + 1))
      have hf0 := hcomp_cont _ (hiter_props k).1 (hiter_mem k)
      have hdiff_cont : ContinuousOn
          (fun s => f s (picardIter f t₀ y₀ (k + 1) s) - f s (picardIter f t₀ y₀ k s)) I :=
        hf1.sub hf0
      have hi1 : IntervalIntegrable (fun s => f s (picardIter f t₀ y₀ (k + 1) s)) volume t₀ t := by
        rcases le_total t₀ t with hle | hle
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          exact (hf1.mono (Icc_subset_Icc ht₀_I.1 ht.2)).integrableOn_Icc
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
            (hf1.mono (Icc_subset_Icc ht.1 ht₀_I.2)).integrableOn_Icc).symm
      have hi0 : IntervalIntegrable (fun s => f s (picardIter f t₀ y₀ k s)) volume t₀ t := by
        rcases le_total t₀ t with hle | hle
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          exact (hf0.mono (Icc_subset_Icc ht₀_I.1 ht.2)).integrableOn_Icc
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
            (hf0.mono (Icc_subset_Icc ht.1 ht₀_I.2)).integrableOn_Icc).symm
      have hsub_eq : picardIter f t₀ y₀ (k + 2) t - picardIter f t₀ y₀ (k + 1) t =
          ∫ s in t₀..t, (f s (picardIter f t₀ y₀ (k + 1) s) - f s (picardIter f t₀ y₀ k s)) := by
        rw [integral_sub hi1 hi0]
        change (y₀ + ∫ s in t₀..t, f s (picardIter f t₀ y₀ (k + 1) s)) -
          (y₀ + ∫ s in t₀..t, f s (picardIter f t₀ y₀ k s)) = _
        ring
      rw [hsub_eq]
      have hdt : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hbd := abs_integral_le_of_bound hdiff_cont ht₀_I ht fun s hs =>
        le_trans (hf_lip s (hI_sub hs) _ (hiter_mem (k + 1) s hs) _ (hiter_mem k s hs))
          (mul_le_mul_of_nonneg_left (ih s hs) hL)
      calc |∫ s in t₀..t, (f s (picardIter f t₀ y₀ (k + 1) s) - f s (picardIter f t₀ y₀ k s))|
          ≤ (L * ((M * δ) * q ^ k)) * |t - t₀| := hbd
        _ ≤ (L * ((M * δ) * q ^ k)) * δ :=
            mul_le_mul_of_nonneg_left hdt (by positivity)
        _ = (M * δ) * q ^ (k + 1) := by dsimp [q]; rw [pow_succ]; ring
  -- 3. Stima uniforme di Cauchy e passaggio al limite puntuale tramite N31 (criterio_cauchy_converge)
  have htail_bound : ∀ m n : ℕ, m ≤ n → ∀ t ∈ I,
      |picardIter f t₀ y₀ n t - picardIter f t₀ y₀ m t| ≤ (M * δ) * q ^ m / (1 - q) :=
    fun m n hmn t ht =>
      telescoping_geom_bound (mul_nonneg hM hδ_pos.le) hq_nn hq_lt1 (fun k => hstep_bound k t ht) m n hmn
  have hq_zero : Tendsto (fun m : ℕ => (M * δ) * q ^ m / (1 - q)) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ => q ^ m) atTop (nhds 0) :=
      limite_potenza_lt_one (by rwa [abs_of_nonneg hq_nn])
    simpa using ((tendsto_const_nhds (x := M * δ)).mul hpow).div_const (1 - q)
  have hconv_pt : ∀ t ∈ I, ∃ L_t : ℝ, Tendsto (fun k => picardIter f t₀ y₀ k t) atTop (nhds L_t) := by
    intro t ht
    apply criterio_cauchy_converge
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_zero ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbd_N : (M * δ) * q ^ N / (1 - q) < ε := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        exact div_nonneg (mul_nonneg (mul_nonneg hM hδ_pos.le) (pow_nonneg hq_nn N)) (by linarith))] at h1
      exact h1
    rcases le_total m n with hmn | hnm
    · have h1 := htail_bound m n hmn t ht
      have h2 : q ^ m ≤ q ^ N := pow_le_pow_of_le_one hq_nn hq_lt1.le hm
      have h3 : (M * δ) * q ^ m / (1 - q) ≤ (M * δ) * q ^ N / (1 - q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM hδ_pos.le)) (by linarith)
      rw [abs_sub_comm]; linarith
    · have h1 := htail_bound n m hnm t ht
      have h2 : q ^ n ≤ q ^ N := pow_le_pow_of_le_one hq_nn hq_lt1.le hn
      have h3 : (M * δ) * q ^ n / (1 - q) ≤ (M * δ) * q ^ N / (1 - q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM hδ_pos.le)) (by linarith)
      linarith
  let y : ℝ → ℝ := fun t => if ht : t ∈ I then Classical.choose (hconv_pt t ht) else y₀
  have hy_lim : ∀ t ∈ I, Tendsto (fun k => picardIter f t₀ y₀ k t) atTop (nhds (y t)) := fun t ht => by
    simp only [y, ht, ↓reduceDIte]
    exact Classical.choose_spec (hconv_pt t ht)
  -- 4. Stima uniforme |y t - y_m t| ≤ (M * δ) * q^m / (1 - q)
  have hunif : ∀ m : ℕ, ∀ t ∈ I, |y t - picardIter f t₀ y₀ m t| ≤ (M * δ) * q ^ m / (1 - q) := by
    intro m t ht
    have htend : Tendsto (fun n => |picardIter f t₀ y₀ n t - picardIter f t₀ y₀ m t|) atTop
        (nhds |y t - picardIter f t₀ y₀ m t|) :=
      ((hy_lim t ht).sub tendsto_const_nhds).abs
    exact le_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop m] with n hn using htail_bound m n hn t ht)
  -- 5. y resta in J = [y₀ - b, y₀ + b] ed è continua su I (limite uniforme di funzioni continue)
  have hy_mem : ∀ t ∈ I, y t ∈ J := fun t ht =>
    isClosed_Icc.mem_of_tendsto (hy_lim t ht) (Eventually.of_forall fun k => hiter_mem k t ht)
  have hy_cont : ContinuousOn y I := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_zero (ε / 3) (by linarith)
    have hbd_N : (M * δ) * q ^ N / (1 - q) < ε / 3 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
        (mul_nonneg (mul_nonneg hM hδ_pos.le) (pow_nonneg hq_nn N)) (by linarith))] at h1
      exact h1
    obtain ⟨η, hη, hη_spec⟩ := Metric.continuousWithinAt_iff.mp ((hiter_props N).1 t ht) (ε / 3) (by linarith)
    refine ⟨η, hη, fun s hs hdist => ?_⟩
    have h1 := hunif N s hs
    have h2 : |picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t| < ε / 3 := by
      simpa [Real.dist_eq] using hη_spec hs hdist
    have h3 := hunif N t ht
    rw [Real.dist_eq]
    calc |y s - y t|
        = |(y s - picardIter f t₀ y₀ N s) + (picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t) +
            (picardIter f t₀ y₀ N t - y t)| := by ring_nf
      _ ≤ |y s - picardIter f t₀ y₀ N s| + |picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t| +
            |picardIter f t₀ y₀ N t - y t| := by
          linarith [abs_add_le (y s - picardIter f t₀ y₀ N s) (picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t),
            abs_add_le ((y s - picardIter f t₀ y₀ N s) + (picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t))
              (picardIter f t₀ y₀ N t - y t)]
      _ = |y s - picardIter f t₀ y₀ N s| + |picardIter f t₀ y₀ N s - picardIter f t₀ y₀ N t| +
            |y t - picardIter f t₀ y₀ N t| := by rw [abs_sub_comm (picardIter f t₀ y₀ N t) (y t)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- 6. Passaggio al limite nell'equazione integrale: y(t) = y₀ + ∫_{t₀}^t f(s, y(s)) ds
  have hfy_cont : ContinuousOn (fun s => f s (y s)) I := hcomp_cont y hy_cont hy_mem
  have hy_int_eq : ∀ t ∈ I, y t = y₀ + ∫ s in t₀..t, f s (y s) := by
    intro t ht
    have hlim_rhs : Tendsto (fun k => picardIter f t₀ y₀ (k + 1) t) atTop
        (nhds (y₀ + ∫ s in t₀..t, f s (y s))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hsc : Tendsto (fun k : ℕ => (L * δ) * ((M * δ) * q ^ k / (1 - q))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := L * δ)).mul hq_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsc ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hfk := hcomp_cont _ (hiter_props k).1 (hiter_mem k)
      have hik : IntervalIntegrable (fun s => f s (picardIter f t₀ y₀ k s)) volume t₀ t := by
        rcases le_total t₀ t with hle | hle
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          exact (hfk.mono (Icc_subset_Icc ht₀_I.1 ht.2)).integrableOn_Icc
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
            (hfk.mono (Icc_subset_Icc ht.1 ht₀_I.2)).integrableOn_Icc).symm
      have hiy : IntervalIntegrable (fun s => f s (y s)) volume t₀ t := by
        rcases le_total t₀ t with hle | hle
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          exact (hfy_cont.mono (Icc_subset_Icc ht₀_I.1 ht.2)).integrableOn_Icc
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
            (hfy_cont.mono (Icc_subset_Icc ht.1 ht₀_I.2)).integrableOn_Icc).symm
      have hsub : picardIter f t₀ y₀ (k + 1) t - (y₀ + ∫ s in t₀..t, f s (y s)) =
          ∫ s in t₀..t, (f s (picardIter f t₀ y₀ k s) - f s (y s)) := by
        simp only [picardIter]
        rw [integral_sub hik hiy]; ring
      have hdt : |t - t₀| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hbd := abs_integral_le_of_bound (hfk.sub hfy_cont) ht₀_I ht fun s hs => by
        have h1 := hf_lip s (hI_sub hs) _ (hiter_mem k s hs) _ (hy_mem s hs)
        rw [abs_sub_comm (picardIter f t₀ y₀ k s) (y s)] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (hunif k s hs) hL)
      have hN_lt : (L * δ) * ((M * δ) * q ^ k / (1 - q)) < ε := by
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hL hδ_pos.le)
          (div_nonneg (mul_nonneg (mul_nonneg hM hδ_pos.le) (pow_nonneg hq_nn k)) (by linarith)))] at h1
        exact h1
      rw [Real.dist_eq, hsub]
      calc |∫ s in t₀..t, (f s (picardIter f t₀ y₀ k s) - f s (y s))|
          ≤ (L * ((M * δ) * q ^ k / (1 - q))) * |t - t₀| := hbd
        _ ≤ (L * ((M * δ) * q ^ k / (1 - q))) * δ :=
            mul_le_mul_of_nonneg_left hdt (mul_nonneg hL (div_nonneg
              (mul_nonneg (mul_nonneg hM hδ_pos.le) (pow_nonneg hq_nn k)) (by linarith)))
        _ = (L * δ) * ((M * δ) * q ^ k / (1 - q)) := by ring
        _ < ε := hN_lt
    have hlim_lhs : Tendsto (fun k => picardIter f t₀ y₀ (k + 1) t) atTop (nhds (y t)) :=
      (hy_lim t ht).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  -- 7. Derivabilità tramite TFC (N21)
  have hy_deriv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t := by
    intro t ht
    have hFd := (centered_integral_props ht₀_I hfy_cont).2 t ht
    have hadd : HasDerivAt (fun x => y₀ + ∫ s in t₀..x, f s (y s)) (f t (y t)) t :=
      ((hasDerivAt_const t y₀).add hFd).congr_deriv (by ring)
    refine hadd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact hy_int_eq x hx
  have hy0 : y t₀ = y₀ := by
    have := hy_int_eq t₀ ht₀_I
    simpa using this
  exact ⟨δ, hδ_pos, hδ_le_a, y, hy_cont, hy_mem, hy0, hy_deriv⟩

/-- **Teorema completo di Picard–Lindelöf (esistenza e unicità locale)**:
sul sottointervallo chiuso `[t₀ - η, t₀ + η]` esiste una soluzione `y` del problema di Cauchy
`y'(t) = f(t, y(t))`, `y(t₀) = y₀`, ed essa è **unica** tra tutte le soluzioni a valori in
`[y₀ - b, y₀ + b]`. -/
theorem teorema_picard_lindelof {f : ℝ → ℝ → ℝ} {t₀ y₀ a b M L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Icc (t₀ - a) (t₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b)))
    (hf_bdd : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ y ∈ Icc (y₀ - b) (y₀ + b), |f t y| ≤ M)
    (hf_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a),
      ∀ u ∈ Icc (y₀ - b) (y₀ + b), ∀ v ∈ Icc (y₀ - b) (y₀ + b),
        |f t u - f t v| ≤ L * |u - v|) :
    ∃ η > 0, η ≤ a ∧ ∃ y : ℝ → ℝ,
      (∀ t ∈ Icc (t₀ - η) (t₀ + η), y t ∈ Icc (y₀ - b) (y₀ + b)) ∧
      y t₀ = y₀ ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + η), HasDerivAt y (f t (y t)) t) ∧
      (∀ z : ℝ → ℝ,
        (∀ t ∈ Icc (t₀ - η) (t₀ + η), z t ∈ Icc (y₀ - b) (y₀ + b)) →
        z t₀ = y₀ →
        (∀ t ∈ Icc (t₀ - η) (t₀ + η), HasDerivAt z (f t (z t)) t) →
        ∀ t ∈ Icc (t₀ - η) (t₀ + η), z t = y t) := by
  obtain ⟨δ, hδ_pos, hδ_le_a, y, hy_cont, hy_mem, hy0, hy_deriv⟩ :=
    picard_esistenza_locale ha hb hM hL hf_cont hf_bdd hf_lip
  set η : ℝ := δ / 2
  have hη_pos : 0 < η := by positivity
  have hsub_oo : Icc (t₀ - η) (t₀ + η) ⊆ Ioo (t₀ - δ) (t₀ + δ) := fun t ht =>
    ⟨by dsimp [η] at ht; linarith [ht.1], by dsimp [η] at ht; linarith [ht.2]⟩
  have hsub_cc : Icc (t₀ - η) (t₀ + η) ⊆ Icc (t₀ - a) (t₀ + a) :=
    Icc_subset_Icc (by dsimp [η]; linarith) (by dsimp [η]; linarith)
  refine ⟨η, hη_pos, by dsimp [η]; linarith, y,
    fun t ht => hy_mem t (Ioo_subset_Icc_self (hsub_oo ht)), hy0,
    fun t ht => hy_deriv t (hsub_oo ht), ?_⟩
  intro z hz_mem hz0 hz_deriv
  have hz_cont : ContinuousOn z (Icc (t₀ - η) (t₀ + η)) :=
    fun t ht => (hz_deriv t ht).differentiableAt.continuousAt.continuousWithinAt
  have hfy_cont : ContinuousOn (fun t => f t (y t)) (Icc (t₀ - η) (t₀ + η)) :=
    hf_cont.comp (continuousOn_id.prodMk (hy_cont.mono (fun t ht => Ioo_subset_Icc_self (hsub_oo ht))))
      fun t ht => ⟨hsub_cc ht, hy_mem t (Ioo_subset_Icc_self (hsub_oo ht))⟩
  have hfz_cont : ContinuousOn (fun t => f t (z t)) (Icc (t₀ - η) (t₀ + η)) :=
    hf_cont.comp (continuousOn_id.prodMk hz_cont) fun t ht => ⟨hsub_cc ht, hz_mem t ht⟩
  exact picard_unicita_on (a := t₀ - η) (t₀ := t₀) (b := t₀ + η) (U := Icc (y₀ - b) (y₀ + b))
    ⟨by linarith, by linarith⟩ hL
    (fun t ht => hf_lip t (hsub_cc ht))
    hz_mem (fun t ht => hy_mem t (Ioo_subset_Icc_self (hsub_oo ht)))
    hz_deriv (fun t ht => hy_deriv t (hsub_oo ht))
    hfz_cont hfy_cont (by rw [hz0, hy0])

end Analisi1
