import Analisi1.Sez4.N21_TFC
import Analisi1.Sez4.N22_TorricelliBarrow

/-!
# Nodo 26 · Integrazione per parti e per sostituzione

Dipende da: `N21_TFC` (`continua_funzione_integrale`, `teorema_fondamentale_calcolo`) e `N22_TorricelliBarrow` (`teorema_torricelli_barrow`).
Entrambe le regole sono dedotte direttamente da `teorema_torricelli_barrow`.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Integrazione per parti:
`∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x`.
Dimostrata applicando `teorema_torricelli_barrow` al prodotto `f * g`. -/
theorem integrazione_per_parti {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hg'_cont : ContinuousOn g' (Icc a b))
    (hf_d : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hg_d : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hsum_cont : ContinuousOn (fun x => f' x * g x + f x * g' x) (Icc a b) :=
    (hf'_cont.mul hg_cont).add (hf_cont.mul hg'_cont)
  have hprod_cont : ContinuousOn (fun x => f x * g x) (Icc a b) := hf_cont.mul hg_cont
  have hprod_d : ∀ x ∈ Ioo a b, HasDerivAt (fun t => f t * g t) (f' x * g x + f x * g' x) x :=
    fun x hx => (hf_d x hx).mul (hg_d x hx)
  have htb : ∫ x in a..b, (f' x * g x + f x * g' x) = f b * g b - f a * g a :=
    teorema_torricelli_barrow hab hsum_cont hprod_cont hprod_d
  have hi1 : IntervalIntegrable (fun x => f' x * g x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hf'_cont.mul hg_cont).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun x => f x * g' x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hf_cont.mul hg'_cont).integrableOn_Icc
  rw [integral_add hi1 hi2] at htb
  linarith

/-- Integrazione per sostituzione:
`∫ x in a..b, f (g x) * g' x = ∫ u in g a..g b, f u`.
Dimostrata applicando `teorema_torricelli_barrow` a `F ∘ g`, dove `F(u) = ∫ t in c..u, f t`. -/
theorem integrazione_per_sostituzione {f g g' : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc c d))
    (hg_cont : ContinuousOn g (Icc a b))
    (hg'_cont : ContinuousOn g' (Icc a b))
    (hg_d : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg_maps : ∀ x ∈ Ioo a b, g x ∈ Ioo c d)
    (hga : g a ∈ Icc c d) (hgb : g b ∈ Icc c d) :
    ∫ x in a..b, f (g x) * g' x = ∫ u in g a..g b, f u := by
  let F : ℝ → ℝ := fun u => ∫ t in c..u, f t
  have hcd : c ≤ d := le_trans hga.1 hga.2
  have hF_cont : ContinuousOn F (Icc c d) := continua_funzione_integrale hcd hf_cont
  have hg_maps_cc : MapsTo g (Icc a b) (Icc c d) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact hga
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hgb
      · exact Ioo_subset_Icc_self (hg_maps x ⟨hgt, hlt⟩)
  have hcomp_cont : ContinuousOn (fun x => f (g x) * g' x) (Icc a b) :=
    (hf_cont.comp hg_cont hg_maps_cc).mul hg'_cont
  have hFg_cont : ContinuousOn (fun x => F (g x)) (Icc a b) :=
    hF_cont.comp hg_cont hg_maps_cc
  have hFg_d : ∀ x ∈ Ioo a b, HasDerivAt (fun t => F (g t)) (f (g x) * g' x) x := by
    intro x hx
    have hFd : HasDerivAt F (f (g x)) (g x) :=
      teorema_fondamentale_calcolo hf_cont (hg_maps x hx)
    exact hFd.comp x (hg_d x hx)
  have h1 : ∫ x in a..b, f (g x) * g' x = F (g b) - F (g a) :=
    teorema_torricelli_barrow hab hcomp_cont hFg_cont hFg_d
  have hi_a : IntervalIntegrable f volume c (g a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hga.1]
    exact (hf_cont.mono (Icc_subset_Icc_right hga.2)).integrableOn_Icc
  have hi_ab : IntervalIntegrable f volume (g a) (g b) := by
    rcases le_total (g a) (g b) with hle | hle
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      exact (hf_cont.mono (Icc_subset_Icc hga.1 hgb.2)).integrableOn_Icc
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle |>.mpr
        (hf_cont.mono (Icc_subset_Icc hgb.1 hga.2)).integrableOn_Icc).symm
  have hadd := integral_add_adjacent_intervals hi_a hi_ab
  rw [h1]
  simp only [F]
  linarith

end Analisi1
