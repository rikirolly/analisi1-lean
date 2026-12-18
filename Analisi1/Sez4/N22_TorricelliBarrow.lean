import Analisi1.Sez2.N11_MonotoniaDerivata
import Analisi1.Sez4.N21_TFC

/-!
# Nodo 22 · Formula di Torricelli–Barrow

Dipende da: `N21_TFC` e `N11_MonotoniaDerivata`.
Se `f` è continua su `[a, b]` e `G` è una primitiva di `f` su `[a, b]` (`G` continua su `[a, b]`,
derivabile su `(a, b)` con `G' = f`), allora `∫ t in a..b, f t = G b - G a`.
Dimostrata applicando `costante_di_deriv_zero` a `x ↦ G x - ∫ t in a..x, f t`.
-/

open Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Formula di Torricelli–Barrow: `∫ t in a..b, f t = G b - G a`,
dimostrata combinando `teorema_fondamentale_calcolo` (`N21`) e `costante_di_deriv_zero` (`N11`). -/
theorem teorema_torricelli_barrow {f G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_deriv : ∀ x ∈ Ioo a b, HasDerivAt G (f x) x) :
    ∫ t in a..b, f t = G b - G a := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
  let H : ℝ → ℝ := fun x => G x - F x
  have hF_cont : ContinuousOn F (Icc a b) := continua_funzione_integrale hab hf_cont
  have hH_cont : ContinuousOn H (Icc a b) := hG_cont.sub hF_cont
  have hH_hd : ∀ x ∈ Ioo a b, HasDerivAt H 0 x := by
    intro x hx
    have hFd : HasDerivAt F (f x) x := teorema_fondamentale_calcolo hf_cont hx
    exact ((hG_deriv x hx).sub hFd).congr_deriv (sub_self _)
  have hH_diff : DifferentiableOn ℝ H (Ioo a b) :=
    fun x hx => (hH_hd x hx).differentiableAt.differentiableWithinAt
  have hconst := costante_di_deriv_zero hH_cont hH_diff (fun x hx => (hH_hd x hx).deriv)
  have heq : H b = H a := hconst b (right_mem_Icc.mpr hab) a (left_mem_Icc.mpr hab)
  simp only [H, F, integral_same, sub_zero] at heq
  linarith

end Analisi1
