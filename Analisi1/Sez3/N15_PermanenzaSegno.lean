import Mathlib

/-!
# Nodo 15 · Teorema della permanenza del segno

Se una funzione tende a un limite `L > 0`, allora è definitivamente strettamente positiva
(e analogamente per `L < 0`). Include anche la versione inversa (limite di funzione `≥ 0`).
-/

open Filter Topology

namespace Analisi1

/-- Permanenza del segno (caso positivo): se `f → L > 0`, allora definitivamente `f x > 0`. -/
theorem permanenza_segno_pos {α : Type*} {l : Filter α} {f : α → ℝ} {L : ℝ}
    (hlim : Tendsto f l (nhds L)) (hL : 0 < L) :
    ∀ᶠ x in l, 0 < f x :=
  hlim.eventually (Ioi_mem_nhds hL)

/-- Permanenza del segno (caso negativo): se `f → L < 0`, allora definitivamente `f x < 0`. -/
theorem permanenza_segno_neg {α : Type*} {l : Filter α} {f : α → ℝ} {L : ℝ}
    (hlim : Tendsto f l (nhds L)) (hL : L < 0) :
    ∀ᶠ x in l, f x < 0 :=
  hlim.eventually (Iio_mem_nhds hL)

/-- Forma esplicita `δ` per limiti forati in `x₀`: se `f(x) → L > 0` per `x → x₀` (`x ≠ x₀`),
esiste `δ > 0` tale che `0 < |x - x₀| < δ ⇒ f(x) > 0`. -/
theorem permanenza_segno_pos_delta {f : ℝ → ℝ} {x₀ L : ℝ}
    (hlim : Tendsto f (nhdsWithin x₀ {x₀}ᶜ) (nhds L)) (hL : 0 < L) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ → 0 < f x := by
  have hev := permanenza_segno_pos hlim hL
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  exact ⟨δ, hδ, fun x hne hdist => h (by simpa [Real.dist_eq] using hdist) hne⟩

/-- Inverso della permanenza del segno (forma debole):
se definitivamente `0 ≤ f x` e `f → L`, allora `0 ≤ L`. -/
theorem permanenza_segno_inverso {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ} {L : ℝ}
    (hlim : Tendsto f l (nhds L)) (hnonneg : ∀ᶠ x in l, 0 ≤ f x) :
    0 ≤ L :=
  ge_of_tendsto hlim hnonneg

end Analisi1
