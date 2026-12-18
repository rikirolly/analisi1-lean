import Analisi1.Sez1.N06_BolzanoWeierstrass

/-!
# Nodo 23 · Teorema di Heine–Cantor (uniforme continuità su un compatto)

Dipende da: `N06_BolzanoWeierstrass`.
Ogni funzione continua su un intervallo chiuso e limitato `[a, b]` è uniformemente continua su `[a, b]`.
Dimostrazione classica per assurdo tramite `bolzano_weierstrass`.
-/

open Filter Topology Set

namespace Analisi1

/-- Teorema di Heine–Cantor su `[a, b]`. -/
theorem teorema_heine_cantor {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := by
  rw [Metric.uniformContinuousOn_iff]
  by_contra hnot
  push_neg at hnot
  obtain ⟨ε, hε, hfail⟩ := hnot
  have hex : ∀ n : ℕ, ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      dist x y < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f x) (f y) :=
    fun n => hfail (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx y hy hdist hfdist using hex
  have hxbdd : ∃ M : ℝ, ∀ n : ℕ, |x n| ≤ M := by
    refine ⟨max |a| |b|, fun n => ?_⟩
    rw [abs_le]
    have h1 := hx n
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|, h1.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, h1.2]
  obtain ⟨φ, hφ, c, hx_lim⟩ := bolzano_weierstrass hxbdd
  have hc : c ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hx_lim (Eventually.of_forall fun k => hx (φ k))
  have hgap : Tendsto (fun k : ℕ => dist (x (φ k)) (y (φ k))) atTop (nhds 0) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun k => dist_nonneg) (fun k => (hdist (φ k)).le)
  have hy_lim : Tendsto (fun k => y (φ k)) atTop (nhds c) := by
    rw [tendsto_iff_dist_tendsto_zero] at hx_lim ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hx_lim.add hgap)
      (fun k => dist_nonneg) fun k => ?_
    simpa [add_comm, dist_comm (y (φ k)) (x (φ k))] using dist_triangle (y (φ k)) (x (φ k)) c
  have hfx_lim : Tendsto (fun k => f (x (φ k))) atTop (nhds (f c)) :=
    (hf c hc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun k => hx (φ k)))
  have hfy_lim : Tendsto (fun k => f (y (φ k))) atTop (nhds (f c)) :=
    (hf c hc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
      (Eventually.of_forall fun k => hy (φ k)))
  have hdf_lim : Tendsto (fun k => dist (f (x (φ k))) (f (y (φ k)))) atTop (nhds 0) := by
    simpa using hfx_lim.dist hfy_lim
  have hlt : ∀ᶠ k in atTop, dist (f (x (φ k))) (f (y (φ k))) < ε :=
    hdf_lim.eventually (Iio_mem_nhds hε)
  obtain ⟨k, hk⟩ := hlt.exists
  linarith [hfdist (φ k)]

/-- Forma esplicita `ε–δ` del teorema di Heine–Cantor. -/
theorem heine_cantor_eps_delta {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ → |f x - f y| < ε := by
  have hu := teorema_heine_cantor hf
  rw [Metric.uniformContinuousOn_iff] at hu
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy => by
    simpa [Real.dist_eq] using h x hx y hy (by simpa [Real.dist_eq] using hxy)⟩

end Analisi1
