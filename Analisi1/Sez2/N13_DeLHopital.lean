import Analisi1.Sez2.N12_Cauchy

/-!
# Nodo 13 · Teorema di de l'Hôpital (forma 0/0)

Dipende da: `N12_Cauchy`.
Dimostrato direttamente tramite `teorema_cauchy_ratio` sugli intervalli `[a, x]` (limite destro)
e `[x, a]` (limite sinistro).
-/

open Filter Topology Set

namespace Analisi1

/-- De l'Hôpital da destra per la forma indeterminata `0/0`. -/
theorem de_lhopital_zero_destra {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hfa : f a = 0) (hga : g a = 0)
    (hg'_ne : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (nhdsWithin a (Ioi a)) (nhds L)) :
    Tendsto (fun x => f x / g x) (nhdsWithin a (Ioi a)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
  refine ⟨min δ (b - a), lt_min hδ_pos (by linarith), fun x hx hdist => ?_⟩
  have hx_gt : a < x := hx
  have hx_lt_b : x < b := by
    have : |x - a| < b - a := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hsub_cc : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx_lt_b.le
  have hsub_oo : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx_lt_b.le
  obtain ⟨_, c, hc, hratio⟩ := teorema_cauchy_ratio hx_gt
    (hf_cont.mono hsub_cc) (hg_cont.mono hsub_cc)
    (hf_diff.mono hsub_oo) (hg_diff.mono hsub_oo)
    (fun t ht => hg'_ne t (hsub_oo ht))
  have hc_dist : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    have hx_d : x - a < δ := by
      have : |x - a| < δ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
      rwa [abs_of_pos (by linarith)] at this
    linarith [hc.2]
  have hfg : f x / g x = deriv f c / deriv g c := by
    simpa [hfa, hga] using hratio
  rw [hfg]
  exact hδ hc.1 hc_dist

/-- De l'Hôpital da sinistra per la forma indeterminata `0/0` (dedotto dal caso destro
riflettendo `t ↦ -t`). -/
theorem de_lhopital_zero_sinistra {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hfb : f b = 0) (hgb : g b = 0)
    (hg'_ne : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (nhdsWithin b (Iio b)) (nhds L)) :
    Tendsto (fun x => f x / g x) (nhdsWithin b (Iio b)) (nhds L) := by
  let F : ℝ → ℝ := fun t => f (-t)
  let G : ℝ → ℝ := fun t => g (-t)
  have hmaps_cc : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps_oo : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hF_deriv : ∀ t ∈ Ioo (-b) (-a), deriv F t = -deriv f (-t) := by
    intro t ht
    have hd : HasDerivAt f (deriv f (-t)) (-t) :=
      (hf_diff.differentiableAt (Ioo_mem_nhds (hmaps_oo ht).1 (hmaps_oo ht).2)).hasDerivAt
    have hcomp : HasDerivAt F (deriv f (-t) * (-1)) t := hd.comp t (hasDerivAt_neg t)
    simpa using hcomp.deriv
  have hG_deriv : ∀ t ∈ Ioo (-b) (-a), deriv G t = -deriv g (-t) := by
    intro t ht
    have hd : HasDerivAt g (deriv g (-t)) (-t) :=
      (hg_diff.differentiableAt (Ioo_mem_nhds (hmaps_oo ht).1 (hmaps_oo ht).2)).hasDerivAt
    have hcomp : HasDerivAt G (deriv g (-t) * (-1)) t := hd.comp t (hasDerivAt_neg t)
    simpa using hcomp.deriv
  have hG'_ne : ∀ t ∈ Ioo (-b) (-a), deriv G t ≠ 0 := by
    intro t ht
    rw [hG_deriv t ht]
    exact neg_ne_zero.mpr (hg'_ne (-t) (hmaps_oo ht))
  have hlim_neg : Tendsto (fun t => deriv F t / deriv G t) (nhdsWithin (-b) (Ioi (-b))) (nhds L) := by
    have hcomp_t : Tendsto Neg.neg (nhdsWithin (-b) (Ioi (-b))) (nhdsWithin b (Iio b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using continuous_neg.tendsto (-b) : Tendsto Neg.neg (nhds (-b)) (nhds b)).mono_left
          nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; show -t < b; linarith [show -b < t from ht])
    have hev : (fun t => deriv F t / deriv G t) =ᶠ[nhdsWithin (-b) (Ioi (-b))]
        (fun t => deriv f (-t) / deriv g (-t)) := by
      filter_upwards [Ioo_mem_nhdsGT (show -b < -a by linarith)] with t ht
      rw [hF_deriv t ht, hG_deriv t ht, neg_div_neg_eq]
    exact (hlim.comp hcomp_t).congr' hev.symm
  have hres := de_lhopital_zero_destra (show -b < -a by linarith)
    (hf_cont.comp continuous_neg.continuousOn hmaps_cc)
    (hg_cont.comp continuous_neg.continuousOn hmaps_cc)
    (hf_diff.comp (differentiableOn_neg _) hmaps_oo)
    (hg_diff.comp (differentiableOn_neg _) hmaps_oo)
    (by simp [hfb]) (by simp [hgb])
    hG'_ne hlim_neg
  have hback : Tendsto Neg.neg (nhdsWithin b (Iio b)) (nhdsWithin (-b) (Ioi (-b))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using continuous_neg.tendsto b : Tendsto Neg.neg (nhds b) (nhds (-b))).mono_left
        nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; show -b < -x; linarith [show x < b from hx])
  exact (hres.comp hback).congr fun x => by simp

/-- De l'Hôpital bilatero per la forma indeterminata `0/0` in un punto interno `x₀ ∈ (a, b)`. -/
theorem de_lhopital_zero {f g : ℝ → ℝ} {a x₀ b L : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b \ {x₀}))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b \ {x₀}))
    (hfx : f x₀ = 0) (hgx : g x₀ = 0)
    (hg'_ne : ∀ x ∈ Ioo a b \ {x₀}, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (nhdsWithin x₀ {x₀}ᶜ) (nhds L)) :
    Tendsto (fun x => f x / g x) (nhdsWithin x₀ {x₀}ᶜ) (nhds L) := by
  have hR := de_lhopital_zero_destra hxb
    (hf_cont.mono (Icc_subset_Icc_left hax.le))
    (hg_cont.mono (Icc_subset_Icc_left hax.le))
    (hf_diff.mono fun x hx => ⟨⟨lt_trans hax hx.1, hx.2⟩, ne_of_gt hx.1⟩)
    (hg_diff.mono fun x hx => ⟨⟨lt_trans hax hx.1, hx.2⟩, ne_of_gt hx.1⟩)
    hfx hgx
    (fun x hx => hg'_ne x ⟨⟨lt_trans hax hx.1, hx.2⟩, ne_of_gt hx.1⟩)
    (hlim.mono_left (nhdsWithin_mono x₀ fun x hx => ne_of_gt hx))
  have hL := de_lhopital_zero_sinistra hax
    (hf_cont.mono (Icc_subset_Icc_right hxb.le))
    (hg_cont.mono (Icc_subset_Icc_right hxb.le))
    (hf_diff.mono fun x hx => ⟨⟨hx.1, lt_trans hx.2 hxb⟩, ne_of_lt hx.2⟩)
    (hg_diff.mono fun x hx => ⟨⟨hx.1, lt_trans hx.2 hxb⟩, ne_of_lt hx.2⟩)
    hfx hgx
    (fun x hx => hg'_ne x ⟨⟨hx.1, lt_trans hx.2 hxb⟩, ne_of_lt hx.2⟩)
    (hlim.mono_left (nhdsWithin_mono x₀ fun x hx => ne_of_lt hx))
  have hunion : ({x₀}ᶜ : Set ℝ) = Iio x₀ ∪ Ioi x₀ := by
    ext x
    constructor
    · intro hx; exact lt_or_gt_of_ne hx
    · rintro (h | h); exact ne_of_lt h; exact ne_of_gt h
  rw [hunion, nhdsWithin_union]
  exact hL.sup hR

end Analisi1
