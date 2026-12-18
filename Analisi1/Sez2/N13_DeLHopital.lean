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

/-- De l'Hôpital a `+∞` per la forma `0/0`:
se `f(x) → 0`, `g(x) → 0` e `f'(x)/g'(x) → L` per `x → +∞`, allora `f(x)/g(x) → L`.
Dimostrato riducendosi a `de_lhopital_zero_destra` con il cambio `t = 1 / x`. -/
theorem de_lhopital_zero_atTop {f g : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hf_diff : DifferentiableOn ℝ f (Ioi a))
    (hg_diff : DifferentiableOn ℝ g (Ioi a))
    (hf0 : Tendsto f atTop (nhds 0))
    (hg0 : Tendsto g atTop (nhds 0))
    (hg'_ne : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) atTop (nhds L)) :
    Tendsto (fun x => f x / g x) atTop (nhds L) := by
  let F : ℝ → ℝ := fun t => if t = 0 then 0 else f t⁻¹
  let G : ℝ → ℝ := fun t => if t = 0 then 0 else g t⁻¹
  have hb : (0 : ℝ) < (a + 1)⁻¹ := by positivity
  have hmaps : ∀ t ∈ Ioo (0 : ℝ) (a + 1)⁻¹, a < t⁻¹ := fun t ht => by
    have h1 : a + 1 < t⁻¹ := (lt_inv_comm₀ (show 0 < a + 1 by linarith) ht.1).mpr ht.2
    linarith
  have hinv_t : Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hF_cont : ContinuousOn F (Icc 0 (a + 1)⁻¹) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
      have h1 : Tendsto (fun s : ℝ => f s⁻¹) (nhdsWithin 0 (Ioi 0)) (nhds 0) := hf0.comp hinv_t
      have h2 : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [F, ne_of_gt (show (0 : ℝ) < s from hs)])
      rw [Metric.tendsto_nhdsWithin_nhds] at h2 ⊢
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := h2 ε hε
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      by_cases hs0 : s = 0
      · subst hs0; simp [F, hε]
      · exact h (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hdist
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hgt : a < t⁻¹ := by
        have h1 : a + 1 ≤ t⁻¹ := (le_inv_comm₀ (show 0 < a + 1 by linarith) ht_pos).mpr ht.2
        linarith
      have hca : ContinuousAt f t⁻¹ := (hf_diff.differentiableAt (Ioi_mem_nhds hgt)).continuousAt
      have hev : F =ᶠ[nhds t] (fun s => f s⁻¹) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [F, ne_of_gt (show (0 : ℝ) < s from hs)]
      exact (hca.comp (continuousAt_inv₀ ht0)).congr_of_eventuallyEq hev |>.continuousWithinAt
  have hG_cont : ContinuousOn G (Icc 0 (a + 1)⁻¹) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]
      have h1 : Tendsto (fun s : ℝ => g s⁻¹) (nhdsWithin 0 (Ioi 0)) (nhds 0) := hg0.comp hinv_t
      have h2 : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        h1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [G, ne_of_gt (show (0 : ℝ) < s from hs)])
      rw [Metric.tendsto_nhdsWithin_nhds] at h2 ⊢
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := h2 ε hε
      refine ⟨δ, hδ, fun s hs hdist => ?_⟩
      by_cases hs0 : s = 0
      · subst hs0; simp [G, hε]
      · exact h (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hdist
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hgt : a < t⁻¹ := by
        have h1 : a + 1 ≤ t⁻¹ := (le_inv_comm₀ (show 0 < a + 1 by linarith) ht_pos).mpr ht.2
        linarith
      have hca : ContinuousAt g t⁻¹ := (hg_diff.differentiableAt (Ioi_mem_nhds hgt)).continuousAt
      have hev : G =ᶠ[nhds t] (fun s => g s⁻¹) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [G, ne_of_gt (show (0 : ℝ) < s from hs)]
      exact (hca.comp (continuousAt_inv₀ ht0)).congr_of_eventuallyEq hev |>.continuousWithinAt
  have hF_hd : ∀ t ∈ Ioo 0 (a + 1)⁻¹, HasDerivAt F (deriv f t⁻¹ * (-(t ^ 2)⁻¹)) t := by
    intro t ht
    have hfd : HasDerivAt f (deriv f t⁻¹) t⁻¹ :=
      (hf_diff.differentiableAt (Ioi_mem_nhds (hmaps t ht))).hasDerivAt
    have hcomp := hfd.comp t (hasDerivAt_inv (ne_of_gt ht.1))
    have hev : F =ᶠ[nhds t] (fun s => f s⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp [F, ne_of_gt (show (0 : ℝ) < s from hs)]
    exact hcomp.congr_of_eventuallyEq hev
  have hG_hd : ∀ t ∈ Ioo 0 (a + 1)⁻¹, HasDerivAt G (deriv g t⁻¹ * (-(t ^ 2)⁻¹)) t := by
    intro t ht
    have hgd : HasDerivAt g (deriv g t⁻¹) t⁻¹ :=
      (hg_diff.differentiableAt (Ioi_mem_nhds (hmaps t ht))).hasDerivAt
    have hcomp := hgd.comp t (hasDerivAt_inv (ne_of_gt ht.1))
    have hev : G =ᶠ[nhds t] (fun s => g s⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp [G, ne_of_gt (show (0 : ℝ) < s from hs)]
    exact hcomp.congr_of_eventuallyEq hev
  have hG'_ne : ∀ t ∈ Ioo 0 (a + 1)⁻¹, deriv G t ≠ 0 := by
    intro t ht
    rw [(hG_hd t ht).deriv]
    exact mul_ne_zero (hg'_ne t⁻¹ (hmaps t ht)) (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ne_of_gt ht.1))))
  have hlim_0 : Tendsto (fun t => deriv F t / deriv G t) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
    have hev : (fun t => deriv F t / deriv G t) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun t => deriv f t⁻¹ / deriv g t⁻¹) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with t ht
      rw [(hF_hd t ht).deriv, (hG_hd t ht).deriv]
      have hne : -(t ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ne_of_gt ht.1)))
      exact mul_div_mul_right _ _ hne
    exact (hlim.comp hinv_t).congr' hev.symm
  have hres := de_lhopital_zero_destra hb hF_cont hG_cont
    (fun t ht => (hF_hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hG_hd t ht).differentiableAt.differentiableWithinAt)
    (by simp [F]) (by simp [G]) hG'_ne hlim_0
  have hback : Tendsto (fun x : ℝ => x⁻¹) atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_inv_atTop_zero (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact inv_pos.mpr hx)
  refine (hres.comp hback).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : x⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hx)
  simp [F, G, hne]

/-- De l'Hôpital da destra per la forma indeterminata `∞/∞`:
se `g(x) → +∞` per `x → a⁺`, `g' ≠ 0` su `(a, b)` e `f'(x)/g'(x) → L`, allora `f(x)/g(x) → L`.
Dimostrato tramite `teorema_cauchy_ratio` sugli intervalli `[x, c]`. -/
theorem de_lhopital_infty_destra {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg_inf : Tendsto g (nhdsWithin a (Ioi a)) atTop)
    (hg'_ne : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (nhdsWithin a (Ioi a)) (nhds L)) :
    Tendsto (fun x => f x / g x) (nhdsWithin a (Ioi a)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ⟩ := hlim (ε / 2) (by linarith)
  -- Scegliamo c ∈ (a, min (a + δ₁) b) tale che g c > 0 (esiste perché g(x) → +∞ per x → a⁺)
  have hpos_ev : ∀ᶠ t in nhdsWithin a (Ioi a), t < min (a + δ₁) b ∧ 0 < g t := by
    have hlt : a < min (a + δ₁) b := lt_min (by linarith) hab
    filter_upwards [Ioo_mem_nhdsGT hlt, hg_inf.eventually_gt_atTop (0 : ℝ)] with t ht1 ht2
    exact ⟨ht1.2, ht2⟩
  have hex_c : ∃ c ∈ Ioi a, c < min (a + δ₁) b ∧ 0 < g c := by
    have h1 := hpos_ev.and self_mem_nhdsWithin
    obtain ⟨c, hc1, hc2⟩ := h1.exists
    exact ⟨c, hc2, hc1.1, hc1.2⟩
  obtain ⟨c, hac, hc_min, hgc_pos⟩ := hex_c
  have hcb : c < b := lt_of_lt_of_le hc_min (min_le_right _ _)
  have hc_d1 : c - a < δ₁ := by linarith [lt_of_lt_of_le hc_min (min_le_left _ _)]
  have hrem_tend : Tendsto (fun x => (f c - L * g c) / g x) (nhdsWithin a (Ioi a)) (nhds 0) :=
    (tendsto_const_nhds (x := f c - L * g c)).div_atTop hg_inf
  have hrem_ev : ∀ᶠ x in nhdsWithin a (Ioi a), |(f c - L * g c) / g x| < ε / 2 := by
    have := hrem_tend.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 2 by linarith))
    filter_upwards [this] with x hx
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
  have hcomb : ∀ᶠ x in nhdsWithin a (Ioi a),
      x < c ∧ g c < g x ∧ |(f c - L * g c) / g x| < ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT hac, hg_inf.eventually_gt_atTop (g c), hrem_ev] with x hx1 hx2 hx3
    exact ⟨hx1.2, hx2, hx3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hcomb
  refine ⟨δ₂, hδ₂, fun x hx hdist => ?_⟩
  obtain ⟨hxc, hgc_lt, hrem_lt⟩ := hδ₂_spec hdist hx
  have hgx_pos : 0 < g x := lt_trans hgc_pos hgc_lt
  have hsub_cc : Icc x c ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_lt_of_le hx ht.1, lt_of_le_of_lt ht.2 hcb⟩
  have hsub_oo : Ioo x c ⊆ Ioo a b := fun t ht =>
    ⟨lt_trans hx ht.1, lt_trans ht.2 hcb⟩
  obtain ⟨_, ξ, hξ, hratio⟩ := teorema_cauchy_ratio hxc
    (hf_diff.continuousOn.mono hsub_cc) (hg_diff.continuousOn.mono hsub_cc)
    (hf_diff.mono hsub_oo) (hg_diff.mono hsub_oo)
    (fun t ht => hg'_ne t (hsub_oo ht))
  have hξ_gt : a < ξ := lt_trans hx hξ.1
  have hξ_dist : dist ξ a < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [hξ.2]
  have hq_lt : |deriv f ξ / deriv g ξ - L| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hξ_gt hξ_dist
  have hg_sub_ne : g c - g x ≠ 0 := by linarith
  have hgx_ne : g x ≠ 0 := hgx_pos.ne'
  have hfx_eq : f c - f x = (deriv f ξ / deriv g ξ) * (g c - g x) := by
    have := congrArg (fun r => r * (g c - g x)) hratio
    field_simp [hg_sub_ne] at this ⊢
    linarith
  have hid : f x / g x - L =
      (deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x) + (f c - L * g c) / g x := by
    field_simp [hgx_ne]
    linarith
  have hfrac_pos : 0 < (g x - g c) / g x := div_pos (by linarith) hgx_pos
  have hfrac_le : (g x - g c) / g x ≤ 1 := (div_le_one hgx_pos).mpr (by linarith)
  rw [Real.dist_eq, hid]
  calc |(deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x) + (f c - L * g c) / g x|
      ≤ |(deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x)| + |(f c - L * g c) / g x| :=
        abs_add_le _ _
    _ = |deriv f ξ / deriv g ξ - L| * ((g x - g c) / g x) + |(f c - L * g c) / g x| := by
        rw [abs_mul, abs_of_pos hfrac_pos]
    _ ≤ |deriv f ξ / deriv g ξ - L| * 1 + |(f c - L * g c) / g x| := by
        gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- De l'Hôpital a `+∞` per la forma indeterminata `∞/∞`:
se `g(x) → +∞` e `f'(x)/g'(x) → L` per `x → +∞`, allora `f(x)/g(x) → L`.
Dimostrato direttamente tramite `teorema_cauchy_ratio` sugli intervalli `[c, x]`. -/
theorem de_lhopital_infty_atTop {f g : ℝ → ℝ} {a L : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi a))
    (hg_diff : DifferentiableOn ℝ g (Ioi a))
    (hg_inf : Tendsto g atTop atTop)
    (hg'_ne : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hlim : Tendsto (fun x => deriv f x / deriv g x) atTop (nhds L)) :
    Tendsto (fun x => f x / g x) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hlim (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hg_inf) 1)
  set c : ℝ := max (max a M₁) M₂ + 1
  have hac : a < c := by dsimp [c]; linarith [le_max_left a M₁, le_max_left (max a M₁) M₂]
  have hM1_lt : M₁ < c := by dsimp [c]; linarith [le_max_right a M₁, le_max_left (max a M₁) M₂]
  have hgc_pos : 0 < g c := by
    have : 1 ≤ g c := hM₂ c (by dsimp [c]; linarith [le_max_right (max a M₁) M₂])
    linarith
  have hrem_tend : Tendsto (fun x => (f c - L * g c) / g x) atTop (nhds 0) :=
    (tendsto_const_nhds (x := f c - L * g c)).div_atTop hg_inf
  obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp hrem_tend (ε / 2) (by linarith)
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.mp ((tendsto_atTop.mp hg_inf) (g c + 1))
  refine ⟨max (max (c + 1) M₃) M₄, fun x hx => ?_⟩
  have hcx : c < x := by
    have : c + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    linarith
  have hgc_lt : g c < g x := by
    have : g c + 1 ≤ g x := hM₄ x (le_trans (le_max_right _ _) hx)
    linarith
  have hgx_pos : 0 < g x := lt_trans hgc_pos hgc_lt
  have hrem_lt : |(f c - L * g c) / g x| < ε / 2 := by
    have := hM₃ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
    simpa only [Real.dist_eq, sub_zero] using this
  have hsub_cc : Icc c x ⊆ Ioi a := fun t ht => lt_of_lt_of_le hac ht.1
  have hsub_oo : Ioo c x ⊆ Ioi a := fun t ht => lt_trans hac ht.1
  obtain ⟨_, ξ, hξ, hratio⟩ := teorema_cauchy_ratio hcx
    (hf_diff.continuousOn.mono hsub_cc) (hg_diff.continuousOn.mono hsub_cc)
    (hf_diff.mono hsub_oo) (hg_diff.mono hsub_oo)
    (fun t ht => hg'_ne t (hsub_oo ht))
  have hq_lt : |deriv f ξ / deriv g ξ - L| < ε / 2 := by
    have := hM₁ ξ (by linarith [hξ.1])
    simpa [Real.dist_eq] using this
  have hg_sub_ne : g x - g c ≠ 0 := by linarith
  have hgx_ne : g x ≠ 0 := hgx_pos.ne'
  have hfx_eq : f x - f c = (deriv f ξ / deriv g ξ) * (g x - g c) := by
    have := congrArg (fun r => r * (g x - g c)) hratio
    field_simp [hg_sub_ne] at this ⊢
    linarith
  have hid : f x / g x - L =
      (deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x) + (f c - L * g c) / g x := by
    field_simp [hgx_ne]
    linarith
  have hfrac_pos : 0 < (g x - g c) / g x := div_pos (by linarith) hgx_pos
  have hfrac_le : (g x - g c) / g x ≤ 1 := (div_le_one hgx_pos).mpr (by linarith)
  rw [Real.dist_eq, hid]
  calc |(deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x) + (f c - L * g c) / g x|
      ≤ |(deriv f ξ / deriv g ξ - L) * ((g x - g c) / g x)| + |(f c - L * g c) / g x| :=
        abs_add_le _ _
    _ = |deriv f ξ / deriv g ξ - L| * ((g x - g c) / g x) + |(f c - L * g c) / g x| := by
        rw [abs_mul, abs_of_pos hfrac_pos]
    _ ≤ |deriv f ξ / deriv g ξ - L| * 1 + |(f c - L * g c) / g x| := by
        gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end Analisi1
