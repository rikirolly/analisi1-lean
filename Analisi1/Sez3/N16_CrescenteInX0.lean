import Analisi1.Sez1.N01_Completezza
import Analisi1.Sez3.N15_PermanenzaSegno

/-!
# Nodo 16 · `f'(x₀) > 0 ⇒ crescente in x₀`

Dipende da: `N15_PermanenzaSegno` (per `crescente_in_x0` e `decrescente_in_x0`)
e `N01_Completezza` (usato tramite `completezza_sup` nel lemma ponte `le_of_deriv_pos_on_Ioo`).
Applicando la permanenza del segno al rapporto incrementale `(f x - f x₀) / (x - x₀)`
si ottiene un intorno `(x₀ - δ, x₀ + δ)` in cui `f x < f x₀` per `x < x₀` e
`f x₀ < f x` per `x > x₀`.
-/

open Filter Topology

namespace Analisi1

/-- Se `f'(x₀) > 0`, allora `f` è localmente crescente in `x₀`:
esiste `δ > 0` tale che per `x ∈ (x₀ - δ, x₀)` si ha `f x < f x₀`,
e per `x ∈ (x₀, x₀ + δ)` si ha `f x₀ < f x`. -/
theorem crescente_in_x0 {f : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt f d x₀) (hpos : 0 < d) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      (x < x₀ → f x < f x₀) ∧ (x₀ < x → f x₀ < f x) := by
  have hslope : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x => by simp [slope_def_field]
  obtain ⟨δ, hδ, h⟩ := permanenza_segno_pos_delta hslope hpos
  refine ⟨δ, hδ, fun x hdist => ⟨?_, ?_⟩⟩
  · intro hlt
    have hq : 0 < (f x - f x₀) / (x - x₀) := h x (ne_of_lt hlt) hdist
    have hmul : (f x - f x₀) / (x - x₀) * (x - x₀) < 0 :=
      mul_neg_of_pos_of_neg hq (by linarith)
    have hne : x - x₀ ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hne] at hmul
    linarith
  · intro hgt
    have hq : 0 < (f x - f x₀) / (x - x₀) := h x (ne_of_gt hgt) hdist
    have hmul : 0 < (f x - f x₀) / (x - x₀) * (x - x₀) :=
      mul_pos hq (by linarith)
    have hne : x - x₀ ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hne] at hmul
    linarith

/-- Se `f'(x₀) < 0`, allora `f` è localmente decrescente in `x₀`. -/
theorem decrescente_in_x0 {f : ℝ → ℝ} {x₀ d : ℝ}
    (hd : HasDerivAt f d x₀) (hneg : d < 0) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      (x < x₀ → f x₀ < f x) ∧ (x₀ < x → f x < f x₀) := by
  obtain ⟨δ, hδ, h⟩ := crescente_in_x0 (f := fun x => -f x) (d := -d) hd.neg (by linarith)
  refine ⟨δ, hδ, fun x hdist => ⟨?_, ?_⟩⟩
  · intro hlt; linarith [(h x hdist).1 hlt]
  · intro hgt; linarith [(h x hdist).2 hgt]

/-- Monotonia debole ⇒ `f'(x₀) ≥ 0`: se `f` è monotona crescente su `(a, b)` e derivabile
in `x₀ ∈ (a, b)`, allora `f'(x₀) ≥ 0` (via `permanenza_segno_inverso` di `N15`). -/
theorem deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} {a b x₀ d : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmono : MonotoneOn f (Set.Ioo a b))
    (hd : HasDerivAt f d x₀) : 0 ≤ d := by
  have hslope : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ (Set.Ioi x₀)) (nhds d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun x => by simp [slope_def_field]).mono_left
      (nhdsWithin_mono x₀ fun x hx => ne_of_gt hx)
  have hev : ∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), 0 ≤ (f x - f x₀) / (x - x₀) := by
    filter_upwards [Ioo_mem_nhdsGT hx₀.2] with x hx
    have hfx : f x₀ ≤ f x := hmono hx₀ ⟨lt_trans hx₀.1 hx.1, hx.2⟩ hx.1.le
    exact div_nonneg (by linarith) (by linarith [hx.1])
  exact permanenza_segno_inverso hslope hev

/-- Monotonia debole decrescente ⇒ `f'(x₀) ≤ 0`. -/
theorem deriv_nonpos_of_antitoneOn {f : ℝ → ℝ} {a b x₀ d : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hanti : AntitoneOn f (Set.Ioo a b))
    (hd : HasDerivAt f d x₀) : d ≤ 0 := by
  have hmono : MonotoneOn (fun x => -f x) (Set.Ioo a b) := fun x hx y hy hxy =>
    neg_le_neg (hanti hx hy hxy)
  have h := deriv_nonneg_of_monotoneOn hx₀ hmono hd.neg
  linarith

/-- Lemma ponte usato da Taylor–Peano: se `g` è continua su `[a, b]` e `g'(t) > 0`
per ogni `t ∈ (a, b)`, allora `g a ≤ g b` (dimostrato direttamente da `crescente_in_x0`
e `completezza_sup`). -/
theorem le_of_deriv_pos_on_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < deriv g t ∧ DifferentiableAt ℝ g t) :
    g a ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · -- Per ogni u ∈ (a, b), mostriamo g u ≤ g b tramite completezza_sup su {t ∈ [u, b] | g u ≤ g t}
    have hsub : ∀ u ∈ Set.Ioo a b, g u ≤ g b := by
      intro u hu
      let S : Set ℝ := {t ∈ Set.Icc u b | g u ≤ g t}
      have hne : S.Nonempty := ⟨u, Set.left_mem_Icc.mpr hu.2.le, le_rfl⟩
      have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
      obtain ⟨s, hs⟩ := completezza_sup hne hbdd
      have hs_ge : u ≤ s := hs.1 ⟨Set.left_mem_Icc.mpr hu.2.le, le_rfl⟩
      have hs_le : s ≤ b := hs.2 fun t ht => ht.1.2
      have hgs : g u ≤ g s := by
        by_contra hlt_g
        push Not at hlt_g
        have hopen : ∀ᶠ t in nhdsWithin s (Set.Icc a b), g t < g u :=
          (hcont s ⟨le_trans hu.1.le hs_ge, hs_le⟩).tendsto.eventually (Iio_mem_nhds hlt_g)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
        obtain ⟨δ, hδ, h⟩ := hopen
        have hnot : ¬ (∀ t ∈ S, t ≤ s - δ) := fun hle => by linarith [hs.2 hle]
        push Not at hnot
        obtain ⟨t, htS, ht_gt⟩ := hnot
        have ht_le : t ≤ s := hs.1 htS
        have hdist : dist t s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        linarith [h hdist ⟨le_trans hu.1.le htS.1.1, htS.1.2⟩, htS.2]
      have hs_eq : s = b := by
        by_contra hne_b
        have hs_int : s ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hu.1 hs_ge, lt_of_le_of_ne hs_le hne_b⟩
        obtain ⟨hd_pos, hd_at⟩ := hpos s hs_int
        obtain ⟨δ, hδ, hinc⟩ := crescente_in_x0 hd_at.hasDerivAt hd_pos
        let t := min (s + δ / 2) b
        have ht_gt : s < t := lt_min (by linarith) hs_int.2
        have ht_dist : |t - s| < δ := by
          rw [abs_of_pos (by linarith)]; linarith [min_le_left (s + δ / 2) b]
        have hgt : g s < g t := (hinc t ht_dist).2 ht_gt
        have ht_mem : t ∈ S := ⟨⟨by linarith, min_le_right _ _⟩, by linarith⟩
        linarith [hs.1 ht_mem]
      rwa [← hs_eq]
    -- Passiamo al limite u → a⁺ per continuità di g in a
    have htend : Tendsto g (nhdsWithin a (Set.Ioo a b)) (nhds (g a)) :=
      (hcont a (Set.left_mem_Icc.mpr hlt.le)).tendsto.mono_left
        (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
    have hnb : (nhdsWithin a (Set.Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo hlt.ne]
        exact Set.left_mem_Icc.mpr hlt.le)
    exact le_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with u hu using hsub u hu)

end Analisi1
