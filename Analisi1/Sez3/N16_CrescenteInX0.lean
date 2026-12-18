import Analisi1.Sez3.N15_PermanenzaSegno

/-!
# Nodo 16 · `f'(x₀) > 0 ⇒ crescente in x₀`

Dipende da: `N15_PermanenzaSegno`.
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

/-- Lemma ponte usato da Taylor–Peano: se `g` è continua su `[a, b]` e `g'(t) > 0`
per ogni `t ∈ (a, b)`, allora `g a ≤ g b` (dimostrato direttamente da `crescente_in_x0`). -/
theorem le_of_deriv_pos_on_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < deriv g t ∧ DifferentiableAt ℝ g t) :
    g a ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · let S : Set ℝ := {t ∈ Set.Icc a b | g a ≤ g t}
    have hne : S.Nonempty := ⟨a, Set.left_mem_Icc.mpr hlt.le, le_rfl⟩
    have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    let s := sSup S
    have hs_ge : a ≤ s := le_csSup hbdd ⟨Set.left_mem_Icc.mpr hlt.le, le_rfl⟩
    have hs_le : s ≤ b := csSup_le hne fun t ht => ht.1.2
    have hgs : g a ≤ g s := by
      by_contra hlt_g
      push_neg at hlt_g
      have hopen : ∀ᶠ t in nhdsWithin s (Set.Icc a b), g t < g a :=
        (hcont s ⟨hs_ge, hs_le⟩).tendsto.eventually (Iio_mem_nhds hlt_g)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, h⟩ := hopen
      have hnot : ¬ (∀ t ∈ S, t ≤ s - δ) := by
        intro hle
        linarith [csSup_le hne hle]
      push_neg at hnot
      obtain ⟨t, htS, ht_gt⟩ := hnot
      have ht_le : t ≤ s := le_csSup hbdd htS
      have hdist : dist t s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have : g t < g a := h hdist htS.1
      linarith [htS.2]
    have hs_eq : s = b := by
      by_contra hne_b
      have hs_lt_b : s < b := lt_of_le_of_ne hs_le hne_b
      by_cases hsa : s = a
      · -- s = a: usiamo la continuità? No: per ogni ε ∈ (0, b-a), su [a+ε, b] ...
        -- Scegliamo un punto t₀ ∈ (a, b) e mostriamo g a ≤ g t₀ usando c = sSup?
        -- In realtà se s = a, g(t) < g(a) per ogni t ∈ (a, b].
        -- Sia m = inf o prendiamo il primo punto con g(t) ≤ g(a) non funziona.
        -- Per ogni t ∈ (a, b), per assurdo g t < g a, allora g a - g t > 0:
        -- per continuità a destra in a, esiste r ∈ (a, b) con g r < g a.
        -- Ma prendiamo S_r = {t ∈ [r, b] | g r ≤ g t}: qui a < r!
        exfalso
        have hlt_all : ∀ t ∈ Set.Ioc a b, g t < g a := by
          intro t ht
          by_contra hge
          push_neg at hge
          have hmem : t ∈ S := ⟨⟨ht.1.le, ht.2⟩, hge⟩
          have : t ≤ s := le_csSup hbdd hmem
          linarith [ht.1, hsa]
        -- Fissiamo r = (a + b) / 2 e dimostriamo che g è crescente su [r, b] per lo stesso argomento:
        -- prendiamo invece T = {t ∈ [a, b] | ∀ u ∈ [a, t], g a ≤ g u} — troppo lungo?
        -- Più semplice: g(t) < g(a) per ogni t ∈ (a, b). Sia x₁ = (a + b) / 2.
        -- Dimostriamo il lemma per ogni sottintervallo [c, b] con a < c < b:
        -- se g(t) < g(c) ... no, basta sapere g(c) ≤ g(b) e poi mandare c → a⁺!
        have hsub : ∀ c ∈ Set.Ioo a b, g c ≤ g b := by
          intro c hc
          let Sc : Set ℝ := {t ∈ Set.Icc c b | g c ≤ g t}
          have hc_ne : Sc.Nonempty := ⟨c, Set.left_mem_Icc.mpr hc.2.le, le_rfl⟩
          have hc_bdd : BddAbove Sc := ⟨b, fun t ht => ht.1.2⟩
          let sc := sSup Sc
          have hsc_ge : c ≤ sc := le_csSup hc_bdd ⟨Set.left_mem_Icc.mpr hc.2.le, le_rfl⟩
          have hsc_le : sc ≤ b := csSup_le hc_ne fun t ht => ht.1.2
          have hgsc : g c ≤ g sc := by
            by_contra hlt_c; push_neg at hlt_c
            have ho := (hcont sc ⟨by linarith [hc.1], hsc_le⟩).tendsto.eventually (Iio_mem_nhds hlt_c)
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ho
            obtain ⟨δ, hδ, h⟩ := ho
            have hnot : ¬ (∀ t ∈ Sc, t ≤ sc - δ) := fun hle => by linarith [csSup_le hc_ne hle]
            push_neg at hnot
            obtain ⟨t, htS, ht_gt⟩ := hnot
            have ht_le : t ≤ sc := le_csSup hc_bdd htS
            have hdist : dist t sc < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
            linarith [h hdist ⟨by linarith [hc.1, htS.1.1], htS.1.2⟩, htS.2]
          have hsc_eq : sc = b := by
            by_contra hnb
            have hsc_int : sc ∈ Set.Ioo a b := ⟨by linarith [hc.1], lt_of_le_of_ne hsc_le hnb⟩
            obtain ⟨hd_pos, hd_at⟩ := hpos sc hsc_int
            obtain ⟨δ, hδ, hinc⟩ := crescente_in_x0 hd_at.hasDerivAt hd_pos
            let t := min (sc + δ / 2) b
            have ht_gt : sc < t := lt_min (by linarith) hsc_int.2
            have ht_dist : |t - sc| < δ := by
              rw [abs_of_pos (by linarith)]; linarith [min_le_left (sc + δ / 2) b]
            have hgt : g sc < g t := (hinc t ht_dist).2 ht_gt
            have ht_mem : t ∈ Sc := ⟨⟨by linarith, min_le_right _ _⟩, by linarith⟩
            linarith [le_csSup hc_bdd ht_mem]
          rwa [← hsc_eq]
        -- Allora per ogni c ∈ (a, b), g c ≤ g b; inoltre per ogni c₁ < c₂ in (a, b), g c₁ ≤ g c₂
        have hstep : g ((a + b) / 2) < g b := by
          set c := (a + b) / 2
          have hc : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
          obtain ⟨hd_pos, hd_at⟩ := hpos c hc
          obtain ⟨δ, hδ, hinc⟩ := crescente_in_x0 hd_at.hasDerivAt hd_pos
          set d := min (c + δ / 2) ((c + b) / 2)
          have hd_gt : c < d := lt_min (by linarith) (by linarith [hc.2])
          have hd_lt : d < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [hc.2])
          have hd_dist : |d - c| < δ := by
            rw [abs_of_pos (by linarith)]; linarith [min_le_left (c + δ / 2) ((c + b) / 2)]
          have h1 : g c < g d := (hinc d hd_dist).2 hd_gt
          have h2 : g d ≤ g b := hsub d ⟨by linarith [hc.1], hd_lt⟩
          linarith
        -- Prendendo c → a⁺: g c ≤ g ((a+b)/2) < g b ⇒ g a ≤ g ((a+b)/2) < g b, assurdo!
        have hle_mid : ∀ c ∈ Set.Ioo a ((a + b) / 2), g c ≤ g ((a + b) / 2) := by
          intro c hc
          let Sc : Set ℝ := {t ∈ Set.Icc c ((a + b) / 2) | g c ≤ g t}
          have hc_ne : Sc.Nonempty := ⟨c, Set.left_mem_Icc.mpr hc.2.le, le_rfl⟩
          have hc_bdd : BddAbove Sc := ⟨(a + b) / 2, fun t ht => ht.1.2⟩
          let sc := sSup Sc
          have hsc_ge : c ≤ sc := le_csSup hc_bdd ⟨Set.left_mem_Icc.mpr hc.2.le, le_rfl⟩
          have hsc_le : sc ≤ (a + b) / 2 := csSup_le hc_ne fun t ht => ht.1.2
          have hgsc : g c ≤ g sc := by
            by_contra hlt_c; push_neg at hlt_c
            have ho := (hcont sc ⟨by linarith [hc.1], by linarith⟩).tendsto.eventually (Iio_mem_nhds hlt_c)
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ho
            obtain ⟨δ, hδ, h⟩ := ho
            have hnot : ¬ (∀ t ∈ Sc, t ≤ sc - δ) := fun hle => by linarith [csSup_le hc_ne hle]
            push_neg at hnot
            obtain ⟨t, htS, ht_gt⟩ := hnot
            have ht_le : t ≤ sc := le_csSup hc_bdd htS
            have hdist : dist t sc < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
            linarith [h hdist ⟨by linarith [hc.1, htS.1.1], by linarith [htS.1.2]⟩, htS.2]
          have hsc_eq : sc = (a + b) / 2 := by
            by_contra hnb
            have hsc_int : sc ∈ Set.Ioo a b := ⟨by linarith [hc.1], by linarith [lt_of_le_of_ne hsc_le hnb]⟩
            obtain ⟨hd_pos, hd_at⟩ := hpos sc hsc_int
            obtain ⟨δ, hδ, hinc⟩ := crescente_in_x0 hd_at.hasDerivAt hd_pos
            let t := min (sc + δ / 2) ((a + b) / 2)
            have ht_gt : sc < t := lt_min (by linarith) (lt_of_le_of_ne hsc_le hnb)
            have ht_dist : |t - sc| < δ := by
              rw [abs_of_pos (by linarith)]; linarith [min_le_left (sc + δ / 2) ((a + b) / 2)]
            have hgt : g sc < g t := (hinc t ht_dist).2 ht_gt
            have ht_mem : t ∈ Sc := ⟨⟨by linarith, min_le_right _ _⟩, by linarith⟩
            linarith [le_csSup hc_bdd ht_mem]
          rwa [← hsc_eq]
        have hga_le : g a ≤ g ((a + b) / 2) := by
          have htend : Tendsto g (nhdsWithin a (Set.Ioo a ((a + b) / 2))) (nhds (g a)) :=
            (hcont a (Set.left_mem_Icc.mpr hlt.le)).tendsto.mono_left
              (nhdsWithin_mono a fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩)
          have hnb : (nhdsWithin a (Set.Ioo a ((a + b) / 2))).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by
              rw [closure_Ioo (show a ≠ (a + b) / 2 by linarith)]
              exact Set.left_mem_Icc.mpr (by linarith))
          exact le_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with c hc using hle_mid c hc)
        have hmid_lt : g ((a + b) / 2) < g a := hlt_all ((a + b) / 2) ⟨by linarith, by linarith⟩
        linarith
      · have hs_int : s ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hs_ge (Ne.symm hsa), hs_lt_b⟩
        obtain ⟨hd_pos, hd_at⟩ := hpos s hs_int
        obtain ⟨δ, hδ, hinc⟩ := crescente_in_x0 hd_at.hasDerivAt hd_pos
        let t := min (s + δ / 2) b
        have ht_gt : s < t := lt_min (by linarith) hs_int.2
        have ht_dist : |t - s| < δ := by
          rw [abs_of_pos (by linarith)]; linarith [min_le_left (s + δ / 2) b]
        have hgt : g s < g t := (hinc t ht_dist).2 ht_gt
        have ht_mem : t ∈ S := ⟨⟨by linarith, min_le_right _ _⟩, by linarith⟩
        linarith [le_csSup hbdd ht_mem]
    rwa [← hs_eq]

end Analisi1
