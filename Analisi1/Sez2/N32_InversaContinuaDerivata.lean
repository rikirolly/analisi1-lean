import Analisi1.Sez4.N19_BolzanoValoriIntermedi

/-!
# Nodo 32 · Continuità e derivata della funzione inversa

Dipende da: `N19_BolzanoValoriIntermedi`.
- `continua_iff_immagine_Icc_of_strictMono`: per una funzione strettamente crescente su `[a, b]`,
  la continuità su `[a, b]` equivale a `f '' [a, b] = [f a, f b]`.
- `inversa_continua_su_Icc`: l'inversa `g : [f a, f b] → [a, b]` di una funzione continua e
  strettamente crescente è strettamente crescente e continua su `[f a, f b]`.
- `derivata_inversa`: se `f` è continua e strettamente crescente su `[a, b]`, derivabile in
  `x₀ ∈ (a, b)` con `f'(x₀) ≠ 0`, allora l'inversa `g` è derivabile in `y₀ = f x₀` con
  `g'(y₀) = 1 / f'(x₀)`.
-/

open Filter Topology Set

namespace Analisi1

/-- Caratterizzazione della continuità per funzioni strettamente crescenti su `[a, b]`:
`f` è continua su `[a, b]` se e solo se `f '' [a, b] = [f a, f b]`. -/
theorem continua_iff_immagine_Icc_of_strictMono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : StrictMonoOn f (Icc a b)) :
    ContinuousOn f (Icc a b) ↔ f '' Icc a b = Icc (f a) (f b) := by
  constructor
  · intro hcont
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
             hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩
    · rintro ⟨hy1, hy2⟩
      exact teorema_valori_intermedi hab hcont (Or.inl ⟨hy1, hy2⟩)
  · intro himg x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Costruiamo un intorno [yL, yR] di f x₀ contenuto nell'immagine (o troncato agli estremi)
    have hleft : ∃ δL > 0, ∀ x ∈ Icc a b, x₀ - δL < x → x ≤ x₀ → f x₀ - ε < f x := by
      by_cases hxa : x₀ = a
      · refine ⟨1, zero_lt_one, fun x hx _ hle => ?_⟩
        have : x = x₀ := le_antisymm hle (hxa ▸ hx.1)
        subst this; linarith
      · have hax : a < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hxa)
        let yL : ℝ := max (f a) (f x₀ - ε / 2)
        have hyL_mem : yL ∈ Icc (f a) (f b) :=
          ⟨le_max_left _ _, max_le (hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
            (le_trans (by linarith) (hmono.monotoneOn hx₀ (right_mem_Icc.mpr hab) hx₀.2))⟩
        rw [← himg] at hyL_mem
        obtain ⟨xL, hxL, hfxL⟩ := hyL_mem
        have hxL_lt : xL < x₀ := by
          have hyL_lt : yL < f x₀ := max_lt (hmono (left_mem_Icc.mpr hab) hx₀ hax) (by linarith)
          rcases lt_trichotomy xL x₀ with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmono hx₀ hxL hgt]
        refine ⟨x₀ - xL, by linarith, fun x hx hgt _ => ?_⟩
        have hxL_lt_x : xL < x := by linarith
        have hfx : f xL < f x := hmono hxL hx hxL_lt_x
        have : f x₀ - ε / 2 ≤ yL := le_max_right _ _
        linarith
    have hright : ∃ δR > 0, ∀ x ∈ Icc a b, x₀ ≤ x → x < x₀ + δR → f x < f x₀ + ε := by
      by_cases hxb : x₀ = b
      · refine ⟨1, zero_lt_one, fun x hx hge _ => ?_⟩
        have : x = x₀ := le_antisymm (hxb ▸ hx.2) hge
        subst this; linarith
      · have hxb' : x₀ < b := lt_of_le_of_ne hx₀.2 hxb
        let yR : ℝ := min (f b) (f x₀ + ε / 2)
        have hyR_mem : yR ∈ Icc (f a) (f b) :=
          ⟨le_min (hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
            (le_trans (hmono.monotoneOn (left_mem_Icc.mpr hab) hx₀ hx₀.1) (by linarith)),
           min_le_left _ _⟩
        rw [← himg] at hyR_mem
        obtain ⟨xR, hxR, hfxR⟩ := hyR_mem
        have hx₀_lt : x₀ < xR := by
          have hyR_gt : f x₀ < yR := lt_min (hmono hx₀ (right_mem_Icc.mpr hab) hxb') (by linarith)
          rcases lt_trichotomy x₀ xR with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmono hxR hx₀ hgt]
        refine ⟨xR - x₀, by linarith, fun x hx _ hlt => ?_⟩
        have hx_lt_xR : x < xR := by linarith
        have hfx : f x < f xR := hmono hx hxR hx_lt_xR
        have : yR ≤ f x₀ + ε / 2 := min_le_right _ _
        linarith
    obtain ⟨δL, hδL, hL⟩ := hleft
    obtain ⟨δR, hδR, hR⟩ := hright
    refine ⟨min δL δR, lt_min hδL hδR, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [abs_lt]
    have h1 : |x - x₀| < δL := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |x - x₀| < δR := lt_of_lt_of_le hdist (min_le_right _ _)
    rcases le_total x x₀ with hle | hge
    · have hfx1 := hL x hx (by linarith [(abs_lt.mp h1).1]) hle
      have hfx2 : f x ≤ f x₀ := hmono.monotoneOn hx hx₀ hle
      constructor <;> linarith
    · have hfx1 : f x₀ ≤ f x := hmono.monotoneOn hx₀ hx hge
      have hfx2 := hR x hx hge (by linarith [(abs_lt.mp h2).2])
      constructor <;> linarith

/-- Teorema di continuità della funzione inversa:
se `f` è continua e strettamente crescente su `[a, b]` e `g` è la sua inversa su `[f a, f b]`,
allora `g` è strettamente crescente e continua su `[f a, f b]`. -/
theorem inversa_continua_su_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hmono : StrictMonoOn f (Icc a b))
    (hg_maps : MapsTo g (Icc (f a) (f b)) (Icc a b))
    (hfg : ∀ y ∈ Icc (f a) (f b), f (g y) = y)
    (hgf : ∀ x ∈ Icc a b, g (f x) = x) :
    StrictMonoOn g (Icc (f a) (f b)) ∧ ContinuousOn g (Icc (f a) (f b)) := by
  have hg_mono : StrictMonoOn g (Icc (f a) (f b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rcases lt_trichotomy (g y₁) (g y₂) with h | heq | hgt
    · exact h
    · have : y₁ = y₂ := by rw [← hfg y₁ hy₁, ← hfg y₂ hy₂, heq]
      linarith
    · have : y₂ < y₁ := by
        rw [← hfg y₂ hy₂, ← hfg y₁ hy₁]
        exact hmono (hg_maps hy₂) (hg_maps hy₁) hgt
      linarith
  have hga : g (f a) = a := hgf a (left_mem_Icc.mpr hab)
  have hgb : g (f b) = b := hgf b (right_mem_Icc.mpr hab)
  have hfab : f a ≤ f b := hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hg_img : g '' Icc (f a) (f b) = Icc (g (f a)) (g (f b)) := by
    rw [hga, hgb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hg_maps hy
    · intro hx
      have hfx_mem : f x ∈ Icc (f a) (f b) :=
        ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
         hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩
      exact ⟨f x, hfx_mem, hgf x hx⟩
  have _ := (continua_iff_immagine_Icc_of_strictMono hab hmono).mp hcont
  exact ⟨hg_mono, (continua_iff_immagine_Icc_of_strictMono hfab hg_mono).mpr hg_img⟩

/-- Esistenza e continuità dell'inversa su `[f a, f b]`:
se `f` è continua e strettamente crescente su `[a, b]`, allora esiste una funzione inversa
`g : ℝ → ℝ` strettamente crescente e continua su `[f a, f b]`. -/
theorem esiste_inversa_continua_su_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hmono : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ,
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧
      (∀ y ∈ Icc (f a) (f b), f (g y) = y) ∧
      (∀ x ∈ Icc a b, g (f x) = x) ∧
      StrictMonoOn g (Icc (f a) (f b)) ∧
      ContinuousOn g (Icc (f a) (f b)) := by
  classical
  have hsurj : ∀ y ∈ Icc (f a) (f b), ∃ x ∈ Icc a b, f x = y := fun y hy =>
    teorema_valori_intermedi hab hcont (Or.inl hy)
  let g : ℝ → ℝ := fun y => if hy : y ∈ Icc (f a) (f b) then Classical.choose (hsurj y hy) else a
  have hg_maps : MapsTo g (Icc (f a) (f b)) (Icc a b) := fun y hy => by
    simp only [g, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj y hy)).1
  have hfg : ∀ y ∈ Icc (f a) (f b), f (g y) = y := fun y hy => by
    simp only [g, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hsurj y hy)).2
  have hgf : ∀ x ∈ Icc a b, g (f x) = x := fun x hx => by
    have hfx : f x ∈ Icc (f a) (f b) :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
       hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩
    have heq : f (g (f x)) = f x := hfg (f x) hfx
    exact hmono.injOn (hg_maps hfx) hx heq
  obtain ⟨hg_mono, hg_cont⟩ := inversa_continua_su_Icc hab hcont hmono hg_maps hfg hgf
  exact ⟨g, hg_maps, hfg, hgf, hg_mono, hg_cont⟩

/-- Teorema di derivazione della funzione inversa:
se `f` è continua e strettamente crescente su `[a, b]`, derivabile in `x₀ ∈ (a, b)` con
`f'(x₀) = d ≠ 0`, e `g` è la sua inversa su `[f a, f b]`, allora `g` è derivabile in `f x₀`
con derivata `1 / d`. -/
theorem derivata_inversa {f g : ℝ → ℝ} {a b x₀ d : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hmono : StrictMonoOn f (Icc a b))
    (hg_maps : MapsTo g (Icc (f a) (f b)) (Icc a b))
    (hfg : ∀ y ∈ Icc (f a) (f b), f (g y) = y)
    (hgf : ∀ x ∈ Icc a b, g (f x) = x)
    (hx₀ : x₀ ∈ Ioo a b)
    (hd : HasDerivAt f d x₀) (hd_ne : d ≠ 0) :
    HasDerivAt g d⁻¹ (f x₀) := by
  have hab : a ≤ b := le_trans hx₀.1.le hx₀.2.le
  obtain ⟨_, hg_cont⟩ := inversa_continua_su_Icc hab hcont hmono hg_maps hfg hgf
  have hfx₀_int : f x₀ ∈ Ioo (f a) (f b) :=
    ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx₀) hx₀.1,
     hmono (Ioo_subset_Icc_self hx₀) (right_mem_Icc.mpr hab) hx₀.2⟩
  have hg_ca : ContinuousAt g (f x₀) := hg_cont.continuousAt (Icc_mem_nhds hfx₀_int.1 hfx₀_int.2)
  have hgx₀ : g (f x₀) = x₀ := hgf x₀ (Ioo_subset_Icc_self hx₀)
  have hslope_f : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x => by simp [slope_def_field]
  have hslope_f_inv : Tendsto (fun x => ((f x - f x₀) / (x - x₀))⁻¹) (nhdsWithin x₀ {x₀}ᶜ) (nhds d⁻¹) :=
    hslope_f.inv₀ hd_ne
  have hg_tend : Tendsto g (nhdsWithin (f x₀) {f x₀}ᶜ) (nhdsWithin x₀ {x₀}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto g (nhdsWithin (f x₀) {f x₀}ᶜ) (nhds (g (f x₀))) :=
        hg_ca.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hgx₀] at h1
    · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hfx₀_int.1 hfx₀_int.2), self_mem_nhdsWithin] with y hy hne
      intro heq
      apply hne
      have : f (g y) = f x₀ := congrArg f heq
      rwa [hfg y hy] at this
  have hcomp := hslope_f_inv.comp hg_tend
  rw [hasDerivAt_iff_tendsto_slope]
  refine hcomp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hfx₀_int.1 hfx₀_int.2), self_mem_nhdsWithin] with y hy hne
  have hg_ne : g y ≠ x₀ := by
    intro heq; apply hne
    have : f (g y) = f x₀ := congrArg f heq
    rwa [hfg y hy] at this
  simp only [Function.comp_apply, slope_def_field, hgx₀, hfg y hy, inv_div]

end Analisi1
