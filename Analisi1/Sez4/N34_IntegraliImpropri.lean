import Analisi1.Sez1.N05_MonotonaRegolare
import Analisi1.Sez1.N31_CriterioCauchy
import Analisi1.Sez4.N22_TorricelliBarrow

/-!
# Nodo 34 · Integrali impropri: Cauchy, confronto, assoluta ⇒ semplice e campioni

Dipende da: `N05_MonotonaRegolare` (`monotona_limitata_converge_sup`),
`N31_CriterioCauchy` (`criterio_cauchy_converge`) e
`N22_TorricelliBarrow` (`teorema_torricelli_barrow`).
- `criterio_cauchy_improprio`: caratterizzazione di Cauchy per la convergenza di `∫_a^{+∞} f`.
- `criterio_confronto_improprio`: per `0 ≤ f ≤ g`, la convergenza di `∫ g` implica quella di `∫ f`.
- `convergenza_assoluta_imp_semplice`: se `∫_a^{+∞} |f|` converge allora `∫_a^{+∞} f` converge.
- `confronto_asintotico_improprio`: se `f/g → L > 0` allora `∫ f` e `∫ g` hanno lo stesso carattere.
- `campione_infinito`: convergenza di `∫_1^{+∞} x^{-α} dx` per `α > 1` e divergenza per `α ≤ 1`.
- `campione_estremo_finito`: convergenza di `∫_a^b (b - x)^{-α} dx` per `α < 1` e divergenza per `α ≥ 1`.
-/

open Filter Topology Set MeasureTheory intervalIntegral

namespace Analisi1

/-- Convergenza dell'integrale improprio su `[a, +∞)` al valore `L`. -/
def IntegrabileImproprioAtTop (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  Tendsto (fun b => ∫ x in a..b, f x) atTop (nhds L)

/-- Convergenza dell'integrale improprio vicino all'estremo destro `b` (`a < b`) al valore `L`. -/
def IntegrabileImproprioDestra (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  Tendsto (fun t => ∫ x in a..t, f x) (nhdsWithin b (Iio b)) (nhds L)

/-- Criterio di Cauchy per integrali impropri su `[a, +∞)`:
`∫_a^{+∞} f` converge a un limite finito se e solo se `|∫_u^v f|` diventa arbitrariamente piccolo
per `u, v` sufficientemente grandi. -/
theorem criterio_cauchy_improprio {f : ℝ → ℝ} {a : ℝ}
    (hint : ∀ b ≥ a, IntervalIntegrable f volume a b) :
    (∃ L : ℝ, IntegrabileImproprioAtTop f a L) ↔
      ∀ ε > 0, ∃ M ≥ a, ∀ u v : ℝ, M ≤ u → u ≤ v → |∫ x in u..v, f x| < ε := by
  have hsub : ∀ u v : ℝ, a ≤ u → u ≤ v →
      ∫ x in u..v, f x = (∫ x in a..v, f x) - (∫ x in a..u, f x) := by
    intro u v hau huv
    have huv_int : IntervalIntegrable f volume u v :=
      (hint v (le_trans hau huv)).mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le (le_trans hau huv)]
        exact Icc_subset_Icc_left hau)
    have hadd := integral_add_adjacent_intervals (hint u hau) huv_int
    linarith
  constructor
  · rintro ⟨L, hL⟩ ε hε
    unfold IntegrabileImproprioAtTop at hL
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨M₀, hM₀⟩ := hL (ε / 2) (by linarith)
    refine ⟨max a M₀, le_max_left _ _, fun u v hu huv => ?_⟩
    have hau : a ≤ u := le_trans (le_max_left _ _) hu
    have h1 : |(∫ x in a..u, f x) - L| < ε / 2 := by
      simpa [Real.dist_eq] using hM₀ u (le_trans (le_max_right _ _) hu)
    have h2 : |(∫ x in a..v, f x) - L| < ε / 2 := by
      simpa [Real.dist_eq] using hM₀ v (le_trans (le_max_right _ _) (le_trans hu huv))
    rw [hsub u v hau huv]
    calc |(∫ x in a..v, f x) - (∫ x in a..u, f x)|
        = |((∫ x in a..v, f x) - L) - ((∫ x in a..u, f x) - L)| := by ring_nf
      _ ≤ |(∫ x in a..v, f x) - L| + |(∫ x in a..u, f x) - L| := abs_sub _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · intro hcauchy
    let seq : ℕ → ℝ := fun n => ∫ x in a..(a + (n : ℝ)), f x
    have hseq_c : IsCauchySeq seq := by
      intro ε hε
      obtain ⟨M, hMa, hM⟩ := hcauchy ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (M - a)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hm_ge : M ≤ a + (m : ℝ) := by
        have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      have hn_ge : M ≤ a + (n : ℝ) := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
      · have hle : a + (m : ℝ) ≤ a + (n : ℝ) := by linarith
        have := hM (a + (m : ℝ)) (a + (n : ℝ)) hm_ge hle
        rw [hsub (a + (m : ℝ)) (a + (n : ℝ)) (le_trans hMa hm_ge) hle] at this
        simpa [seq, abs_sub_comm] using this
      · have hle : a + (n : ℝ) ≤ a + (m : ℝ) := by linarith
        have := hM (a + (n : ℝ)) (a + (m : ℝ)) hn_ge hle
        rw [hsub (a + (n : ℝ)) (a + (m : ℝ)) (le_trans hMa hn_ge) hle] at this
        simpa [seq] using this
    obtain ⟨L, hL⟩ := criterio_cauchy_converge hseq_c
    refine ⟨L, ?_⟩
    unfold IntegrabileImproprioAtTop
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨M, hMa, hM⟩ := hcauchy (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M - a)
    let N : ℕ := max N₁ N₂
    have hN_geM : M ≤ a + (N : ℝ) := by
      have : (N₂ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hN_lim : |seq N - L| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
    refine ⟨a + (N : ℝ), fun b hb => ?_⟩
    have htail : |(∫ x in a..b, f x) - seq N| < ε / 2 := by
      have := hM (a + (N : ℝ)) b hN_geM hb
      rwa [hsub (a + (N : ℝ)) b (le_trans hMa hN_geM) hb] at this
    rw [Real.dist_eq]
    calc |(∫ x in a..b, f x) - L|
        = |((∫ x in a..b, f x) - seq N) + (seq N - L)| := by ring_nf
      _ ≤ |(∫ x in a..b, f x) - seq N| + |seq N - L| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

/-- Criterio del confronto per integrali impropri:
se `0 ≤ f(x) ≤ g(x)` per `x ≥ a` e `∫_a^{+∞} g` converge, allora converge anche `∫_a^{+∞} f`
(dimostrato via `monotona_limitata_converge_sup` di `N05`). -/
theorem criterio_confronto_improprio {f g : ℝ → ℝ} {a Lg : ℝ}
    (hf_int : ∀ b ≥ a, IntervalIntegrable f volume a b)
    (hg_int : ∀ b ≥ a, IntervalIntegrable g volume a b)
    (hf_nn : ∀ x ≥ a, 0 ≤ f x)
    (hfg : ∀ x ≥ a, f x ≤ g x)
    (hg_conv : IntegrabileImproprioAtTop g a Lg) :
    ∃ Lf : ℝ, Lf ≤ Lg ∧ IntegrabileImproprioAtTop f a Lf := by
  have hmono_F : ∀ u v : ℝ, a ≤ u → u ≤ v → (∫ x in a..u, f x) ≤ ∫ x in a..v, f x := by
    intro u v hau huv
    have huv_int : IntervalIntegrable f volume u v :=
      (hf_int v (le_trans hau huv)).mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le (le_trans hau huv)]
        exact Icc_subset_Icc_left hau)
    have hadd := integral_add_adjacent_intervals (hf_int u hau) huv_int
    have hnn : 0 ≤ ∫ x in u..v, f x :=
      integral_nonneg huv fun x hx => hf_nn x (le_trans hau hx.1)
    linarith
  have hmono_G : ∀ u v : ℝ, a ≤ u → u ≤ v → (∫ x in a..u, g x) ≤ ∫ x in a..v, g x := by
    intro u v hau huv
    have huv_int : IntervalIntegrable g volume u v :=
      (hg_int v (le_trans hau huv)).mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le (le_trans hau huv)]
        exact Icc_subset_Icc_left hau)
    have hadd := integral_add_adjacent_intervals (hg_int u hau) huv_int
    have hnn : 0 ≤ ∫ x in u..v, g x :=
      integral_nonneg huv fun x hx => le_trans (hf_nn x (le_trans hau hx.1)) (hfg x (le_trans hau hx.1))
    linarith
  have hle_Lg : ∀ b ≥ a, (∫ x in a..b, f x) ≤ Lg := by
    intro b hb
    have hfg_int : (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
      integral_mono_on hb (hf_int b hb) (hg_int b hb) fun x hx => hfg x hx.1
    have hg_le_Lg : (∫ x in a..b, g x) ≤ Lg :=
      ge_of_tendsto hg_conv (by filter_upwards [eventually_ge_atTop b] with t ht; exact hmono_G b t hb ht)
    exact le_trans hfg_int hg_le_Lg
  let seq : ℕ → ℝ := fun n => ∫ x in a..(a + (n : ℝ)), f x
  have hge_a : ∀ n : ℕ, a ≤ a + (n : ℝ) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_mono : Monotone seq := fun m n hmn =>
    hmono_F (a + (m : ℝ)) (a + (n : ℝ)) (hge_a m) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have hseq_bdd : BddAbove (Set.range seq) :=
    ⟨Lg, by rintro _ ⟨n, rfl⟩; exact hle_Lg (a + (n : ℝ)) (hge_a n)⟩
  obtain ⟨Lf, hLf_lub, hLf_tend⟩ := monotona_limitata_converge_sup hseq_mono hseq_bdd
  have hLf_le : Lf ≤ Lg := hLf_lub.2 (by rintro _ ⟨n, rfl⟩; exact hle_Lg (a + (n : ℝ)) (hge_a n))
  refine ⟨Lf, hLf_le, ?_⟩
  unfold IntegrabileImproprioAtTop
  rw [Metric.tendsto_atTop] at hLf_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hLf_tend ε hε
  refine ⟨a + (N : ℝ), fun b hb => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (b - a)
  have hb_lt : b ≤ a + (K : ℝ) := by linarith
  have hlow : seq N ≤ ∫ x in a..b, f x := hmono_F (a + (N : ℝ)) b (hge_a N) hb
  have hup : (∫ x in a..b, f x) ≤ Lf :=
    le_trans (hmono_F b (a + (K : ℝ)) (le_trans (hge_a N) hb) hb_lt) (hLf_lub.1 ⟨K, rfl⟩)
  have hN_dist : |seq N - Lf| < ε := by simpa [Real.dist_eq] using hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hN_dist).1]

/-- Convergenza assoluta implica convergenza semplice per integrali impropri
(via `criterio_cauchy_improprio`). -/
theorem convergenza_assoluta_imp_semplice {f : ℝ → ℝ} {a Labs : ℝ}
    (hf_int : ∀ b ≥ a, IntervalIntegrable f volume a b)
    (habs_conv : IntegrabileImproprioAtTop (fun x => |f x|) a Labs) :
    ∃ L : ℝ, IntegrabileImproprioAtTop f a L := by
  have habs_int : ∀ b ≥ a, IntervalIntegrable (fun x => |f x|) volume a b :=
    fun b hb => (hf_int b hb).abs
  have hc_abs := (criterio_cauchy_improprio habs_int).mp ⟨Labs, habs_conv⟩
  refine (criterio_cauchy_improprio hf_int).mpr fun ε hε => ?_
  obtain ⟨M, hMa, hM⟩ := hc_abs ε hε
  refine ⟨M, hMa, fun u v hu huv => ?_⟩
  have h1 : |∫ x in u..v, f x| ≤ ∫ x in u..v, |f x| :=
    intervalIntegral.abs_integral_le_integral_abs huv
  have h2 : |(∫ x in u..v, |f x|)| < ε := hM u v hu huv
  have hnn : 0 ≤ ∫ x in u..v, |f x| := integral_nonneg huv fun x _ => abs_nonneg _
  rw [abs_of_nonneg hnn] at h2
  linarith

/-- Criterio del confronto asintotico per integrali impropri:
se `f(x) ≥ 0`, `g(x) > 0` per `x ≥ a` e `f(x)/g(x) → L > 0` per `x → +∞`,
allora `∫_a^{+∞} f` converge se e solo se `∫_a^{+∞} g` converge. -/
theorem confronto_asintotico_improprio {f g : ℝ → ℝ} {a L : ℝ}
    (hf_int : ∀ b ≥ a, IntervalIntegrable f volume a b)
    (hg_int : ∀ b ≥ a, IntervalIntegrable g volume a b)
    (hf_nn : ∀ x ≥ a, 0 ≤ f x)
    (hg_pos : ∀ x ≥ a, 0 < g x)
    (hL : 0 < L)
    (hlim : Tendsto (fun x => f x / g x) atTop (nhds L)) :
    (∃ Lf : ℝ, IntegrabileImproprioAtTop f a Lf) ↔
      (∃ Lg : ℝ, IntegrabileImproprioAtTop g a Lg) := by
  have hband : ∀ᶠ x in atTop, L / 2 ≤ f x / g x ∧ f x / g x ≤ 3 * L / 2 := by
    have := hlim.eventually (Metric.ball_mem_nhds L (show 0 < L / 2 by linarith))
    filter_upwards [this] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    constructor <;> linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hband
  let c : ℝ := max a M₀
  have hac : a ≤ c := le_max_left _ _
  -- Riduzione all'integrale sulla coda [c, +∞)
  have htail_iff : ∀ (h : ℝ → ℝ), (∀ b ≥ a, IntervalIntegrable h volume a b) →
      ((∃ Lh, IntegrabileImproprioAtTop h a Lh) ↔ (∃ Lh', IntegrabileImproprioAtTop h c Lh')) := by
    intro h hh_int
    have hsplit : ∀ b ≥ c, (∫ x in a..b, h x) = (∫ x in a..c, h x) + (∫ x in c..b, h x) := by
      intro b hb
      have hcb : IntervalIntegrable h volume c b :=
        (hh_int b (le_trans hac hb)).mono_set (by
          rw [uIcc_of_le hb, uIcc_of_le (le_trans hac hb)]
          exact Icc_subset_Icc_left hac)
      exact (integral_add_adjacent_intervals (hh_int c hac) hcb).symm
    constructor
    · rintro ⟨Lh, hLh⟩
      refine ⟨Lh - ∫ x in a..c, h x, ?_⟩
      have h1 : Tendsto (fun b => (∫ x in a..b, h x) - ∫ x in a..c, h x) atTop
          (nhds (Lh - ∫ x in a..c, h x)) := hLh.sub tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop c] with b hb
      rw [hsplit b hb]; ring
    · rintro ⟨Lh', hLh'⟩
      refine ⟨(∫ x in a..c, h x) + Lh', ?_⟩
      have h1 : Tendsto (fun b => (∫ x in a..c, h x) + ∫ x in c..b, h x) atTop
          (nhds ((∫ x in a..c, h x) + Lh')) := tendsto_const_nhds.add hLh'
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop c] with b hb
      exact (hsplit b hb).symm
  have hf_int_c : ∀ b ≥ c, IntervalIntegrable f volume c b := fun b hb =>
    (hf_int b (le_trans hac hb)).mono_set (by
      rw [uIcc_of_le hb, uIcc_of_le (le_trans hac hb)]; exact Icc_subset_Icc_left hac)
  have hg_int_c : ∀ b ≥ c, IntervalIntegrable g volume c b := fun b hb =>
    (hg_int b (le_trans hac hb)).mono_set (by
      rw [uIcc_of_le hb, uIcc_of_le (le_trans hac hb)]; exact Icc_subset_Icc_left hac)
  rw [htail_iff f hf_int, htail_iff g hg_int]
  constructor
  · rintro ⟨Lf, hLf⟩
    have hg_le : ∀ x ≥ c, g x ≤ (2 / L) * f x := by
      intro x hx
      have hxM : M₀ ≤ x := le_trans (le_max_right _ _) hx
      have hgp : 0 < g x := hg_pos x (le_trans hac hx)
      have h1 : L / 2 ≤ f x / g x := (hM₀ x hxM).1
      have h2 : (L / 2) * g x ≤ f x := (le_div_iff₀ hgp).mp h1
      have hL_ne : L ≠ 0 := hL.ne'
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / L by positivity)
      have hsimpl : (2 / L) * ((L / 2) * g x) = g x := by field_simp
      linarith
    have hscaled : IntegrabileImproprioAtTop (fun x => (2 / L) * f x) c ((2 / L) * Lf) := by
      have h1 := hLf.const_mul (2 / L)
      refine h1.congr fun b => ?_
      exact (intervalIntegral.integral_const_mul (2 / L) f).symm
    obtain ⟨Lg, _, hLg⟩ := criterio_confronto_improprio hg_int_c
      (fun b hb => (hf_int_c b hb).const_mul (2 / L))
      (fun x hx => (hg_pos x (le_trans hac hx)).le) hg_le hscaled
    exact ⟨Lg, hLg⟩
  · rintro ⟨Lg, hLg⟩
    have hf_le : ∀ x ≥ c, f x ≤ (3 * L / 2) * g x := by
      intro x hx
      have hxM : M₀ ≤ x := le_trans (le_max_right _ _) hx
      have hgp : 0 < g x := hg_pos x (le_trans hac hx)
      exact (div_le_iff₀ hgp).mp (hM₀ x hxM).2
    have hscaled : IntegrabileImproprioAtTop (fun x => (3 * L / 2) * g x) c ((3 * L / 2) * Lg) := by
      have h1 := hLg.const_mul (3 * L / 2)
      refine h1.congr fun b => ?_
      exact (intervalIntegral.integral_const_mul (3 * L / 2) g).symm
    obtain ⟨Lf, _, hLf⟩ := criterio_confronto_improprio hf_int_c
      (fun b hb => (hg_int_c b hb).const_mul (3 * L / 2))
      (fun x hx => hf_nn x (le_trans hac hx)) hf_le hscaled
    exact ⟨Lf, hLf⟩

/-- Integrale campione all'infinito: per `α > 1`, `∫_1^{+∞} x^{-α} dx = 1 / (α - 1)`
(calcolato tramite `teorema_torricelli_barrow`). -/
theorem campione_infinito_converge {α : ℝ} (hα : 1 < α) :
    IntegrabileImproprioAtTop (fun x : ℝ => x ^ (-α)) 1 (1 / (α - 1)) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have heval : ∀ b ≥ (1 : ℝ), ∫ x in (1 : ℝ)..b, x ^ (-α) = (1 - b ^ (1 - α)) / (α - 1) := by
    intro b hb
    let G : ℝ → ℝ := fun x => x ^ (1 - α) / (1 - α)
    have hf_cont : ContinuousOn (fun x : ℝ => x ^ (-α)) (Icc 1 b) := fun x hx =>
      (Real.continuousAt_rpow_const x (-α) (Or.inl (by linarith [hx.1]))).continuousWithinAt
    have hG_cont : ContinuousOn G (Icc 1 b) := fun x hx =>
      ((Real.continuousAt_rpow_const x (1 - α) (Or.inl (by linarith [hx.1]))).div_const _).continuousWithinAt
    have hG_d : ∀ x ∈ Ioo 1 b, HasDerivAt G (x ^ (-α)) x := by
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      have hd : HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ ((1 - α) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      refine (hd.div_const (1 - α)).congr_deriv ?_
      rw [show (1 - α) - 1 = -α by ring]
      field_simp
    have htb := teorema_torricelli_barrow hb hf_cont hG_cont hG_d
    rw [htb]
    simp only [G, Real.one_rpow]
    have hα1 : α - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hpow_zero : Tendsto (fun b : ℝ => b ^ (1 - α)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (show 0 < -(1 - α) by linarith) |>.congr (fun b => by congr 1; ring)
  have hlim : Tendsto (fun b : ℝ => (1 - b ^ (1 - α)) / (α - 1)) atTop (nhds (1 / (α - 1))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).div_const (α - 1)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  exact (heval b hb).symm

/-- Integrale campione all'infinito: per `α ≤ 1`, `∫_1^b x^{-α} dx → +∞` per `b → +∞`. -/
theorem campione_infinito_diverge {α : ℝ} (hα : α ≤ 1) :
    Tendsto (fun b => ∫ x in (1 : ℝ)..b, x ^ (-α)) atTop atTop := by
  -- Confronto con 1 / x (la cui primitiva è log x → +∞)
  have hge : ∀ b ≥ (1 : ℝ), Real.log b ≤ ∫ x in (1 : ℝ)..b, x ^ (-α) := by
    intro b hb
    have hlog : ∫ x in (1 : ℝ)..b, x⁻¹ = Real.log b := by
      have hf_cont : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 b) := fun x hx =>
        (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
      have hG_cont : ContinuousOn Real.log (Icc 1 b) := fun x hx =>
        (Real.continuousAt_log (by linarith [hx.1])).continuousWithinAt
      have hG_d : ∀ x ∈ Ioo 1 b, HasDerivAt Real.log x⁻¹ x := fun x hx =>
        Real.hasDerivAt_log (by linarith [hx.1])
      simpa using teorema_torricelli_barrow hb hf_cont hG_cont hG_d
    rw [← hlog]
    have hi1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
      have hcont1 : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 b) :=
        ContinuousOn.inv₀ continuousOn_id fun x hx => by dsimp; linarith [hx.1]
      exact hcont1.integrableOn_Icc
    have hi2 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume 1 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
      have hcont2 : ContinuousOn (fun x : ℝ => x ^ (-α)) (Icc 1 b) := fun x hx =>
        (Real.continuousAt_rpow_const x (-α) (Or.inl (by linarith [hx.1]))).continuousWithinAt
      exact hcont2.integrableOn_Icc
    refine integral_mono_on hb hi1 hi2 fun x hx => ?_
    rw [← Real.rpow_neg_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx.1 (by linarith)
  exact tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb using hge b hb)
    Real.tendsto_log_atTop

/-- Integrale campione vicino a un estremo finito `b`:
per `a < b` e `α < 1`, `∫_a^b (b - x)^{-α} dx = (b - a)^{1 - α} / (1 - α)`. -/
theorem campione_estremo_finito_converge {a b α : ℝ} (hab : a < b) (hα : α < 1) :
    IntegrabileImproprioDestra (fun x : ℝ => (b - x) ^ (-α)) a b ((b - a) ^ (1 - α) / (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  have heval : ∀ t ∈ Ico a b,
      ∫ x in a..t, (b - x) ^ (-α) = ((b - a) ^ (1 - α) - (b - t) ^ (1 - α)) / (1 - α) := by
    intro t ht
    let G : ℝ → ℝ := fun x => -((b - x) ^ (1 - α)) / (1 - α)
    have hf_cont : ContinuousOn (fun x : ℝ => (b - x) ^ (-α)) (Icc a t) := fun x hx => by
      have hpos : 0 < b - x := by linarith [hx.2, ht.2]
      exact ((Real.continuousAt_rpow_const (b - x) (-α) (Or.inl hpos.ne')).comp
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    have hG_cont : ContinuousOn G (Icc a t) := fun x hx => by
      have hpos : 0 < b - x := by linarith [hx.2, ht.2]
      exact ((((Real.continuousAt_rpow_const (b - x) (1 - α) (Or.inl hpos.ne')).comp
        (continuousAt_const.sub continuousAt_id)).neg).div_const _).continuousWithinAt
    have hG_d : ∀ x ∈ Ioo a t, HasDerivAt G ((b - x) ^ (-α)) x := by
      intro x hx
      have hpos : 0 < b - x := by linarith [hx.2, ht.2]
      have hsub : HasDerivAt (fun s : ℝ => b - s) (-1) x :=
        ((hasDerivAt_const x b).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hrp : HasDerivAt (fun s : ℝ => s ^ (1 - α)) ((1 - α) * (b - x) ^ ((1 - α) - 1)) (b - x) :=
        Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
      have hcomp := hrp.comp x hsub
      refine (hcomp.neg.div_const (1 - α)).congr_deriv ?_
      rw [show (1 - α) - 1 = -α by ring]
      field_simp
    have htb := teorema_torricelli_barrow ht.1 hf_cont hG_cont hG_d
    rw [htb]
    simp only [G]
    ring
  have hpow0 : Tendsto (fun t : ℝ => (b - t) ^ (1 - α)) (nhdsWithin b (Iio b)) (nhds 0) := by
    have hsub : Tendsto (fun t : ℝ => b - t) (nhdsWithin b (Iio b)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => b - t) (nhds b) (nhds (b - b)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hcont0 : ContinuousAt (fun u : ℝ => u ^ (1 - α)) 0 :=
      Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1α.le)
    have hcomp : Tendsto (fun t : ℝ => (b - t) ^ (1 - α)) (nhdsWithin b (Iio b))
        (nhds ((0 : ℝ) ^ (1 - α))) := hcont0.tendsto.comp hsub
    simpa [Real.zero_rpow h1α.ne'] using hcomp
  have hlim : Tendsto (fun t : ℝ => ((b - a) ^ (1 - α) - (b - t) ^ (1 - α)) / (1 - α))
      (nhdsWithin b (Iio b)) (nhds ((b - a) ^ (1 - α) / (1 - α))) := by
    simpa using (tendsto_const_nhds.sub hpow0).div_const (1 - α)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact (heval t ⟨ht.1.le, ht.2⟩).symm

/-- Integrale campione vicino a un estremo finito `b`:
per `a < b` e `α ≥ 1`, `∫_a^t (b - x)^{-α} dx → +∞` per `t → b⁻`. -/
theorem campione_estremo_finito_diverge {a b α : ℝ} (hab : a < b) (hα : 1 ≤ α) :
    Tendsto (fun t => ∫ x in a..t, (b - x) ^ (-α)) (nhdsWithin b (Iio b)) atTop := by
  -- Sia c = max a (b - 1): su [c, t] ⊂ [b - 1, b) si ha 0 < b - x ≤ 1, quindi (b - x)^{-α} ≥ (b - x)^{-1}
  set c : ℝ := max a (b - 1)
  have hcb : c < b := max_lt hab (by linarith)
  have hac : a ≤ c := le_max_left _ _
  have hge : ∀ t ∈ Ico c b,
      (∫ x in a..c, (b - x) ^ (-α)) + (Real.log (b - c) - Real.log (b - t)) ≤
        ∫ x in a..t, (b - x) ^ (-α) := by
    intro t ht
    have hlog : ∫ x in c..t, (b - x)⁻¹ = Real.log (b - c) - Real.log (b - t) := by
      let G : ℝ → ℝ := fun x => -Real.log (b - x)
      have hf_cont : ContinuousOn (fun x : ℝ => (b - x)⁻¹) (Icc c t) := fun x hx =>
        ((continuousAt_inv₀ (by dsimp; linarith [hx.2, ht.2])).comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      have hG_cont : ContinuousOn G (Icc c t) := fun x hx =>
        (((Real.continuousAt_log (by dsimp; linarith [hx.2, ht.2])).comp
          (continuousAt_const.sub continuousAt_id)).neg).continuousWithinAt
      have hG_d : ∀ x ∈ Ioo c t, HasDerivAt G ((b - x)⁻¹) x := by
        intro x hx
        have hpos : 0 < b - x := by linarith [hx.2, ht.2]
        have hsub : HasDerivAt (fun s : ℝ => b - s) (-1) x :=
          ((hasDerivAt_const x b).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have hcomp := (Real.hasDerivAt_log hpos.ne').comp x hsub
        refine hcomp.neg.congr_deriv ?_
        ring
      have htb := teorema_torricelli_barrow ht.1 hf_cont hG_cont hG_d
      rw [htb]; simp only [G]; ring
    have hi_ac : IntervalIntegrable (fun x : ℝ => (b - x) ^ (-α)) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hac]
      have hcont : ContinuousOn (fun x : ℝ => (b - x) ^ (-α)) (Icc a c) := fun x hx =>
        ((Real.continuousAt_rpow_const (b - x) (-α) (Or.inl (by linarith [hx.2, hcb]))).comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      exact hcont.integrableOn_Icc
    have hi_ct : IntervalIntegrable (fun x : ℝ => (b - x) ^ (-α)) volume c t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have hcont : ContinuousOn (fun x : ℝ => (b - x) ^ (-α)) (Icc c t) := fun x hx =>
        ((Real.continuousAt_rpow_const (b - x) (-α) (Or.inl (by linarith [hx.2, ht.2]))).comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      exact hcont.integrableOn_Icc
    have hi_inv : IntervalIntegrable (fun x : ℝ => (b - x)⁻¹) volume c t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have hcont : ContinuousOn (fun x : ℝ => (b - x)⁻¹) (Icc c t) := fun x hx =>
        ((continuousAt_inv₀ (by dsimp; linarith [hx.2, ht.2])).comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      exact hcont.integrableOn_Icc
    have hsplit := integral_add_adjacent_intervals hi_ac hi_ct
    have hmono_ct : (∫ x in c..t, (b - x)⁻¹) ≤ ∫ x in c..t, (b - x) ^ (-α) := by
      refine integral_mono_on ht.1 hi_inv hi_ct fun x hx => ?_
      have hpos : 0 < b - x := by linarith [hx.2, ht.2]
      have hle1 : b - x ≤ 1 := by
        have : b - 1 ≤ c := le_max_right _ _
        linarith [hx.1]
      rw [← Real.rpow_neg_one (b - x)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
    linarith
  have hsub_t : Tendsto (fun t : ℝ => b - t) (nhdsWithin b (Iio b)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun t : ℝ => b - t) (nhds b) (nhds (b - b)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show (0 : ℝ) < b - t
      linarith [show t < b from ht]
  have hneg_log : Tendsto (fun t : ℝ => -Real.log (b - t)) (nhdsWithin b (Iio b)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_t)
  have hlow : Tendsto
      (fun t : ℝ => (∫ x in a..c, (b - x) ^ (-α)) + (Real.log (b - c) - Real.log (b - t)))
      (nhdsWithin b (Iio b)) atTop := by
    have h1 := tendsto_atTop_add_const_left (nhdsWithin b (Iio b))
      ((∫ x in a..c, (b - x) ^ (-α)) + Real.log (b - c)) hneg_log
    exact h1.congr fun t => by ring
  exact tendsto_atTop_mono' (nhdsWithin b (Iio b))
    (by filter_upwards [Ioo_mem_nhdsLT hcb] with t ht using hge t ⟨ht.1.le, ht.2⟩) hlow

end Analisi1
