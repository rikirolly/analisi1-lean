import Analisi1.Sez3.N15_PermanenzaSegno
import Analisi1.Sez3.N16_CrescenteInX0

/-!
# Nodo 17 · Formula di Taylor–Peano e test delle derivate successive (pari / dispari)

Dipende da: `N15_PermanenzaSegno` (usato nei test pari/dispari) e `N16_CrescenteInX0`
(usato tramite `le_of_deriv_pos_on_Ioo` per dimostrare `taylor_peano`).
- `taylor_peano`: `(f x - taylorPeano f n x₀ x) / (x - x₀)^n → 0` per `x → x₀`,
  dimostrato per induzione su `n` tramite `le_of_deriv_pos_on_Ioo` (che usa `crescente_in_x0`).
- `test_pari_minimo`, `test_pari_massimo`, `test_dispari_crescente`, `test_dispari_decrescente`:
  se `f'(x₀) = ... = f^{(n-1)}(x₀) = 0` e `f^{(n)}(x₀) ≠ 0`, la parità di `n` e il segno di
  `f^{(n)}(x₀)` determinano il comportamento locale di `f` attorno a `x₀` (via permanenza del segno).
-/

open Filter Topology Set Finset

namespace Analisi1

/-- Polinomio di Taylor di ordine `n` centrato in `x₀` e valutato in `x`. -/
noncomputable def taylorPeano (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ * (x - x₀) ^ k / (k.factorial : ℝ)

/-- Derivata di `taylorPeano f (n + 1) x₀` rispetto a `x`: è `taylorPeano (deriv f) n x₀`. -/
lemma hasDerivAt_taylorPeano_succ (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) :
    HasDerivAt (fun t => taylorPeano f (n + 1) x₀ t)
      (taylorPeano (deriv f) n x₀ x) x := by
  unfold taylorPeano
  have hsum : HasDerivAt
      (fun t => ∑ k ∈ Finset.range (n + 2),
        iteratedDeriv k f x₀ * (t - x₀) ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range (n + 2),
        iteratedDeriv k f x₀ * ((k : ℝ) * (x - x₀) ^ (k - 1)) / (k.factorial : ℝ)) x := by
    have hs := HasDerivAt.fun_sum (u := Finset.range (n + 2))
      (A := fun k t => iteratedDeriv k f x₀ * (t - x₀) ^ k / (k.factorial : ℝ))
      (A' := fun k => iteratedDeriv k f x₀ * ((k : ℝ) * (x - x₀) ^ (k - 1)) / (k.factorial : ℝ))
      fun k _ => by
        cases k with
        | zero =>
          simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
            Nat.cast_zero, zero_mul, mul_zero]
          exact hasDerivAt_const x _
        | succ m =>
          have hsub : HasDerivAt (fun t : ℝ => t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
          have hpow : HasDerivAt (fun t : ℝ => (t - x₀) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (x - x₀) ^ m) x :=
            (hsub.fun_pow (m + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)
          exact ((hpow.const_mul (iteratedDeriv (m + 1) f x₀)).div_const _).congr_deriv (by
            simp only [Nat.add_sub_cancel])
    exact hs
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ',
    show iteratedDeriv 0 f x₀ * (((0 : ℕ) : ℝ) * (x - x₀) ^ (0 - 1)) / (Nat.factorial 0 : ℝ) = 0 by simp,
    add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Disuguaglianza degli incrementi via `le_of_deriv_pos_on_Ioo`:
se `|g'(t)| < M` su `(a, b)` e `g` è continua su `[a, b]`, allora `|g b - g a| ≤ M * (b - a)`. -/
private lemma abs_sub_le_of_deriv_lt {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t ∧ |deriv g t| < M) :
    |g b - g a| ≤ M * (b - a) := by
  have hup : g b - g a ≤ M * (b - a) := by
    let h : ℝ → ℝ := fun t => M * t - g t
    have hcont' : ContinuousOn h (Icc a b) :=
      (continuousOn_const.mul continuousOn_id).sub hcont
    have hpos : ∀ t ∈ Ioo a b, 0 < deriv h t ∧ DifferentiableAt ℝ h t := by
      intro t ht
      obtain ⟨hd, hbd⟩ := hdiff t ht
      have hdh : HasDerivAt h (M - deriv g t) t :=
        (by simpa using (hasDerivAt_id t).const_mul M : HasDerivAt (fun x => M * x) M t).sub hd.hasDerivAt
      exact ⟨by rw [hdh.deriv]; linarith [(abs_lt.mp hbd).2], hdh.differentiableAt⟩
    have := le_of_deriv_pos_on_Ioo hab hcont' hpos
    simp only [h] at this; linarith
  have hlow : -(M * (b - a)) ≤ g b - g a := by
    let h : ℝ → ℝ := fun t => M * t + g t
    have hcont' : ContinuousOn h (Icc a b) :=
      (continuousOn_const.mul continuousOn_id).add hcont
    have hpos : ∀ t ∈ Ioo a b, 0 < deriv h t ∧ DifferentiableAt ℝ h t := by
      intro t ht
      obtain ⟨hd, hbd⟩ := hdiff t ht
      have hdh : HasDerivAt h (M + deriv g t) t :=
        (by simpa using (hasDerivAt_id t).const_mul M : HasDerivAt (fun x => M * x) M t).add hd.hasDerivAt
      exact ⟨by rw [hdh.deriv]; linarith [(abs_lt.mp hbd).1], hdh.differentiableAt⟩
    have := le_of_deriv_pos_on_Ioo hab hcont' hpos
    simp only [h] at this; linarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-- Formula di Taylor–Peano (con ipotesi classiche minime): se `f, f', ..., f^{(n-2)}` sono
derivabili in un intorno di `x₀` e `f^{(n-1)}` è derivabile in `x₀` (cioè esiste `f^{(n)}(x₀)`),
allora `(f x - taylorPeano f n x₀ x) / (x - x₀)^n → 0` per `x → x₀`. -/
theorem taylor_peano : ∀ (n : ℕ) {f : ℝ → ℝ} {x₀ : ℝ},
    1 ≤ n →
    (∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x) →
    DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀ →
    Tendsto (fun x => (f x - taylorPeano f n x₀ x) / (x - x₀) ^ n)
      (nhdsWithin x₀ {x₀}ᶜ) (nhds 0)
  | 0, _, _, h0, _, _ => absurd h0 (by omega)
  | 1, f, x₀, _, _, hdiff => by
    have hd : HasDerivAt f (deriv f x₀) x₀ := by
      have hd' : DifferentiableAt ℝ f x₀ := by simpa [iteratedDeriv_zero] using hdiff
      exact hd'.hasDerivAt
    have hslope : Tendsto (fun x => (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ)
        (nhds (deriv f x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x => by simp [slope_def_field]
    have hsub := hslope.sub (tendsto_const_nhds (x := deriv f x₀))
    simp only [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    unfold taylorPeano
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      iteratedDeriv_one, pow_one, Nat.factorial_one]
    field_simp
    ring
  | n + 2, f, x₀, _, hloc, hlast => by
    have hloc' : ∀ k : ℕ, k < (n + 1) - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ →
        DifferentiableAt ℝ (iteratedDeriv k (deriv f)) x := by
      intro k hk
      obtain ⟨δ, hδ, h⟩ := hloc (k + 1) (by omega)
      exact ⟨δ, hδ, fun x hx => by simpa [iteratedDeriv_succ'] using h x hx⟩
    have hlast' : DifferentiableAt ℝ (iteratedDeriv n (deriv f)) x₀ := by
      simpa [iteratedDeriv_succ'] using hlast
    have ih := taylor_peano (n + 1) (f := deriv f) (x₀ := x₀) (by omega) hloc' hlast'
    obtain ⟨δ₀, hδ₀, hdiff0⟩ := hloc 0 (by omega)
    have hdiff_f : ∀ x, |x - x₀| < δ₀ → DifferentiableAt ℝ f x := fun x hx => by
      simpa [iteratedDeriv_zero] using hdiff0 x hx
    rw [Metric.tendsto_nhdsWithin_nhds] at ih ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hbound⟩ := ih (ε / 2) (by linarith)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hne hdist => ?_⟩
    have hx_d0 : |x - x₀| < δ₀ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
    have hx_d1 : |x - x₀| < δ₁ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
    let R : ℝ → ℝ := fun t => f t - taylorPeano f (n + 2) x₀ t
    have hR0 : R x₀ = 0 := by
      simp only [R, taylorPeano]
      rw [Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero]
      · intro k _ hk; simp [hk]
      · intro h; simp at h
    have hR_d : ∀ t, |t - x₀| < δ₀ →
        HasDerivAt R (deriv f t - taylorPeano (deriv f) (n + 1) x₀ t) t := fun t ht =>
      (hdiff_f t ht).hasDerivAt.sub (hasDerivAt_taylorPeano_succ f (n + 1) x₀ t)
    have hR_bound_on : ∀ t, t ≠ x₀ → |t - x₀| < min δ₀ δ₁ →
        |deriv R t| < (ε / 2) * |t - x₀| ^ (n + 1) := by
      intro t ht_ne ht_d
      have ht_d0 : |t - x₀| < δ₀ := lt_of_lt_of_le ht_d (min_le_left _ _)
      have ht_d1 : |t - x₀| < δ₁ := lt_of_lt_of_le ht_d (min_le_right _ _)
      rw [(hR_d t ht_d0).deriv]
      have h1 := hbound ht_ne (by simpa [Real.dist_eq] using ht_d1)
      rw [Real.dist_eq, sub_zero, abs_div, abs_pow] at h1
      have hpos : 0 < |t - x₀| ^ (n + 1) := pow_pos (abs_pos.mpr (sub_ne_zero.mpr ht_ne)) _
      exact (div_lt_iff₀ hpos).mp h1
    have hx_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle : |R x| ≤ (ε / 2) * |x - x₀| ^ (n + 2) := by
      rcases lt_or_gt_of_ne (show x ≠ x₀ from hne) with hlt | hgt
      · have hcont : ContinuousOn R (Icc x x₀) := fun t ht =>
          ((hR_d t (by
            rw [abs_of_nonpos (by linarith [ht.2])]
            rw [abs_of_neg (by linarith)] at hx_d0
            linarith [ht.1])).differentiableAt.continuousAt).continuousWithinAt
        have h1 := abs_sub_le_of_deriv_lt hlt.le hcont fun t ht => by
          have ht_d : |t - x₀| < min δ₀ δ₁ := by
            rw [abs_of_neg (by linarith [ht.2])]
            have : |x - x₀| < min δ₀ δ₁ := lt_min hx_d0 hx_d1
            rw [abs_of_neg (by linarith)] at this
            linarith [ht.1]
          have ht_lt : |t - x₀| < |x - x₀| := by
            rw [abs_of_neg (by linarith [ht.2]), abs_of_neg (by linarith)]; linarith [ht.1]
          refine ⟨(hR_d t (lt_of_lt_of_le ht_d (min_le_left _ _))).differentiableAt, ?_⟩
          have hb := hR_bound_on t (ne_of_lt ht.2) ht_d
          have hp : |t - x₀| ^ (n + 1) ≤ |x - x₀| ^ (n + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) ht_lt.le _
          exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hp (by linarith))
        rw [hR0, zero_sub, abs_neg] at h1
        have heq_abs : x₀ - x = |x - x₀| := by
          rw [abs_of_neg (by linarith)]; ring
        rw [heq_abs] at h1
        simpa [pow_succ, mul_assoc] using h1
      · have hcont : ContinuousOn R (Icc x₀ x) := fun t ht =>
          ((hR_d t (by
            rw [abs_of_nonneg (by linarith [ht.1])]
            rw [abs_of_pos (by linarith)] at hx_d0
            linarith [ht.2])).differentiableAt.continuousAt).continuousWithinAt
        have h1 := abs_sub_le_of_deriv_lt hgt.le hcont fun t ht => by
          have ht_d : |t - x₀| < min δ₀ δ₁ := by
            rw [abs_of_pos (by linarith [ht.1])]
            have : |x - x₀| < min δ₀ δ₁ := lt_min hx_d0 hx_d1
            rw [abs_of_pos (by linarith)] at this
            linarith [ht.2]
          have ht_lt : |t - x₀| < |x - x₀| := by
            rw [abs_of_pos (by linarith [ht.1]), abs_of_pos (by linarith)]; linarith [ht.2]
          refine ⟨(hR_d t (lt_of_lt_of_le ht_d (min_le_left _ _))).differentiableAt, ?_⟩
          have hb := hR_bound_on t (ne_of_gt ht.1) ht_d
          have hp : |t - x₀| ^ (n + 1) ≤ |x - x₀| ^ (n + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) ht_lt.le _
          exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hp (by linarith))
        rw [hR0, sub_zero] at h1
        have heq_abs : x - x₀ = |x - x₀| := (abs_of_pos (by linarith)).symm
        rw [heq_abs] at h1
        simpa [pow_succ, mul_assoc] using h1
    rw [Real.dist_eq, sub_zero, abs_div, abs_pow]
    have hpow_pos : 0 < |x - x₀| ^ (n + 2) := pow_pos hx_pos _
    exact (div_lt_iff₀ hpow_pos).mpr (by nlinarith)

/-- Lemma ausiliario per il test pari/dispari: quando `f'(x₀) = ... = f^{(n-1)}(x₀) = 0`,
`taylorPeano f n x₀ x = f x₀ + f^{(n)}(x₀) * (x - x₀)^n / n!`. -/
private lemma taylorPeano_of_vanishing {f : ℝ → ℝ} {n : ℕ} {x₀ x : ℝ} (hn : 1 ≤ n)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0) :
    taylorPeano f n x₀ x =
      f x₀ + iteratedDeriv n f x₀ * (x - x₀) ^ n / (n.factorial : ℝ) := by
  unfold taylorPeano
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [iteratedDeriv_zero]
  · intro k hk hne
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [hvanish k (by omega) hk_lt]
    simp
  · intro h; simp at h; omega

/-- Test della derivata `n`-esima (segno di `(f x - f x₀) / (x - x₀)^n`):
tende a `f^{(n)}(x₀) / n!` per `x → x₀`. -/
theorem limite_rapporto_taylor_vanishing {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} (hn : 1 ≤ n)
    (hloc : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hlast : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0) :
    Tendsto (fun x => (f x - f x₀) / (x - x₀) ^ n) (nhdsWithin x₀ {x₀}ᶜ)
      (nhds (iteratedDeriv n f x₀ / (n.factorial : ℝ))) := by
  have ht := taylor_peano n hn hloc hlast
  have hadd := ht.add (tendsto_const_nhds (x := iteratedDeriv n f x₀ / (n.factorial : ℝ)))
  simp only [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (x - x₀) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
  rw [taylorPeano_of_vanishing hn hvanish]
  field_simp
  ring

/-- Test delle derivate successive — **caso `n` pari, `f^{(n)}(x₀) > 0`**: minimo locale stretto. -/
theorem test_pari_minimo {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} (hn : 1 ≤ n) (heven : Even n)
    (hloc : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hlast : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hpos : 0 < iteratedDeriv n f x₀) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ → f x₀ < f x := by
  have hlim := limite_rapporto_taylor_vanishing hn hloc hlast hvanish
  have hL : 0 < iteratedDeriv n f x₀ / (n.factorial : ℝ) :=
    div_pos hpos (Nat.cast_pos.mpr (Nat.factorial_pos n))
  obtain ⟨δ, hδ, h⟩ := permanenza_segno_pos_delta hlim hL
  refine ⟨δ, hδ, fun x hne hdist => ?_⟩
  have hq : 0 < (f x - f x₀) / (x - x₀) ^ n := h x hne hdist
  have hpow : 0 < (x - x₀) ^ n := by
    obtain ⟨m, rfl⟩ := heven
    rw [show m + m = 2 * m by omega, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) m
  have hmul : 0 < (f x - f x₀) / (x - x₀) ^ n * (x - x₀) ^ n := mul_pos hq hpow
  rw [div_mul_cancel₀ _ hpow.ne'] at hmul
  linarith

/-- Test delle derivate successive — **caso `n` pari, `f^{(n)}(x₀) < 0`**: massimo locale stretto. -/
theorem test_pari_massimo {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} (hn : 1 ≤ n) (heven : Even n)
    (hloc : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hlast : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hneg : iteratedDeriv n f x₀ < 0) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ x₀ → |x - x₀| < δ → f x < f x₀ := by
  have hloc' : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ →
      DifferentiableAt ℝ (iteratedDeriv k (-f)) x := by
    intro k hk
    obtain ⟨δ, hδ, h⟩ := hloc k hk
    exact ⟨δ, hδ, fun x hx => by
      have heq : iteratedDeriv k (-f) = fun t => -iteratedDeriv k f t := by
        ext t; exact iteratedDeriv_neg k f t
      rw [heq]; exact (h x hx).neg⟩
  have hlast' : DifferentiableAt ℝ (iteratedDeriv (n - 1) (-f)) x₀ := by
    have heq : iteratedDeriv (n - 1) (-f) = fun t => -iteratedDeriv (n - 1) f t := by
      ext t; exact iteratedDeriv_neg (n - 1) f t
    rw [heq]; exact hlast.neg
  have hvan' : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k (-f) x₀ = 0 := by
    intro k hk1 hk2; rw [iteratedDeriv_neg, hvanish k hk1 hk2, neg_zero]
  have hpos' : 0 < iteratedDeriv n (-f) x₀ := by
    rw [iteratedDeriv_neg]; linarith
  obtain ⟨δ, hδ, h⟩ := test_pari_minimo hn heven hloc' hlast' hvan' hpos'
  exact ⟨δ, hδ, fun x hne hdist => by
    have := h x hne hdist; simp only [Pi.neg_apply] at this; linarith⟩

/-- Test delle derivate successive — **caso `n` dispari, `f^{(n)}(x₀) > 0`**: crescente in `x₀`
(se `n ≥ 3`, flesso a tangente orizzontale ascendente). -/
theorem test_dispari_crescente {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} (hn : 1 ≤ n) (hodd : Odd n)
    (hloc : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hlast : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hpos : 0 < iteratedDeriv n f x₀) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      (x < x₀ → f x < f x₀) ∧ (x₀ < x → f x₀ < f x) := by
  have hlim := limite_rapporto_taylor_vanishing hn hloc hlast hvanish
  have hL : 0 < iteratedDeriv n f x₀ / (n.factorial : ℝ) :=
    div_pos hpos (Nat.cast_pos.mpr (Nat.factorial_pos n))
  obtain ⟨δ, hδ, h⟩ := permanenza_segno_pos_delta hlim hL
  refine ⟨δ, hδ, fun x hdist => ⟨?_, ?_⟩⟩
  · intro hlt
    have hq : 0 < (f x - f x₀) / (x - x₀) ^ n := h x (ne_of_lt hlt) hdist
    have hpow : (x - x₀) ^ n < 0 := hodd.pow_neg (by linarith)
    have hmul : (f x - f x₀) / (x - x₀) ^ n * (x - x₀) ^ n < 0 := mul_neg_of_pos_of_neg hq hpow
    rw [div_mul_cancel₀ _ hpow.ne] at hmul
    linarith
  · intro hgt
    have hq : 0 < (f x - f x₀) / (x - x₀) ^ n := h x (ne_of_gt hgt) hdist
    have hpow : 0 < (x - x₀) ^ n := pow_pos (by linarith) n
    have hmul : 0 < (f x - f x₀) / (x - x₀) ^ n * (x - x₀) ^ n := mul_pos hq hpow
    rw [div_mul_cancel₀ _ hpow.ne'] at hmul
    linarith

/-- Test delle derivate successive — **caso `n` dispari, `f^{(n)}(x₀) < 0`**: decrescente in `x₀`. -/
theorem test_dispari_decrescente {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ} (hn : 1 ≤ n) (hodd : Odd n)
    (hloc : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ → DifferentiableAt ℝ (iteratedDeriv k f) x)
    (hlast : DifferentiableAt ℝ (iteratedDeriv (n - 1) f) x₀)
    (hvanish : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (hneg : iteratedDeriv n f x₀ < 0) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      (x < x₀ → f x₀ < f x) ∧ (x₀ < x → f x < f x₀) := by
  have hloc' : ∀ k : ℕ, k < n - 1 → ∃ δ > 0, ∀ x, |x - x₀| < δ →
      DifferentiableAt ℝ (iteratedDeriv k (-f)) x := by
    intro k hk
    obtain ⟨δ, hδ, h⟩ := hloc k hk
    exact ⟨δ, hδ, fun x hx => by
      have heq : iteratedDeriv k (-f) = fun t => -iteratedDeriv k f t := by
        ext t; exact iteratedDeriv_neg k f t
      rw [heq]; exact (h x hx).neg⟩
  have hlast' : DifferentiableAt ℝ (iteratedDeriv (n - 1) (-f)) x₀ := by
    have heq : iteratedDeriv (n - 1) (-f) = fun t => -iteratedDeriv (n - 1) f t := by
      ext t; exact iteratedDeriv_neg (n - 1) f t
    rw [heq]; exact hlast.neg
  have hvan' : ∀ k : ℕ, 1 ≤ k → k < n → iteratedDeriv k (-f) x₀ = 0 := by
    intro k hk1 hk2; rw [iteratedDeriv_neg, hvanish k hk1 hk2, neg_zero]
  have hpos' : 0 < iteratedDeriv n (-f) x₀ := by
    rw [iteratedDeriv_neg]; linarith
  obtain ⟨δ, hδ, h⟩ := test_dispari_crescente hn hodd hloc' hlast' hvan' hpos'
  refine ⟨δ, hδ, fun x hdist => ⟨?_, ?_⟩⟩
  · intro hlt; have := (h x hdist).1 hlt; simp only [Pi.neg_apply] at this; linarith
  · intro hgt; have := (h x hdist).2 hgt; simp only [Pi.neg_apply] at this; linarith

end Analisi1
