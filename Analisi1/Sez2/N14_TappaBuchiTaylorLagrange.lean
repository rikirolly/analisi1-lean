import Analisi1.Sez2.N09_RolleFermat
import Analisi1.Sez2.N10_Lagrange

/-!
# Nodo 14 · Teorema "tappa-buchi" (limite della derivata) e Taylor con resto di Lagrange

Dipende da: `N09_RolleFermat` (usato direttamente da `taylor_lagrange`) e `N10_Lagrange`
(usato direttamente da `teorema_tappa_buchi`).
- `teorema_tappa_buchi`: se `f` è continua in `x₀`, derivabile in un intorno forato di `x₀`, e
  `f'(x) → L` per `x → x₀`, allora `f` è derivabile in `x₀` con `f'(x₀) = L`.
- `taylor_lagrange`: per `f` derivabile `n+1` volte, il resto di Taylor di ordine `n` si scrive
  come `f^{(n+1)}(c) * (b - a)^(n+1) / (n+1)!` per qualche `c ∈ (a, b)`.
-/

open Filter Topology Set Finset

namespace Analisi1

/-- Teorema "tappa-buchi": continuità in `x₀` + limite `L` di `f'(x)` per `x → x₀` implicano
`HasDerivAt f L x₀` (dimostrazione diretta da `teorema_lagrange_deriv`). -/
theorem teorema_tappa_buchi {f : ℝ → ℝ} {a x₀ b L : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b \ {x₀}))
    (hlim : Tendsto (deriv f) (nhdsWithin x₀ {x₀}ᶜ) (nhds L)) :
    HasDerivAt f L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
  refine ⟨min δ (min (x₀ - a) (b - x₀)), lt_min hδ_pos (lt_min (by linarith) (by linarith)), ?_⟩
  intro x hne hdist
  rw [Real.dist_eq] at hdist
  have hx_lt_d : |x - x₀| < δ :=
    lt_of_lt_of_le hdist (min_le_left _ _)
  have hx_gt_a : a < x := by
    have h1 : |x - x₀| < x₀ - a :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [(abs_lt.mp h1).1]
  have hx_lt_b : x < b := by
    have h1 : |x - x₀| < b - x₀ :=
      lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  rcases lt_or_gt_of_ne (show x ≠ x₀ from hne) with hlt | hgt
  · obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hlt
      (hcont.mono (Icc_subset_Icc hx_gt_a.le hxb.le))
      (hdiff.mono fun t ht => ⟨⟨lt_trans hx_gt_a ht.1, lt_trans ht.2 hxb⟩, ne_of_lt ht.2⟩)
    have hslope : slope f x₀ x = deriv f c := by
      rw [slope_def_field, hdc]
      have : x - x₀ ≠ 0 := by linarith
      have : x₀ - x ≠ 0 := by linarith
      field_simp; ring
    rw [hslope]
    refine hδ (ne_of_lt hc.2) ?_
    rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
    linarith [hc.1, (abs_lt.mp hx_lt_d).1]
  · obtain ⟨c, hc, hdc⟩ := teorema_lagrange_deriv hgt
      (hcont.mono (Icc_subset_Icc hax.le hx_lt_b.le))
      (hdiff.mono fun t ht => ⟨⟨lt_trans hax ht.1, lt_trans ht.2 hx_lt_b⟩, ne_of_gt ht.1⟩)
    have hslope : slope f x₀ x = deriv f c := by
      rw [slope_def_field, hdc]
    rw [hslope]
    refine hδ (ne_of_gt hc.1) ?_
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2, (abs_lt.mp hx_lt_d).2]

/-- Polinomio di Taylor di grado `n` centrato in `x` e valutato in `b`. -/
noncomputable def taylorEval (f : ℝ → ℝ) (n : ℕ) (x b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f x) * (b - x) ^ k / (k.factorial : ℝ)

/-- Derivata rispetto al centro `x` del polinomio `taylorEval f n x b`:
è telescopica e vale esattamente `iteratedDeriv (n+1) f x * (b - x)^n / n!`. -/
lemma hasDerivAt_taylorEval (f : ℝ → ℝ) (n : ℕ) (b x : ℝ)
    (hdiff : ∀ k : ℕ, k ≤ n → DifferentiableAt ℝ (iteratedDeriv k f) x) :
    HasDerivAt (fun t => taylorEval f n t b)
      (iteratedDeriv (n + 1) f x * (b - x) ^ n / (n.factorial : ℝ)) x := by
  induction n with
  | zero =>
    have hd0 : DifferentiableAt ℝ f x := by simpa [iteratedDeriv_zero] using hdiff 0 le_rfl
    have heq : (fun t => taylorEval f 0 t b) = f := by
      ext t; simp [taylorEval]
    rw [heq]
    simpa [iteratedDeriv_one] using hd0.hasDerivAt
  | succ m ih =>
    have hsum : (fun t => taylorEval f (m + 1) t b) =
        fun t => taylorEval f m t b +
          iteratedDeriv (m + 1) f t * (b - t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      ext t; unfold taylorEval; rw [Finset.sum_range_succ]
    rw [hsum]
    have hd1 := ih (fun k hk => hdiff k (by omega))
    have hdf : HasDerivAt (iteratedDeriv (m + 1) f) (iteratedDeriv (m + 2) f x) x := by
      rw [iteratedDeriv_succ (n := m + 1)]
      exact (hdiff (m + 1) le_rfl).hasDerivAt
    have hpow : HasDerivAt (fun t : ℝ => (b - t) ^ (m + 1))
        (-((m + 1 : ℕ) : ℝ) * (b - x) ^ m) x := by
      have hsub : HasDerivAt (fun t : ℝ => b - t) (-1) x :=
        ((hasDerivAt_const x b).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hsub.fun_pow (m + 1)).congr_deriv (by
        simp only [Nat.add_sub_cancel]; ring)
    have hprod : HasDerivAt
        (fun t => iteratedDeriv (m + 1) f t * (b - t) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ((iteratedDeriv (m + 2) f x * (b - x) ^ (m + 1) +
          iteratedDeriv (m + 1) f x * (-((m + 1 : ℕ) : ℝ) * (b - x) ^ m)) /
          ((m + 1).factorial : ℝ)) x :=
      (hdf.mul hpow).div_const _
    refine (hd1.add hprod).congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Teorema di Taylor con resto di Lagrange:
esiste `c ∈ (a, b)` tale che
`f b = taylorEval f n a b + iteratedDeriv (n + 1) f c * (b - a)^(n + 1) / (n + 1)!`.
Dimostrato con `teorema_rolle` sulla funzione ausiliaria `Φ(t) = f b - taylorEval f n t b - K (b - t)^(n+1)`. -/
theorem taylor_lagrange {f : ℝ → ℝ} {a b : ℝ} (n : ℕ) (hab : a < b)
    (hcont : ∀ k : ℕ, k ≤ n → ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hdiff : ∀ k : ℕ, k ≤ n → ∀ x ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv k f) x) :
    ∃ c ∈ Ioo a b,
      f b = taylorEval f n a b +
        iteratedDeriv (n + 1) f c * (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  set K : ℝ := (f b - taylorEval f n a b) / (b - a) ^ (n + 1)
  let Φ : ℝ → ℝ := fun t => f b - taylorEval f n t b - K * (b - t) ^ (n + 1)
  have hΦ_cont : ContinuousOn Φ (Icc a b) := by
    refine (continuousOn_const.sub ?_).sub ?_
    · change ContinuousOn (fun t => ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f t * (b - t) ^ k / (k.factorial : ℝ)) (Icc a b)
      have haux : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ n) →
          ContinuousOn (fun t => ∑ k ∈ s,
            iteratedDeriv k f t * (b - t) ^ k / (k.factorial : ℝ)) (Icc a b) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert x s hx ih =>
          have hterm : ContinuousOn
              (fun t => iteratedDeriv x f t * (b - t) ^ x / (x.factorial : ℝ)) (Icc a b) :=
            ((hcont x (hs x (Finset.mem_insert_self _ _))).mul
              ((continuousOn_const.sub continuousOn_id).pow x)).div_const _
          have hrest := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
          have hadd : ContinuousOn (fun t =>
              iteratedDeriv x f t * (b - t) ^ x / (x.factorial : ℝ) +
              ∑ k ∈ s, iteratedDeriv k f t * (b - t) ^ k / (k.factorial : ℝ)) (Icc a b) :=
            hterm.add hrest
          simpa [Finset.sum_insert hx] using hadd
      exact haux (Finset.range (n + 1)) fun k hk => by
        simp only [Finset.mem_range] at hk; omega
    · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow (n + 1))
  have hΦ_hd : ∀ t ∈ Ioo a b,
      HasDerivAt Φ
        (-iteratedDeriv (n + 1) f t * (b - t) ^ n / (n.factorial : ℝ) +
          K * ((n + 1 : ℕ) : ℝ) * (b - t) ^ n) t := by
    intro t ht
    have hdt := hasDerivAt_taylorEval f n b t (fun k hk => hdiff k hk t ht)
    have hsub : HasDerivAt (fun s : ℝ => b - s) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun s : ℝ => K * (b - s) ^ (n + 1))
        (K * (((n + 1 : ℕ) : ℝ) * (b - t) ^ n * (-1))) t := (hsub.fun_pow (n + 1)).const_mul K
    refine ((hasDerivAt_const t (f b)).sub hdt |>.sub hpow).congr_deriv ?_
    ring
  have hΦ_diff : DifferentiableOn ℝ Φ (Ioo a b) :=
    fun t ht => (hΦ_hd t ht).differentiableAt.differentiableWithinAt
  have hΦ_eq : Φ a = Φ b := by
    have hba_ne : (b - a) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    have hΦa : Φ a = 0 := by
      simp only [Φ, K]
      field_simp; ring
    have hΦb : Φ b = 0 := by
      dsimp only [Φ, taylorEval]
      have hsum : ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv k f b * (b - b) ^ k / (k.factorial : ℝ) = f b := by
        rw [Finset.sum_eq_single 0]
        · simp [iteratedDeriv_zero]
        · intro k _ hk; simp [hk]
        · intro h; simp at h
      rw [hsum]; ring
    rw [hΦa, hΦb]
  obtain ⟨c, hc, hΦc⟩ := teorema_rolle hab hΦ_cont hΦ_diff hΦ_eq
  have hzero : -iteratedDeriv (n + 1) f c * (b - c) ^ n / (n.factorial : ℝ) +
      K * ((n + 1 : ℕ) : ℝ) * (b - c) ^ n = 0 :=
    (hΦ_hd c hc).unique hΦc
  have hbc_ne : (b - c) ^ n ≠ 0 := pow_ne_zero _ (by linarith [hc.2])
  have hK_eq : K = iteratedDeriv (n + 1) f c / ((n + 1).factorial : ℝ) := by
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1 : (K * ((n + 1 : ℕ) : ℝ) - iteratedDeriv (n + 1) f c / (n.factorial : ℝ)) *
        (b - c) ^ n = 0 := by
      linarith [show -iteratedDeriv (n + 1) f c * (b - c) ^ n / (n.factorial : ℝ) =
        -(iteratedDeriv (n + 1) f c / (n.factorial : ℝ)) * (b - c) ^ n by ring]
    have h2 : K * ((n + 1 : ℕ) : ℝ) = iteratedDeriv (n + 1) f c / (n.factorial : ℝ) := by
      have := (mul_eq_zero.mp h1).resolve_right hbc_ne
      linarith
    rw [Nat.factorial_succ]
    push_cast
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast at h2
    field_simp at h2 ⊢
    linarith [h2]
  refine ⟨c, hc, ?_⟩
  have hba_ne : (b - a) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have hfK : f b = taylorEval f n a b + K * (b - a) ^ (n + 1) := by
    simp only [K]; field_simp; ring
  rw [hfK, hK_eq]
  ring

/-- Versione simmetrica di Taylor–Lagrange per `b < a`:
esiste `c ∈ (b, a)` con la stessa espressione del resto di Lagrange. -/
theorem taylor_lagrange_gt {f : ℝ → ℝ} {a b : ℝ} (hba : b < a) (n : ℕ)
    (hcont : ∀ k : ℕ, k ≤ n → ContinuousOn (iteratedDeriv k f) (Icc b a))
    (hdiff : ∀ k : ℕ, k ≤ n → ∀ x ∈ Ioo b a, DifferentiableAt ℝ (iteratedDeriv k f) x) :
    ∃ c ∈ Ioo b a,
      f b = taylorEval f n a b +
        iteratedDeriv (n + 1) f c * (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let g : ℝ → ℝ := fun t => f (-t)
  have hmaps_cc : MapsTo Neg.neg (Icc (-a) (-b)) (Icc b a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmaps_oo : MapsTo Neg.neg (Ioo (-a) (-b)) (Ioo b a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hiter_neg : ∀ k : ℕ, iteratedDeriv k g = fun t => (-1 : ℝ) ^ k * iteratedDeriv k f (-t) := by
    intro k
    ext t
    exact iteratedDeriv_comp_neg k f t
  have hg_cont : ∀ k : ℕ, k ≤ n → ContinuousOn (iteratedDeriv k g) (Icc (-a) (-b)) := by
    intro k hk
    rw [hiter_neg k]
    exact continuousOn_const.mul ((hcont k hk).comp continuous_neg.continuousOn hmaps_cc)
  have hg_diff : ∀ k : ℕ, k ≤ n → ∀ x ∈ Ioo (-a) (-b), DifferentiableAt ℝ (iteratedDeriv k g) x := by
    intro k hk x hx
    rw [hiter_neg k]
    exact (differentiableAt_const _).mul
      ((hdiff k hk (-x) (hmaps_oo hx)).comp x (hasDerivAt_neg x).differentiableAt)
  obtain ⟨c', hc', htg⟩ := taylor_lagrange n (show -a < -b by linarith) hg_cont hg_diff
  refine ⟨-c', hmaps_oo hc', ?_⟩
  have hpoly : taylorEval g n (-a) (-b) = taylorEval f n a b := by
    unfold taylorEval
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hiter_neg k]
    simp only [neg_neg]
    have hpow : (-b - -a) ^ k = (-1 : ℝ) ^ k * (b - a) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℝ) ^ k * iteratedDeriv k f a) * ((-1 : ℝ) ^ k * (b - a) ^ k) / (k.factorial : ℝ)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (iteratedDeriv k f a * (b - a) ^ k) / (k.factorial : ℝ) := by ring
      _ = iteratedDeriv k f a * (b - a) ^ k / (k.factorial : ℝ) := by rw [hsign, one_mul]
  have hrem : iteratedDeriv (n + 1) g c' * (-b - -a) ^ (n + 1) / ((n + 1).factorial : ℝ) =
      iteratedDeriv (n + 1) f (-c') * (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [hiter_neg (n + 1)]
    have hpow : (-b - -a) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (b - a) ^ (n + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow]
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f (-c')) *
          ((-1 : ℝ) ^ (n + 1) * (b - a) ^ (n + 1)) / ((n + 1).factorial : ℝ)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
          (iteratedDeriv (n + 1) f (-c') * (b - a) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by ring
      _ = iteratedDeriv (n + 1) f (-c') * (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [hsign, one_mul]
  have hgb : g (-b) = f b := by simp [g]
  rw [hgb, hpoly, hrem] at htg
  exact htg

/-- Forma bilatera di Taylor–Lagrange per ogni `a ≠ b`:
esiste `c` strettamente compreso tra `a` e `b` (in `Ioo (min a b) (max a b)`)
che soddisfa la formula di Taylor con resto di Lagrange. -/
theorem taylor_lagrange_ne {f : ℝ → ℝ} {a b : ℝ} (hne : a ≠ b) (n : ℕ)
    (hcont : ∀ k : ℕ, k ≤ n → ContinuousOn (iteratedDeriv k f) (uIcc a b))
    (hdiff : ∀ k : ℕ, k ≤ n → ∀ x ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ (iteratedDeriv k f) x) :
    ∃ c ∈ Ioo (min a b) (max a b),
      f b = taylorEval f n a b +
        iteratedDeriv (n + 1) f c * (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left hab.le, max_eq_right hab.le] at hdiff ⊢
    exact taylor_lagrange n hab (fun k hk => by simpa [uIcc_of_le hab.le] using hcont k hk) hdiff
  · rw [min_eq_right hba.le, max_eq_left hba.le] at hdiff ⊢
    exact taylor_lagrange_gt hba n (fun k hk => by simpa [uIcc_of_ge hba.le] using hcont k hk) hdiff

end Analisi1
