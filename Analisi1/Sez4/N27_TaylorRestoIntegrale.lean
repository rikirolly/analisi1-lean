import Analisi1.Sez4.N22_TorricelliBarrow
import Analisi1.Sez4.N26_PerPartiSostituzione

/-!
# Nodo 27 · Formula di Taylor con resto integrale

Dipende da: `N22_TorricelliBarrow` (`teorema_torricelli_barrow`) e `N26_PerPartiSostituzione` (`integrazione_per_parti`).
Dimostrata per induzione su `n`:
- caso base `n = 0`: `teorema_torricelli_barrow`;
- passo induttivo `n → n + 1`: `integrazione_per_parti` sull'integrale del resto.
-/

open Set Finset MeasureTheory intervalIntegral

namespace Analisi1

/-- Polinomio di Taylor di ordine `n` centrato in `a` e valutato in `b`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a * (b - a) ^ k / (k.factorial : ℝ)

/-- Formula di Taylor con resto integrale:
`f b = taylorPoly f n a b + (1 / n!) * ∫ t in a..b, f^{(n+1)}(t) * (b - t)^n`. -/
theorem taylor_resto_integrale (n : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ k : ℕ, k ≤ n + 1 → ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hderiv : ∀ k : ℕ, k ≤ n → ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x) :
    f b = taylorPoly f n a b +
      (1 / (n.factorial : ℝ)) * ∫ t in a..b, iteratedDeriv (n + 1) f t * (b - t) ^ n := by
  induction n with
  | zero =>
    unfold taylorPoly
    simp only [range_one, sum_singleton, iteratedDeriv_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.zero_add]
    have htb : ∫ t in a..b, iteratedDeriv 1 f t = f b - f a :=
      teorema_torricelli_barrow hab (hcont 1 (by omega))
        (by simpa [iteratedDeriv_zero] using hcont 0 (by omega))
        (fun x hx => by simpa [iteratedDeriv_zero] using hderiv 0 (by omega) x hx)
    linarith
  | succ m ih =>
    have ih' := ih
      (fun k hk => hcont k (by omega))
      (fun k hk => hderiv k (by omega))
    let u : ℝ → ℝ := iteratedDeriv (m + 1) f
    let u' : ℝ → ℝ := iteratedDeriv (m + 2) f
    let v : ℝ → ℝ := fun t => -((b - t) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => (b - t) ^ m
    have hu_cont : ContinuousOn u (Icc a b) := hcont (m + 1) (by omega)
    have hu'_cont : ContinuousOn u' (Icc a b) := hcont (m + 2) (by omega)
    have hv_cont : ContinuousOn v (Icc a b) :=
      ((continuousOn_const.sub continuousOn_id).pow (m + 1)).neg.div_const _
    have hv'_cont : ContinuousOn v' (Icc a b) :=
      (continuousOn_const.sub continuousOn_id).pow m
    have hu_d : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x := fun x hx =>
      hderiv (m + 1) (by omega) x hx
    have hv_d : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ => b - t) (-1) x :=
        ((hasDerivAt_const x b).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hpow : HasDerivAt (fun t : ℝ => (b - t) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (b - x) ^ m * (-1)) x :=
        (hsub.fun_pow (m + 1)).congr_deriv (by simp only [Nat.add_sub_cancel])
      refine (hpow.neg.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [v']
      field_simp
    have hparts := integrazione_per_parti hab hu_cont hv_cont hu'_cont hv'_cont hu_d hv_d
    have hvb : v b = 0 := by simp [v]
    have hbdry : u b * v b - u a * v a =
        iteratedDeriv (m + 1) f a * (b - a) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      rw [hvb]; simp only [u, v]; ring
    have hpull : ∫ t in a..b, u' t * v t =
        -(1 / ((m + 1 : ℕ) : ℝ)) * ∫ t in a..b, iteratedDeriv (m + 2) f t * (b - t) ^ (m + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u', v]; ring
    rw [hbdry, hpull] at hparts
    have hrem : (1 / (m.factorial : ℝ)) * ∫ t in a..b, u t * v' t =
        iteratedDeriv (m + 1) f a * (b - a) ^ (m + 1) / ((m + 1).factorial : ℝ) +
          (1 / ((m + 1).factorial : ℝ)) *
            ∫ t in a..b, iteratedDeriv (m + 2) f t * (b - t) ^ (m + 1) := by
      rw [hparts, Nat.factorial_succ]
      push_cast
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [ih']
    unfold taylorPoly at *
    rw [Finset.sum_range_succ (n := m + 1)]
    have hrem' : (1 / (m.factorial : ℝ)) * ∫ t in a..b, iteratedDeriv (m + 1) f t * (b - t) ^ m =
        iteratedDeriv (m + 1) f a * (b - a) ^ (m + 1) / ((m + 1).factorial : ℝ) +
          (1 / ((m + 1).factorial : ℝ)) *
            ∫ t in a..b, iteratedDeriv (m + 2) f t * (b - t) ^ (m + 1) := hrem
    rw [hrem']
    ring

end Analisi1
