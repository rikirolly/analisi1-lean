import Analisi1.Sez1.N02_Archimede

/-!
# Nodo 4 · Disuguaglianza di Bernoulli e limiti notevoli `aⁿ`, `ⁿ√a`, `aⁿ/n!`

Dipende da: `N02_Archimede` (la disuguaglianza di Bernoulli è puramente induttiva;
i limiti `aⁿ → +∞`, `aⁿ → 0`, `aⁿ/n! → 0` usano `proprieta_archimedea`).
-/

open Filter Topology

namespace Analisi1

/-- Disuguaglianza di Bernoulli: per `x ≥ -1` e `n : ℕ`, `1 + n * x ≤ (1 + x) ^ n`. -/
theorem disuguaglianza_bernoulli {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hbase : 0 ≤ 1 + x := by linarith
    calc 1 + ((k + 1 : ℕ) : ℝ) * x
        = 1 + (k : ℝ) * x + x := by push_cast; ring
      _ ≤ 1 + (k : ℝ) * x + x + (k : ℝ) * x ^ 2 := by
          have : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
          linarith
      _ = (1 + (k : ℝ) * x) * (1 + x) := by ring
      _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih hbase
      _ = (1 + x) ^ (k + 1) := by ring

/-- Limite notevole: se `a > 1`, allora `aⁿ → +∞` (via Bernoulli). -/
theorem limite_potenza_gt_one {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => a ^ n) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  have hh : 0 < a - 1 := by linarith
  obtain ⟨N, hN⟩ := proprieta_archimedea ((M - 1) / (a - 1))
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hbern : 1 + (n : ℝ) * (a - 1) ≤ a ^ n := by
    simpa using disuguaglianza_bernoulli (x := a - 1) (by linarith) n
  have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hmul : M - 1 ≤ (n : ℝ) * (a - 1) := by
    have h1 : (M - 1) / (a - 1) ≤ (n : ℝ) := le_trans hN.le hnR
    exact (div_le_iff₀ hh).mp h1
  linarith

/-- Limite notevole: se `|a| < 1`, allora `aⁿ → 0` (da `limite_potenza_gt_one`). -/
theorem limite_potenza_lt_one {a : ℝ} (ha : |a| < 1) :
    Tendsto (fun n : ℕ => a ^ n) atTop (nhds 0) := by
  by_cases h0 : a = 0
  · subst h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt hn]
  · have hpos : 0 < |a| := abs_pos.mpr h0
    have hgt : 1 < |a|⁻¹ := one_lt_inv₀ hpos |>.mpr ha
    have hdiv : Tendsto (fun n : ℕ => (|a|⁻¹) ^ n) atTop atTop :=
      limite_potenza_gt_one hgt
    have hinv : Tendsto (fun n : ℕ => ((|a|⁻¹) ^ n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    have habs : Tendsto (fun n : ℕ => |a ^ n|) atTop (nhds 0) := by
      refine hinv.congr fun n => ?_
      rw [abs_pow, ← inv_pow, inv_inv]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Limite notevole: se `a > 0`, allora `a^(1/n) → 1` (via Bernoulli). -/
theorem limite_radice_ennesima {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a ^ ((1 : ℝ) / n)) atTop (nhds 1) := by
  have hgt : ∀ b : ℝ, 1 < b → Tendsto (fun n : ℕ => b ^ ((1 : ℝ) / n)) atTop (nhds 1) := by
    intro b hb
    have hbound : ∀ n : ℕ, 1 ≤ n →
        1 ≤ b ^ ((1 : ℝ) / n) ∧ b ^ ((1 : ℝ) / n) ≤ 1 + (b - 1) / n := by
      intro n hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hge1 : 1 ≤ b ^ ((1 : ℝ) / n) :=
        Real.one_le_rpow hb.le (by positivity)
      refine ⟨hge1, ?_⟩
      set h := b ^ ((1 : ℝ) / n) - 1
      have hbern : 1 + (n : ℝ) * h ≤ (1 + h) ^ n :=
        disuguaglianza_bernoulli (by linarith) n
      have hpow : (1 + h) ^ n = b := by
        have h1h : 1 + h = b ^ ((1 : ℝ) / n) := by ring
        rw [h1h, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        have : (1 : ℝ) / n * n = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [hpow] at hbern
      have hle : h ≤ (b - 1) / n := (le_div_iff₀ hnR).mpr (by linarith)
      linarith
    have hup : Tendsto (fun n : ℕ => 1 + (b - 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := b - 1)).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hbound n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hbound n hn).2
  rcases lt_trichotomy a 1 with hlt | rfl | hgt1
  · have hinv : 1 < a⁻¹ := one_lt_inv₀ ha |>.mpr hlt
    have h1 := (hgt a⁻¹ hinv).inv₀ (by norm_num)
    refine (by simpa using h1 : Tendsto (fun n : ℕ => (a⁻¹ ^ ((1 : ℝ) / n))⁻¹) atTop (nhds 1)).congr fun n => ?_
    rw [Real.inv_rpow ha.le, inv_inv]
  · simp
  · exact hgt a hgt1

/-- Limite notevole: per ogni `a : ℝ`, `aⁿ / n! → 0` (da `limite_potenza_lt_one`). -/
theorem limite_potenza_su_fattoriale (a : ℝ) :
    Tendsto (fun n : ℕ => a ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
  by_cases h0 : a = 0
  · subst h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt hn]
  · obtain ⟨k, hk⟩ := proprieta_archimedea |a|
    have hk_pos : (0 : ℝ) < k := lt_trans (abs_pos.mpr h0) hk
    set r : ℝ := |a| / k
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt : r < 1 := (div_lt_one hk_pos).mpr hk
    have hbound : ∀ m : ℕ, |a| ^ (k + m) / ((k + m).factorial : ℝ) ≤
        (|a| ^ k / (k.factorial : ℝ)) * r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        have hstep : |a| / ((k + j + 1 : ℕ) : ℝ) ≤ r := by
          apply div_le_div_of_nonneg_left (abs_nonneg a) hk_pos
          push_cast; linarith
        calc |a| ^ (k + (j + 1)) / ((k + (j + 1)).factorial : ℝ)
            = (|a| ^ (k + j) / ((k + j).factorial : ℝ)) *
                (|a| / ((k + j + 1 : ℕ) : ℝ)) := by
              rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ, Nat.factorial_succ]
              push_cast; field_simp
          _ ≤ ((|a| ^ k / (k.factorial : ℝ)) * r ^ j) * r := by
              apply mul_le_mul ih hstep (by positivity) (by positivity)
          _ = (|a| ^ k / (k.factorial : ℝ)) * r ^ (j + 1) := by ring
    have hr_tend : Tendsto (fun n : ℕ => (|a| ^ k / (k.factorial : ℝ)) * (r ^ (n - k)))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
        limite_potenza_lt_one (by rwa [abs_of_nonneg hr_nonneg])
      have hshift : Tendsto (fun n : ℕ => r ^ (n - k)) atTop (nhds 0) :=
        hpow.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩)
      simpa using (tendsto_const_nhds (x := |a| ^ k / (k.factorial : ℝ))).mul hshift
    have habs : Tendsto (fun n : ℕ => |a ^ n / (n.factorial : ℝ)|) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tend ?_ ?_
      · filter_upwards with n using abs_nonneg _
      · filter_upwards [eventually_ge_atTop k] with n hn
        have : |a ^ n / (n.factorial : ℝ)| = |a| ^ n / (n.factorial : ℝ) := by
          rw [abs_div, abs_pow, abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        rw [this]
        have := hbound (n - k)
        rwa [Nat.add_sub_cancel' hn] at this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using habs)

end Analisi1
