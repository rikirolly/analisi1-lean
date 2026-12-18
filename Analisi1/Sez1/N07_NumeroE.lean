import Analisi1.Sez1.N04_BernoulliLimiti
import Analisi1.Sez1.N05_MonotonaRegolare

/-!
# Nodo 7 · Esistenza e limite del numero di Nepero `e`

Dipende da: `N04_BernoulliLimiti`, `N05_MonotonaRegolare`.
Dimostriamo tramite la disuguaglianza di Bernoulli che:
- `a_n = (1 + 1/(n+1))^(n+1)` è crescente;
- `b_n = (1 + 1/(n+1))^(n+2)` è decrescente;
- quindi `a_n ≤ b_0 = 4`, e per regolarità delle monotone (`N05_MonotonaRegolare`) converge
  a un limite finito `L = e` (che coincide con `Real.exp 1`).
-/

open Filter Topology

namespace Analisi1

/-- La successione classica `(1 + 1/(n+1))^(n+1)` (indicizzata da `n ≥ 0`, così `n+1 ≥ 1`). -/
noncomputable def eSeq (n : ℕ) : ℝ :=
  (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)

/-- La successione maggiorante `(1 + 1/(n+1))^(n+2)`. -/
noncomputable def eUpper (n : ℕ) : ℝ :=
  (1 + 1 / ((n : ℝ) + 1)) ^ (n + 2)

/-- `eSeq` è strettamente crescente (dimostrazione via `disuguaglianza_bernoulli`). -/
theorem eSeq_monotone : Monotone eSeq := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold eSeq
  set k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by positivity
  have hk1 : 0 < k + 1 := by positivity
  have h1 : 1 + 1 / k = (k + 1) / k := by field_simp
  have h2 : 1 + 1 / (k + 1) = (k + 2) / (k + 1) := by field_simp; ring
  have hk_cast : ((n + 1 : ℕ) : ℝ) + 1 = k + 1 := by simp only [k]; push_cast; ring
  rw [hk_cast, h1, h2]
  have hpos_lhs : 0 < ((k + 1) / k) ^ (n + 1) := by positivity
  rw [← one_le_div hpos_lhs]
  have hratio : ((k + 2) / (k + 1)) ^ (n + 2) / ((k + 1) / k) ^ (n + 1) =
      (1 + (-1 / (k + 1) ^ 2)) ^ (n + 2) * ((k + 1) / k) := by
    have hbase : 1 + (-1 / (k + 1) ^ 2) = (k * (k + 2)) / (k + 1) ^ 2 := by
      field_simp; ring
    rw [hbase, div_pow, div_pow, div_pow, pow_succ (k + 2) (n + 1), pow_succ (k + 1) (n + 1)]
    rw [show ((k + 1) ^ 2) ^ (n + 2) = (k + 1) ^ (n + 2) * (k + 1) ^ (n + 2) by
      rw [← mul_pow]; congr 1; ring]
    rw [mul_pow, pow_succ k (n + 1), pow_succ (k + 1) (n + 1)]
    field_simp
    ring
  rw [hratio]
  have hx : -1 ≤ -1 / (k + 1) ^ 2 := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hbern := disuguaglianza_bernoulli hx (n + 2)
  have hcast : ((n + 2 : ℕ) : ℝ) = k + 1 := by
    simp only [k]; push_cast; ring
  rw [hcast] at hbern
  have hsimpl : 1 + (k + 1) * (-1 / (k + 1) ^ 2) = k / (k + 1) := by
    field_simp; ring
  rw [hsimpl] at hbern
  calc (1 : ℝ) = (k / (k + 1)) * ((k + 1) / k) := by field_simp
    _ ≤ (1 + (-1 / (k + 1) ^ 2)) ^ (n + 2) * ((k + 1) / k) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)

/-- `eUpper` è decrescente (dimostrazione via `disuguaglianza_bernoulli`). -/
theorem eUpper_antitone : Antitone eUpper := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold eUpper
  set k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by positivity
  have h1 : 1 + 1 / k = (k + 1) / k := by field_simp
  have h2 : 1 + 1 / (k + 1) = (k + 2) / (k + 1) := by field_simp; ring
  have hk_cast : ((n + 1 : ℕ) : ℝ) + 1 = k + 1 := by simp only [k]; push_cast; ring
  rw [hk_cast, h1, h2]
  have hpos_lhs : 0 < ((k + 2) / (k + 1)) ^ (n + 3) := by positivity
  rw [← one_le_div hpos_lhs]
  have hratio : ((k + 1) / k) ^ (n + 2) / ((k + 2) / (k + 1)) ^ (n + 3) =
      (1 + 1 / (k * (k + 2))) ^ (n + 3) * (k / (k + 1)) := by
    have hbase : 1 + 1 / (k * (k + 2)) = (k + 1) ^ 2 / (k * (k + 2)) := by
      field_simp; ring
    rw [hbase, div_pow, div_pow, div_pow,
      show ((k + 1) ^ 2) ^ (n + 3) = (k + 1) ^ (n + 3) * (k + 1) ^ (n + 3) by
        rw [← mul_pow]; congr 1; ring,
      mul_pow, pow_succ (k + 1) (n + 2), pow_succ k (n + 2)]
    field_simp
  rw [hratio]
  have hk2_pos : 0 < k + 2 := by linarith
  have hbern := disuguaglianza_bernoulli (x := 1 / (k * (k + 2))) (by
    have : 0 ≤ 1 / (k * (k + 2)) := by positivity
    linarith) (n + 3)
  have hcast : ((n + 3 : ℕ) : ℝ) = k + 2 := by
    simp only [k]; push_cast; ring
  rw [hcast] at hbern
  have hsimpl : 1 + (k + 2) * (1 / (k * (k + 2))) = (k + 1) / k := by
    field_simp
  rw [hsimpl] at hbern
  calc (1 : ℝ) = ((k + 1) / k) * (k / (k + 1)) := by field_simp
    _ ≤ (1 + 1 / (k * (k + 2))) ^ (n + 3) * (k / (k + 1)) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)

/-- `eSeq n ≤ eUpper n ≤ eUpper 0 = 4`. -/
theorem eSeq_le_four (n : ℕ) : eSeq n ≤ 4 := by
  have h1 : eSeq n ≤ eUpper n := by
    unfold eSeq eUpper
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (1 + 1 / ((n : ℝ) + 1)) (n + 1)]
    have hpos : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by positivity
    nlinarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  have h2 : eUpper n ≤ eUpper 0 := eUpper_antitone (Nat.zero_le n)
  have h0 : eUpper 0 = 4 := by unfold eUpper; norm_num
  linarith

/-- Esistenza del limite `e` per `(1 + 1/(n+1))^(n+1)` via `monotona_limitata_converge_sup`. -/
theorem esiste_limite_e :
    ∃ L : ℝ, 2 ≤ L ∧ L ≤ 4 ∧ Tendsto eSeq atTop (nhds L) := by
  have hbdd : BddAbove (Set.range eSeq) := ⟨4, by rintro _ ⟨n, rfl⟩; exact eSeq_le_four n⟩
  obtain ⟨L, hL, htend⟩ := monotona_limitata_converge_sup eSeq_monotone hbdd
  refine ⟨L, ?_, ?_, htend⟩
  · have h0 : eSeq 0 = 2 := by unfold eSeq; norm_num
    linarith [hL.1 ⟨0, rfl⟩]
  · exact hL.2 (by rintro _ ⟨n, rfl⟩; exact eSeq_le_four n)

/-- Identificazione: `(1 + 1/(n+1))^(n+1) → Real.exp 1`. -/
theorem eSeq_tendsto_exp_one : Tendsto eSeq atTop (nhds (Real.exp 1)) := by
  obtain ⟨L, _, _, hL⟩ := esiste_limite_e
  have hlow : ∀ n : ℕ, eSeq n ≤ Real.exp 1 := by
    intro n
    unfold eSeq
    have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) + 1))]
    calc (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)
        ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          congr 1; push_cast; field_simp
  have hup : ∀ n : ℕ, Real.exp 1 ≤ eUpper n := by
    intro n
    unfold eUpper
    set k : ℝ := (n : ℝ) + 1
    have hk : 0 < k := by positivity
    have h1 : 1 - 1 / (k + 1) ≤ Real.exp (-1 / (k + 1)) := by
      have := Real.add_one_le_exp (-1 / (k + 1))
      linarith [show -1 / (k + 1) + 1 = 1 - 1 / (k + 1) by ring]
    have hinv : Real.exp (1 / (k + 1)) ≤ (k + 1) / k := by
      have hlhs : 1 - 1 / (k + 1) = k / (k + 1) := by field_simp; ring
      rw [hlhs] at h1
      have hpos : 0 < k / (k + 1) := by positivity
      have := inv_anti₀ hpos h1
      rw [inv_div, show -1 / (k + 1) = -(1 / (k + 1)) by ring, Real.exp_neg, inv_inv] at this
      exact this
    have h2 : Real.exp 1 ≤ (1 + 1 / k) ^ (n + 1) * (1 + 1 / k) := by
      have he : Real.exp (1 / (k + 1)) ≤ 1 + 1 / k := by
        simpa [show (k + 1) / k = 1 + 1 / k by field_simp] using hinv
      calc Real.exp 1
          = (Real.exp (1 / (k + 1))) ^ (n + 2) := by
            rw [← Real.exp_nat_mul]; congr 1
            have : ((n + 2 : ℕ) : ℝ) = k + 1 := by simp only [k]; push_cast; ring
            rw [this]; field_simp
        _ ≤ (1 + 1 / k) ^ (n + 2) := pow_le_pow_left₀ (by positivity) he _
        _ = (1 + 1 / k) ^ (n + 1) * (1 + 1 / k) := by rw [pow_succ]
    simpa [pow_succ] using h2
  have hdiff : Tendsto (fun n : ℕ => eUpper n - eSeq n) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards with n
      unfold eUpper eSeq
      rw [pow_succ]
      have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by positivity
      nlinarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    · filter_upwards with n
      have hsub : eUpper n - eSeq n = eSeq n / ((n : ℝ) + 1) := by
        unfold eUpper eSeq; rw [pow_succ]; ring
      rw [hsub]
      exact div_le_div_of_nonneg_right (eSeq_le_four n) (by positivity)
  have hU : Tendsto eUpper atTop (nhds L) := by
    have := hdiff.add hL
    simpa using this.congr (fun n => by ring)
  have hL_le : L ≤ Real.exp 1 := le_of_tendsto_of_tendsto hL tendsto_const_nhds (Eventually.of_forall hlow)
  have hle_L : Real.exp 1 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hU (Eventually.of_forall hup)
  have heq : L = Real.exp 1 := le_antisymm hL_le hle_L
  rwa [← heq]

end Analisi1
