import Analisi1.Sez4.N28_Wronskiano

/-!
# Nodo 29 · Soluzioni forzate `y_p = x^μ q(x) e^(γx)` per EDO lineari del 2° ordine

Dipende da: `N28_Wronskiano`.
Per l'EDO lineare a coefficienti costanti `a y'' + b y' + c y = P(x) e^(γ x)` (`a ≠ 0`):
1. `soluzione_generale_forzata`: combinando una soluzione particolare `y_p` con una base
   `y₁, y₂` dell'omogenea (`W(x₀) ≠ 0`, via `N28_Wronskiano`), ogni soluzione si scrive in
   modo unico come `y = y_p + c₁ y₁ + c₂ y₂`.
2. `esiste_soluzione_forzata`: per ogni polinomio `P : ℝ[X]` e ogni `γ : ℝ`,
   esiste un polinomio `q : ℝ[X]` tale che `y_p(x) = x^μ * q.eval x * exp(γ * x)`
   risolve `a y_p''(x) + b y_p'(x) + c y_p(x) = P.eval x * exp(γ * x)` su tutto `ℝ`,
   dove `μ ∈ {0, 1, 2}` è la molteplicità di `γ` come radice del polinomio caratteristico
   `a r² + b r + c`.
-/

open Set Polynomial Finset

namespace Analisi1

/-- Principio di sovrapposizione per `a y'' + b y' + c y = f(x)` (`a ≠ 0`):
se `y_p` è soluzione particolare e `y₁, y₂` formano una base dell'omogenea (`W(x₀) ≠ 0`),
ogni soluzione si scrive in modo unico come `y = y_p + c₁ y₁ + c₂ y₂`. -/
theorem soluzione_generale_forzata {a b c : ℝ} (ha : a ≠ 0) {f y₁ y₁' y₂ y₂' yp yp' y y' : ℝ → ℝ}
    {t₁ t₂ x₀ : ℝ}
    (h₁ : SolOmogenea2 (fun _ => b / a) (fun _ => c / a) y₁ y₁' t₁ t₂)
    (h₂ : SolOmogenea2 (fun _ => b / a) (fun _ => c / a) y₂ y₂' t₁ t₂)
    (hp : ∀ x ∈ Icc t₁ t₂, HasDerivAt yp (yp' x) x ∧
      HasDerivAt yp' ((f x - b * yp' x - c * yp x) / a) x)
    (hy : ∀ x ∈ Icc t₁ t₂, HasDerivAt y (y' x) x ∧
      HasDerivAt y' ((f x - b * y' x - c * y x) / a) x)
    (hx₀ : x₀ ∈ Icc t₁ t₂)
    (hW : wronskiano y₁ y₁' y₂ y₂' x₀ ≠ 0) :
    ∃! k : ℝ × ℝ, ∀ x ∈ Icc t₁ t₂,
      y x = yp x + k.1 * y₁ x + k.2 * y₂ x ∧
      y' x = yp' x + k.1 * y₁' x + k.2 * y₂' x := by
  have hdiff : SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
      (fun x => y x - yp x) (fun x => y' x - yp' x) t₁ t₂ := by
    intro x hx
    obtain ⟨hdy, hdy'⟩ := hy x hx
    obtain ⟨hdp, hdp'⟩ := hp x hx
    refine ⟨hdy.sub hdp, (hdy'.sub hdp').congr_deriv ?_⟩
    field_simp; ring
  have hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ x ∈ Icc t₁ t₂, |b / a| ≤ P :=
    ⟨|b / a|, abs_nonneg _, fun _ _ => le_rfl⟩
  have hQ : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x ∈ Icc t₁ t₂, |c / a| ≤ Q :=
    ⟨|c / a|, abs_nonneg _, fun _ _ => le_rfl⟩
  obtain ⟨k, hk, huniq⟩ := wronskiano_base_soluzioni hP hQ h₁ h₂ hdiff hx₀ hW
  refine ⟨k, fun x hx => ⟨by linarith [(hk x hx).1], by linarith [(hk x hx).2]⟩, ?_⟩
  intro k' hk'
  exact huniq k' fun x hx => ⟨by linarith [(hk' x hx).1], by linarith [(hk' x hx).2]⟩

/-- Operatore differenziale polinomiale coniugato da `e^(γx)`:
`L_γ(u) = a u'' + (2 a γ + b) u' + (a γ² + b γ + c) u`. -/
noncomputable def opCaratt (a b c γ : ℝ) (u : ℝ[X]) : ℝ[X] :=
  C a * u.derivative.derivative + C (2 * a * γ + b) * u.derivative +
    C (a * γ ^ 2 + b * γ + c) * u

lemma opCaratt_zero (a b c γ : ℝ) : opCaratt a b c γ 0 = 0 := by
  simp [opCaratt]

lemma opCaratt_add (a b c γ : ℝ) (u v : ℝ[X]) :
    opCaratt a b c γ (u + v) = opCaratt a b c γ u + opCaratt a b c γ v := by
  simp only [opCaratt, derivative_add]; ring

lemma opCaratt_smul (a b c γ k : ℝ) (u : ℝ[X]) :
    opCaratt a b c γ (C k * u) = C k * opCaratt a b c γ u := by
  simp only [opCaratt, derivative_C_mul]; ring

lemma opCaratt_sum {ι : Type*} (a b c γ : ℝ) (s : Finset ι) (g : ι → ℝ[X]) :
    opCaratt a b c γ (∑ i ∈ s, g i) = ∑ i ∈ s, opCaratt a b c γ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opCaratt_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, opCaratt_add, ih]

/-- La funzione `y(x) = u(x) * e^(γx)` risolve `a y'' + b y' + c y = (L_γ u)(x) * e^(γx)`. -/
lemma operatore_esponenziale {a b c γ : ℝ} (ha : a ≠ 0) (u : ℝ[X]) (x : ℝ) :
    let y : ℝ → ℝ := fun t => u.eval t * Real.exp (γ * t)
    let y' : ℝ → ℝ := fun t => (u.derivative.eval t + γ * u.eval t) * Real.exp (γ * t)
    HasDerivAt y (y' x) x ∧
    HasDerivAt y'
      (((opCaratt a b c γ u).eval x * Real.exp (γ * x) - b * y' x - c * y x) / a) x := by
  have hexp : HasDerivAt (fun t => Real.exp (γ * t)) (γ * Real.exp (γ * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul γ).exp
  constructor
  · refine ((u.hasDerivAt x).mul hexp).congr_deriv ?_; ring
  · have hpoly : HasDerivAt (fun t => u.derivative.eval t + γ * u.eval t)
        (u.derivative.derivative.eval x + γ * u.derivative.eval x) x :=
      (u.derivative.hasDerivAt x).add ((u.hasDerivAt x).const_mul γ)
    refine (hpoly.mul hexp).congr_deriv ?_
    simp only [opCaratt, eval_add, eval_mul, eval_C]
    field_simp
    ring

/-- Decomposizione di un polinomio con `coeff i = 0` per `i ≥ d` in somma di monomi. -/
private lemma eq_sum_range_of_coeff_zero {R : ℝ[X]} {d : ℕ} (h : ∀ i, d ≤ i → R.coeff i = 0) :
    R = ∑ i ∈ Finset.range d, C (R.coeff i) * X ^ i := by
  ext i
  have hsum_coeff : ∀ s : Finset ℕ,
      (∑ j ∈ s, C (R.coeff j) * X ^ j).coeff i = ∑ j ∈ s, (C (R.coeff j) * X ^ j).coeff i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_coeff]
  by_cases hi : i < d
  · rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · intro hm; simp [hi] at hm
  · rw [h i (by omega), Finset.sum_eq_zero]
    intro j hj
    simp [coeff_C_mul, coeff_X_pow, show i ≠ j by have := Finset.mem_range.mp hj; omega]

/-- Molteplicità algebrica `μ ∈ {0, 1, 2}` di `γ` come radice del polinomio caratteristico
`a r² + b r + c` (con `a ≠ 0`). -/
noncomputable def molteplicitaCaratt (a b c γ : ℝ) : ℕ :=
  if a * γ ^ 2 + b * γ + c ≠ 0 then 0
  else if 2 * a * γ + b ≠ 0 then 1
  else 2

/-- Lemma ausiliario sul grado di una combinazione lineare finita di polinomi. -/
private lemma natDegree_sum_C_mul_le {s : Finset ℕ} {coeff : ℕ → ℝ} {qs : ℕ → ℝ[X]} {D : ℕ}
    (hdeg : ∀ i ∈ s, (qs i).natDegree ≤ D) :
    (∑ i ∈ s, C (coeff i) * qs i).natDegree ≤ D := by
  classical
  refine le_trans (Polynomial.natDegree_sum_le s _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg i hi)

/-- Riduzione generale da una famiglia di soluzioni per ogni monomio `X^d` (con `deg q ≤ d`)
a una soluzione per qualsiasi polinomio `P : ℝ[X]` con `deg q ≤ deg P`. -/
private lemma lift_monomials_to_poly {a b c γ : ℝ} (μ : ℕ)
    (hmon : ∀ d : ℕ, ∃ q : ℝ[X], q.natDegree ≤ d ∧ opCaratt a b c γ (X ^ μ * q) = X ^ d)
    (P : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ P.natDegree ∧ opCaratt a b c γ (X ^ μ * q) = P := by
  choose qs hdeg hqs using hmon
  let q : ℝ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * qs i
  refine ⟨q, ?_, ?_⟩
  · exact natDegree_sum_C_mul_le fun i hi =>
      le_trans (hdeg i) (by have := Finset.mem_range.mp hi; omega)
  · have hmul : X ^ μ * q = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * (X ^ μ * qs i) := by
      simp only [q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, opCaratt_sum]
    calc ∑ i ∈ Finset.range (P.natDegree + 1), opCaratt a b c γ (C (P.coeff i) * (X ^ μ * qs i))
        = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i := by
          refine Finset.sum_congr rfl fun i _ => by rw [opCaratt_smul, hqs]
      _ = P := (eq_sum_range_of_coeff_zero fun i hi => P.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Coefficiente `i`-esimo della derivata `k`-esima di `X^n` quando `n ≤ i` si annulla per `k ≥ 1`. -/
private lemma coeff_deriv_X_pow_ge (n i : ℕ) (hi : n ≤ i) :
    ((X : ℝ[X]) ^ n).derivative.coeff i = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [derivative_X_pow, coeff_C_mul, coeff_X_pow]
    split_ifs with h <;> [omega; ring]

private lemma coeff_deriv2_X_pow_ge (n i : ℕ) (hi : n ≤ i) :
    ((X : ℝ[X]) ^ n).derivative.derivative.coeff i = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [derivative_X_pow, derivative_C_mul, Nat.add_sub_cancel]
    rw [coeff_C_mul, coeff_deriv_X_pow_ge m i (by omega), mul_zero]

/-- Teorema di suriettività per l'operatore caratteristico nei 3 casi `μ = 0, 1, 2`,
con controllo ottimale del grado `q.natDegree ≤ P.natDegree`. -/
theorem esiste_polinomio_forzata {a b c γ : ℝ} (ha : a ≠ 0) (P : ℝ[X]) :
    ((a * γ ^ 2 + b * γ + c ≠ 0) →
      ∃ q : ℝ[X], q.natDegree ≤ P.natDegree ∧ opCaratt a b c γ (X ^ 0 * q) = P) ∧
    ((a * γ ^ 2 + b * γ + c = 0) → (2 * a * γ + b ≠ 0) →
      ∃ q : ℝ[X], q.natDegree ≤ P.natDegree ∧ opCaratt a b c γ (X ^ 1 * q) = P) ∧
    ((a * γ ^ 2 + b * γ + c = 0) → (2 * a * γ + b = 0) →
      ∃ q : ℝ[X], q.natDegree ≤ P.natDegree ∧ opCaratt a b c γ (X ^ 2 * q) = P) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Caso μ = 0: α = aγ² + bγ + c ≠ 0
    intro hα
    refine lift_monomials_to_poly 0 (fun d => ?_) P
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      set α : ℝ := a * γ ^ 2 + b * γ + c
      let R : ℝ[X] := X ^ d - C α⁻¹ * opCaratt a b c γ (X ^ d)
      have hR_zero : ∀ i, d ≤ i → R.coeff i = 0 := by
        intro i hi
        simp only [R, opCaratt, coeff_sub, coeff_C_mul, coeff_add,
          coeff_deriv_X_pow_ge d i hi, coeff_deriv2_X_pow_ge d i hi, mul_zero, zero_add]
        rw [coeff_X_pow]
        split_ifs with heq
        · field_simp; ring
        · ring
      have hR_eq := eq_sum_range_of_coeff_zero hR_zero
      have hterm : ∀ i : ℕ, ∃ qi : ℝ[X], i < d → qi.natDegree ≤ i ∧ opCaratt a b c γ qi = X ^ i := by
        intro i
        by_cases hi : i < d
        · obtain ⟨qi, hdeg, hqi⟩ := ih i hi
          exact ⟨qi, fun _ => ⟨hdeg, by simpa using hqi⟩⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose qs hqs using hterm
      let qR : ℝ[X] := ∑ i ∈ Finset.range d, C (R.coeff i) * qs i
      have hqR_deg : qR.natDegree ≤ d :=
        natDegree_sum_C_mul_le fun i hi =>
          le_trans (hqs i (Finset.mem_range.mp hi)).1 (le_of_lt (Finset.mem_range.mp hi))
      have hqR : opCaratt a b c γ qR = R := by
        rw [opCaratt_sum]
        conv_rhs => rw [hR_eq]
        refine Finset.sum_congr rfl fun i hi => by
          rw [opCaratt_smul, (hqs i (Finset.mem_range.mp hi)).2]
      refine ⟨C α⁻¹ * X ^ d + qR, ?_, ?_⟩
      · exact Polynomial.natDegree_add_le_of_degree_le
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) hqR_deg
      · simp only [pow_zero, one_mul, opCaratt_add, opCaratt_smul, hqR, R]
        ring
  · -- Caso μ = 1: α = 0, β = 2aγ + b ≠ 0
    intro hα hβ
    refine lift_monomials_to_poly 1 (fun d => ?_) P
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      set β : ℝ := 2 * a * γ + b
      set lead : ℝ := β * ((d + 1 : ℕ) : ℝ)
      have hlead : lead ≠ 0 := mul_ne_zero hβ (by positivity)
      let R : ℝ[X] := X ^ d - C lead⁻¹ * opCaratt a b c γ (X ^ (d + 1))
      have hR_zero : ∀ i, d ≤ i → R.coeff i = 0 := by
        intro i hi
        simp only [R, opCaratt, hα, C_0, zero_mul, add_zero, coeff_sub, coeff_C_mul, coeff_add]
        have hd2 : ((X : ℝ[X]) ^ (d + 1)).derivative.derivative.coeff i = 0 := by
          rw [derivative_X_pow, derivative_C_mul, Nat.add_sub_cancel, coeff_C_mul,
            coeff_deriv_X_pow_ge d i hi, mul_zero]
        rw [hd2, mul_zero, zero_add, derivative_X_pow, Nat.add_sub_cancel,
          coeff_C_mul, coeff_X_pow]
        split_ifs with heq
        · simp only [lead]; field_simp; ring
        · ring
      have hR_eq := eq_sum_range_of_coeff_zero hR_zero
      have hterm : ∀ i : ℕ, ∃ qi : ℝ[X],
          i < d → qi.natDegree ≤ i ∧ opCaratt a b c γ (X ^ 1 * qi) = X ^ i := by
        intro i
        by_cases hi : i < d
        · obtain ⟨qi, hdeg, hqi⟩ := ih i hi
          exact ⟨qi, fun _ => ⟨hdeg, hqi⟩⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose qs hqs using hterm
      let qR : ℝ[X] := ∑ i ∈ Finset.range d, C (R.coeff i) * qs i
      have hqR_deg : qR.natDegree ≤ d :=
        natDegree_sum_C_mul_le fun i hi =>
          le_trans (hqs i (Finset.mem_range.mp hi)).1 (le_of_lt (Finset.mem_range.mp hi))
      have hqR : opCaratt a b c γ (X ^ 1 * qR) = R := by
        have hmul : X ^ 1 * qR = ∑ i ∈ Finset.range d, C (R.coeff i) * (X ^ 1 * qs i) := by
          simp only [qR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hmul, opCaratt_sum]
        conv_rhs => rw [hR_eq]
        refine Finset.sum_congr rfl fun i hi => by
          rw [opCaratt_smul, (hqs i (Finset.mem_range.mp hi)).2]
      refine ⟨C lead⁻¹ * X ^ d + qR, ?_, ?_⟩
      · exact Polynomial.natDegree_add_le_of_degree_le
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) hqR_deg
      · have hmul : X ^ 1 * (C lead⁻¹ * X ^ d + qR) = C lead⁻¹ * X ^ (d + 1) + X ^ 1 * qR := by ring
        rw [hmul, opCaratt_add, opCaratt_smul, hqR]
        simp only [R]; ring
  · -- Caso μ = 2: α = 0, β = 0 ⇒ L_γ(u) = a u''!
    intro hα hβ
    refine lift_monomials_to_poly 2 (fun d => ?_) P
    set lead : ℝ := a * ((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)
    have hlead : lead ≠ 0 := mul_ne_zero (mul_ne_zero ha (by positivity)) (by positivity)
    refine ⟨C lead⁻¹ * X ^ d, le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp), ?_⟩
    have hmul : X ^ 2 * (C lead⁻¹ * X ^ d) = C lead⁻¹ * X ^ (d + 2) := by ring
    rw [hmul, opCaratt_smul]
    simp only [opCaratt, hα, hβ, C_0, zero_mul, add_zero, derivative_X_pow, derivative_C_mul]
    rw [show d + 2 - 1 = d + 1 by omega, show d + 1 - 1 = d by omega]
    rw [show C a * (C ((d + 2 : ℕ) : ℝ) * (C ((d + 1 : ℕ) : ℝ) * X ^ d)) = C lead * X ^ d by
      simp only [lead, C_mul]; ring]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlead, C_1, one_mul]

/-- **Teorema principale delle soluzioni forzate**:
per ogni `a ≠ 0`, `b, c, γ : ℝ` e ogni polinomio `P : ℝ[X]`, posto
`μ = molteplicitaCaratt a b c γ ∈ {0, 1, 2}` (molteplicità di `γ` come radice di `a r² + b r + c`),
esiste un polinomio `q : ℝ[X]` di grado `q.natDegree ≤ P.natDegree` tale che
`y_p(x) = x^μ * q(x) * e^(γx)` risolve `a y_p''(x) + b y_p'(x) + c y_p(x) = P(x) * e^(γx)`
per ogni `x : ℝ`. -/
theorem esiste_soluzione_forzata {a b c γ : ℝ} (ha : a ≠ 0) (P : ℝ[X]) :
    let μ := molteplicitaCaratt a b c γ
    ∃ q : ℝ[X],
      q.natDegree ≤ P.natDegree ∧
      (∀ x : ℝ,
        let yp : ℝ → ℝ := fun t => t ^ μ * q.eval t * Real.exp (γ * t)
        let yp' : ℝ → ℝ := fun t =>
          ((X ^ μ * q).derivative.eval t + γ * (X ^ μ * q).eval t) * Real.exp (γ * t)
        HasDerivAt yp (yp' x) x ∧
        HasDerivAt yp'
          ((P.eval x * Real.exp (γ * x) - b * yp' x - c * yp x) / a) x) := by
  dsimp only
  obtain ⟨h0, h1, h2⟩ := esiste_polinomio_forzata (b := b) (c := c) (γ := γ) ha P
  by_cases hα : a * γ ^ 2 + b * γ + c = 0
  · by_cases hβ : 2 * a * γ + b = 0
    · obtain ⟨q, hdeg, hq⟩ := h2 hα hβ
      have hμ : molteplicitaCaratt a b c γ = 2 := by simp [molteplicitaCaratt, hα, hβ]
      refine ⟨q, hdeg, fun x => ?_⟩
      rw [hμ]
      have he := operatore_esponenziale (b := b) (c := c) (γ := γ) ha (X ^ 2 * q) x
      simpa [hq, mul_assoc] using he
    · obtain ⟨q, hdeg, hq⟩ := h1 hα hβ
      have hμ : molteplicitaCaratt a b c γ = 1 := by simp [molteplicitaCaratt, hα, hβ]
      refine ⟨q, hdeg, fun x => ?_⟩
      rw [hμ]
      have he := operatore_esponenziale (b := b) (c := c) (γ := γ) ha (X ^ 1 * q) x
      rw [show (X ^ 1 * q) = X * q by ring] at he hq
      have hq' : opCaratt a b c γ (X * q) = P := hq
      rw [hq'] at he
      simpa [mul_assoc] using he
  · obtain ⟨q, hdeg, hq⟩ := h0 hα
    have hμ : molteplicitaCaratt a b c γ = 0 := by simp [molteplicitaCaratt, hα]
    refine ⟨q, hdeg, fun x => ?_⟩
    rw [hμ]
    have he := operatore_esponenziale (b := b) (c := c) (γ := γ) ha (X ^ 0 * q) x
    rw [show (X ^ 0 * q) = q by ring] at he hq
    rw [hq] at he
    simpa [mul_assoc] using he

end Analisi1
