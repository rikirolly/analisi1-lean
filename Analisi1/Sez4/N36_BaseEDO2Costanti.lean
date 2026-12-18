import Analisi1.Sez4.N28_Wronskiano

/-!
# Nodo 36 · Integrale generale EDO del 2° ordine a coeff. costanti (i 3 casi di `Δ`)

Dipende da: `N28_Wronskiano` (`SolOmogenea2`, `wronskiano`, `wronskiano_base_soluzioni`).
Per l'equazione omogenea a coefficienti costanti `a y'' + b y' + c y = 0` (`a ≠ 0`),
posto il discriminante `Δ = b² - 4 a c`, costruiamo esplicitamente la base `(y₁, y₂)`
e verifichiamo `W(x₀) ≠ 0`, ottenendo la rappresentazione unica di ogni soluzione nei 3 casi:
1. `Δ > 0`: `y₁(x) = e^{r₁ x}`, `y₂(x) = e^{r₂ x}` con `r₁ ≠ r₂` radici reali;
2. `Δ = 0`: `y₁(x) = e^{r x}`, `y₂(x) = x e^{r x}` con `r = -b / (2a)`;
3. `Δ < 0`: `y₁(x) = e^{α x} cos(β x)`, `y₂(x) = e^{α x} sin(β x)` con `α = -b/(2a)`, `β = √(-Δ)/(2a)`,
   mostrando anche come nascono da `Re(e^{(α + iβ)x})` e `Im(e^{(α + iβ)x})` (perché la `i` sparisce).
-/

open Set

namespace Analisi1

/-- Caso `Δ > 0` (`b² - 4 a c > 0`): le radici reali distinte `r₁, r₂` forniscono la base
`(e^{r₁ x}, e^{r₂ x})` con wronskiano non nullo; ogni soluzione su `[t₁, t₂]` è combinazione
lineare unica `c₁ e^{r₁ x} + c₂ e^{r₂ x}`. -/
theorem edo2_base_delta_pos {a b c t₁ t₂ x₀ : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < b ^ 2 - 4 * a * c) (hx₀ : x₀ ∈ Icc t₁ t₂)
    {y y' : ℝ → ℝ} (hy : SolOmogenea2 (fun _ => b / a) (fun _ => c / a) y y' t₁ t₂) :
    let r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    let r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    ∃! k : ℝ × ℝ, ∀ x ∈ Icc t₁ t₂,
      y x = k.1 * Real.exp (r₁ * x) + k.2 * Real.exp (r₂ * x) ∧
      y' x = k.1 * (r₁ * Real.exp (r₁ * x)) + k.2 * (r₂ * Real.exp (r₂ * x)) := by
  dsimp only
  set s : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hΔ.le
  set r₁ : ℝ := (-b + s) / (2 * a)
  set r₂ : ℝ := (-b - s) / (2 * a)
  have hr1 : a * r₁ ^ 2 + b * r₁ + c = 0 := by
    simp only [r₁]; field_simp; nlinarith [hs_sq]
  have hr2 : a * r₂ ^ 2 + b * r₂ + c = 0 := by
    simp only [r₂]; field_simp; nlinarith [hs_sq]
  have hsol : ∀ r : ℝ, a * r ^ 2 + b * r + c = 0 →
      SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
        (fun x => Real.exp (r * x)) (fun x => r * Real.exp (r * x)) t₁ t₂ := by
    intro r hr x _
    have hexp : HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
    refine ⟨hexp, (hexp.const_mul r).congr_deriv ?_⟩
    have hdiv : r ^ 2 = -(b / a) * r - c / a := by field_simp; linarith
    calc r * (r * Real.exp (r * x)) = r ^ 2 * Real.exp (r * x) := by ring
      _ = (-(b / a) * r - c / a) * Real.exp (r * x) := by rw [hdiv]
      _ = -(b / a) * (r * Real.exp (r * x)) - c / a * Real.exp (r * x) := by ring
  have hW : wronskiano (fun x => Real.exp (r₁ * x)) (fun x => r₁ * Real.exp (r₁ * x))
      (fun x => Real.exp (r₂ * x)) (fun x => r₂ * Real.exp (r₂ * x)) x₀ ≠ 0 := by
    unfold wronskiano
    have hfact : Real.exp (r₁ * x₀) * (r₂ * Real.exp (r₂ * x₀)) -
        r₁ * Real.exp (r₁ * x₀) * Real.exp (r₂ * x₀) =
        (r₂ - r₁) * (Real.exp (r₁ * x₀) * Real.exp (r₂ * x₀)) := by ring
    rw [hfact]
    have hdiff : r₂ - r₁ ≠ 0 := by
      simp only [r₁, r₂]
      have hne : -s / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs_pos.ne') ha
      have heq : (-b - s) / (2 * a) - (-b + s) / (2 * a) = -s / a := by field_simp; ring
      rwa [heq]
    exact mul_ne_zero hdiff (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
  exact wronskiano_base_soluzioni
    ⟨|b / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    ⟨|c / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    (hsol r₁ hr1) (hsol r₂ hr2) hy hx₀ hW

/-- Caso `Δ = 0` (`b² - 4 a c = 0`): la radice doppia `r = -b / (2a)` fornisce la base
`(e^{r x}, x e^{r x})` con `W(x₀) = e^{2 r x₀} ≠ 0`; ogni soluzione su `[t₁, t₂]` è
combinazione lineare unica `(c₁ + c₂ x) e^{r x}`. -/
theorem edo2_base_delta_zero {a b c t₁ t₂ x₀ : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 - 4 * a * c = 0) (hx₀ : x₀ ∈ Icc t₁ t₂)
    {y y' : ℝ → ℝ} (hy : SolOmogenea2 (fun _ => b / a) (fun _ => c / a) y y' t₁ t₂) :
    let r : ℝ := -b / (2 * a)
    ∃! k : ℝ × ℝ, ∀ x ∈ Icc t₁ t₂,
      y x = k.1 * Real.exp (r * x) + k.2 * (x * Real.exp (r * x)) ∧
      y' x = k.1 * (r * Real.exp (r * x)) + k.2 * ((1 + r * x) * Real.exp (r * x)) := by
  dsimp only
  set r : ℝ := -b / (2 * a)
  have hr1 : 2 * a * r + b = 0 := by simp only [r]; field_simp; ring
  have hr0 : a * r ^ 2 + b * r + c = 0 := by simp only [r]; field_simp; linarith
  have h1 : SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
      (fun x => Real.exp (r * x)) (fun x => r * Real.exp (r * x)) t₁ t₂ := by
    intro x _
    have hexp : HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
    refine ⟨hexp, (hexp.const_mul r).congr_deriv ?_⟩
    have hdiv : r ^ 2 = -(b / a) * r - c / a := by field_simp; linarith
    calc r * (r * Real.exp (r * x)) = r ^ 2 * Real.exp (r * x) := by ring
      _ = (-(b / a) * r - c / a) * Real.exp (r * x) := by rw [hdiv]
      _ = -(b / a) * (r * Real.exp (r * x)) - c / a * Real.exp (r * x) := by ring
  have h2 : SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
      (fun x => x * Real.exp (r * x)) (fun x => (1 + r * x) * Real.exp (r * x)) t₁ t₂ := by
    intro x _
    have hexp : HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
    have hlin : HasDerivAt (fun t => 1 + r * t) r x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul r)).congr_deriv (by ring)
    refine ⟨((hasDerivAt_id x).mul hexp).congr_deriv (by dsimp; ring), (hlin.mul hexp).congr_deriv ?_⟩
    have h2r : 2 * r = -(b / a) := by field_simp; linarith
    have hr2 : r ^ 2 = -(b / a) * r - c / a := by field_simp; linarith
    calc r * Real.exp (r * x) + (1 + r * x) * (r * Real.exp (r * x))
        = (2 * r + r ^ 2 * x) * Real.exp (r * x) := by ring
      _ = (-(b / a) + (-(b / a) * r - c / a) * x) * Real.exp (r * x) := by rw [h2r, hr2]
      _ = -(b / a) * ((1 + r * x) * Real.exp (r * x)) - c / a * (x * Real.exp (r * x)) := by ring
  have hW : wronskiano (fun x => Real.exp (r * x)) (fun x => r * Real.exp (r * x))
      (fun x => x * Real.exp (r * x)) (fun x => (1 + r * x) * Real.exp (r * x)) x₀ ≠ 0 := by
    unfold wronskiano
    have hsimpl : Real.exp (r * x₀) * ((1 + r * x₀) * Real.exp (r * x₀)) -
        r * Real.exp (r * x₀) * (x₀ * Real.exp (r * x₀)) =
        Real.exp (r * x₀) * Real.exp (r * x₀) := by ring
    rw [hsimpl]
    exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  exact wronskiano_base_soluzioni
    ⟨|b / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    ⟨|c / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    h1 h2 hy hx₀ hW

/-- Caso `Δ < 0` (`b² - 4 a c < 0`): posto `α = -b/(2a)` e `β = √(4ac - b²)/(2a) ≠ 0`,
la base reale `(e^{α x} cos(β x), e^{α x} sin(β x))` ha wronskiano `β e^{2 α x₀} ≠ 0`,
e ogni soluzione reale su `[t₁, t₂]` è combinazione lineare unica di queste due funzioni. -/
theorem edo2_base_delta_neg {a b c t₁ t₂ x₀ : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 - 4 * a * c < 0) (hx₀ : x₀ ∈ Icc t₁ t₂)
    {y y' : ℝ → ℝ} (hy : SolOmogenea2 (fun _ => b / a) (fun _ => c / a) y y' t₁ t₂) :
    let α : ℝ := -b / (2 * a)
    let β : ℝ := Real.sqrt (4 * a * c - b ^ 2) / (2 * a)
    ∃! k : ℝ × ℝ, ∀ x ∈ Icc t₁ t₂,
      y x = k.1 * (Real.exp (α * x) * Real.cos (β * x)) +
            k.2 * (Real.exp (α * x) * Real.sin (β * x)) ∧
      y' x = k.1 * (Real.exp (α * x) * (α * Real.cos (β * x) - β * Real.sin (β * x))) +
             k.2 * (Real.exp (α * x) * (α * Real.sin (β * x) + β * Real.cos (β * x))) := by
  dsimp only
  set s : ℝ := Real.sqrt (4 * a * c - b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
  set α : ℝ := -b / (2 * a)
  set β : ℝ := s / (2 * a)
  have hβ_ne : β ≠ 0 := div_ne_zero hs_pos.ne' (mul_ne_zero two_ne_zero ha)
  have hrel1 : 2 * α = -(b / a) := by simp only [α]; field_simp
  have hrel2 : α ^ 2 + β ^ 2 = c / a := by
    simp only [α, β]
    rw [div_pow, div_pow, ← add_div, neg_sq, hs_sq]
    field_simp
    ring
  have h1 : SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
      (fun x => Real.exp (α * x) * Real.cos (β * x))
      (fun x => Real.exp (α * x) * (α * Real.cos (β * x) - β * Real.sin (β * x))) t₁ t₂ := by
    intro x _
    have hexp : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).cos
    have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).sin
    constructor
    · refine (hexp.mul hcos).congr_deriv ?_; ring
    · have hcomb : HasDerivAt (fun t => α * Real.cos (β * t) - β * Real.sin (β * t))
          (α * (-Real.sin (β * x) * β) - β * (Real.cos (β * x) * β)) x :=
        (hcos.const_mul α).sub (hsin.const_mul β)
      refine (hexp.mul hcomb).congr_deriv ?_
      have hα2 : α ^ 2 - β ^ 2 = -(b / a) * α - c / a := by rw [← hrel1, ← hrel2]; ring
      calc α * Real.exp (α * x) * (α * Real.cos (β * x) - β * Real.sin (β * x)) +
            Real.exp (α * x) * (α * (-Real.sin (β * x) * β) - β * (Real.cos (β * x) * β))
          = Real.exp (α * x) * ((α ^ 2 - β ^ 2) * Real.cos (β * x) - (2 * α) * β * Real.sin (β * x)) := by ring
        _ = Real.exp (α * x) * ((-(b / a) * α - c / a) * Real.cos (β * x) - (-(b / a)) * β * Real.sin (β * x)) := by
            rw [hα2, hrel1]
        _ = -(b / a) * (Real.exp (α * x) * (α * Real.cos (β * x) - β * Real.sin (β * x))) -
            c / a * (Real.exp (α * x) * Real.cos (β * x)) := by ring
  have h2 : SolOmogenea2 (fun _ => b / a) (fun _ => c / a)
      (fun x => Real.exp (α * x) * Real.sin (β * x))
      (fun x => Real.exp (α * x) * (α * Real.sin (β * x) + β * Real.cos (β * x))) t₁ t₂ := by
    intro x _
    have hexp : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul α).exp
    have hcos : HasDerivAt (fun t => Real.cos (β * t)) (-Real.sin (β * x) * β) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).cos
    have hsin : HasDerivAt (fun t => Real.sin (β * t)) (Real.cos (β * x) * β) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul β).sin
    constructor
    · refine (hexp.mul hsin).congr_deriv ?_; ring
    · have hcomb : HasDerivAt (fun t => α * Real.sin (β * t) + β * Real.cos (β * t))
          (α * (Real.cos (β * x) * β) + β * (-Real.sin (β * x) * β)) x :=
        (hsin.const_mul α).add (hcos.const_mul β)
      refine (hexp.mul hcomb).congr_deriv ?_
      have hα2 : α ^ 2 - β ^ 2 = -(b / a) * α - c / a := by rw [← hrel1, ← hrel2]; ring
      calc α * Real.exp (α * x) * (α * Real.sin (β * x) + β * Real.cos (β * x)) +
            Real.exp (α * x) * (α * (Real.cos (β * x) * β) + β * (-Real.sin (β * x) * β))
          = Real.exp (α * x) * ((α ^ 2 - β ^ 2) * Real.sin (β * x) + (2 * α) * β * Real.cos (β * x)) := by ring
        _ = Real.exp (α * x) * ((-(b / a) * α - c / a) * Real.sin (β * x) + (-(b / a)) * β * Real.cos (β * x)) := by
            rw [hα2, hrel1]
        _ = -(b / a) * (Real.exp (α * x) * (α * Real.sin (β * x) + β * Real.cos (β * x))) -
            c / a * (Real.exp (α * x) * Real.sin (β * x)) := by ring
  have hW : wronskiano
      (fun x => Real.exp (α * x) * Real.cos (β * x))
      (fun x => Real.exp (α * x) * (α * Real.cos (β * x) - β * Real.sin (β * x)))
      (fun x => Real.exp (α * x) * Real.sin (β * x))
      (fun x => Real.exp (α * x) * (α * Real.sin (β * x) + β * Real.cos (β * x))) x₀ ≠ 0 := by
    unfold wronskiano
    have htrig : Real.cos (β * x₀) ^ 2 + Real.sin (β * x₀) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β * x₀)
    have hsimpl :
        Real.exp (α * x₀) * Real.cos (β * x₀) *
          (Real.exp (α * x₀) * (α * Real.sin (β * x₀) + β * Real.cos (β * x₀))) -
        Real.exp (α * x₀) * (α * Real.cos (β * x₀) - β * Real.sin (β * x₀)) *
          (Real.exp (α * x₀) * Real.sin (β * x₀)) =
        β * (Real.exp (α * x₀) * Real.exp (α * x₀)) *
          (Real.cos (β * x₀) ^ 2 + Real.sin (β * x₀) ^ 2) := by ring
    rw [hsimpl, htrig, mul_one]
    exact mul_ne_zero hβ_ne (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
  exact wronskiano_base_soluzioni
    ⟨|b / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    ⟨|c / a|, abs_nonneg _, fun _ _ => le_rfl⟩
    h1 h2 hy hx₀ hW

/-- Perché nel caso `Δ < 0` l'unità immaginaria `i` sparisce:
`e^{α x} cos(β x)` e `e^{α x} sin(β x)` sono esattamente la parte reale e la parte immaginaria
dell'esponenziale complesso `exp((α + i β) x)` (formula di Eulero). -/
theorem edo2_delta_neg_eulero (α β x : ℝ) :
    (Complex.exp ((↑α + ↑β * Complex.I) * ↑x)).re = Real.exp (α * x) * Real.cos (β * x) ∧
    (Complex.exp ((↑α + ↑β * Complex.I) * ↑x)).im = Real.exp (α * x) * Real.sin (β * x) := by
  have hre : ((↑α + ↑β * Complex.I) * ↑x).re = α * x := by simp
  have him : ((↑α + ↑β * Complex.I) * ↑x).im = β * x := by simp
  constructor
  · rw [Complex.exp_re, hre, him]
  · rw [Complex.exp_im, hre, him]

end Analisi1
