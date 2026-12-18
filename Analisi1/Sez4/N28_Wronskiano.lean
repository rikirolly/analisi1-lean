import Mathlib

/-!
# Nodo 28 · Wronskiano e base di 2 soluzioni per EDO lineari omogenee del 2° ordine

Per l'equazione differenziale lineare omogenea del 2° ordine
`y''(x) + p(x) * y'(x) + q(x) * y(x) = 0` su un intervallo `[a, b]`
(rappresentata in forma pulita tramite la coppia `(y, y')`):
1. `hasDerivAt_wronskiano`: identità di Abel–Liouville `W'(x) = -p(x) * W(x)`.
2. `wronskiano_ne_zero_ovunque`: se `W(x₀) ≠ 0`, allora `W(x) ≠ 0` su tutto `[a, b]`.
3. `wronskiano_indipendenza_lineare`: se `W(x₀) ≠ 0`, le due soluzioni sono linearmente indipendenti.
4. `unicita_cauchy_omogenea2`: unicità di Cauchy via energia `E(x) = z(x)^2 + z'(x)^2`.
5. `wronskiano_base_soluzioni`: se `W(x₀) ≠ 0`, ogni soluzione `y` si scrive in modo **unico**
   come `y(x) = c₁ * y₁(x) + c₂ * y₂(x)` su tutto `[a, b]`.
-/

open Set

namespace Analisi1

/-- Determinante wronskiano di due coppie `(y₁, y₁')` e `(y₂, y₂')`. -/
def wronskiano (y₁ y₁' y₂ y₂' : ℝ → ℝ) (x : ℝ) : ℝ :=
  y₁ x * y₂' x - y₁' x * y₂ x

/-- Predicato: `(y, y')` è soluzione dell'EDO lineare omogenea `y'' + p y' + q y = 0` su `[a, b]`. -/
def SolOmogenea2 (p q y y' : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b,
    HasDerivAt y (y' x) x ∧
    HasDerivAt y' (-p x * y' x - q x * y x) x

/-- Identità di Abel–Liouville: `W'(x) = -p(x) * W(x)`. -/
theorem hasDerivAt_wronskiano {p q y₁ y₁' y₂ y₂' : ℝ → ℝ} {a b x : ℝ}
    (h₁ : SolOmogenea2 p q y₁ y₁' a b)
    (h₂ : SolOmogenea2 p q y₂ y₂' a b)
    (hx : x ∈ Icc a b) :
    HasDerivAt (wronskiano y₁ y₁' y₂ y₂') (-p x * wronskiano y₁ y₁' y₂ y₂' x) x := by
  obtain ⟨hd1, hd1'⟩ := h₁ x hx
  obtain ⟨hd2, hd2'⟩ := h₂ x hx
  refine ((hd1.mul hd2').sub (hd1'.mul hd2)).congr_deriv ?_
  unfold wronskiano
  ring

/-- Se `W(x₀) ≠ 0` e `p` ha primitiva `P` su `[a, b]`, allora `W(x) ≠ 0` per ogni `x ∈ [a, b]`. -/
theorem wronskiano_ne_zero_ovunque {p q y₁ y₁' y₂ y₂' P : ℝ → ℝ} {a b x₀ x : ℝ}
    (h₁ : SolOmogenea2 p q y₁ y₁' a b)
    (h₂ : SolOmogenea2 p q y₂ y₂' a b)
    (hP : ∀ t ∈ Icc a b, HasDerivAt P (p t) t)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hne : wronskiano y₁ y₁' y₂ y₂' x₀ ≠ 0) :
    wronskiano y₁ y₁' y₂ y₂' x ≠ 0 := by
  let g : ℝ → ℝ := fun t => wronskiano y₁ y₁' y₂ y₂' t * Real.exp (P t)
  have hg_d : ∀ t ∈ Icc a b, HasDerivAt g 0 t := by
    intro t ht
    refine ((hasDerivAt_wronskiano h₁ h₂ ht).mul (hP t ht).exp).congr_deriv ?_
    ring
  have hg_eq : g x = g x₀ := by
    rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with heq | hlt
    · have : x = x₀ := by linarith [hx.1, hx.2, hx₀.1, hx₀.2]
      rw [this]
    · exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hg_d t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hfd := (hg_d t ht).hasFDerivAt.hasFDerivWithinAt (s := Icc a b)
          rw [hfd.fderivWithin (uniqueDiffOn_Icc hlt t ht)]
          ext; simp)
        hx hx₀
  have hmul : wronskiano y₁ y₁' y₂ y₂' x * Real.exp (P x) =
      wronskiano y₁ y₁' y₂ y₂' x₀ * Real.exp (P x₀) := hg_eq
  intro hz
  rw [hz, zero_mul] at hmul
  exact (mul_ne_zero hne (Real.exp_ne_zero (P x₀))) hmul.symm

/-- Indipendenza lineare: se `W(x₀) ≠ 0`, allora `c₁ y₁ + c₂ y₂ = 0` e `c₁ y₁' + c₂ y₂' = 0`
in `x₀` implicano `c₁ = 0` e `c₂ = 0`. -/
theorem wronskiano_indipendenza_lineare {y₁ y₁' y₂ y₂' : ℝ → ℝ} {x₀ c₁ c₂ : ℝ}
    (hW : wronskiano y₁ y₁' y₂ y₂' x₀ ≠ 0)
    (hval : c₁ * y₁ x₀ + c₂ * y₂ x₀ = 0)
    (hder : c₁ * y₁' x₀ + c₂ * y₂' x₀ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc1 : c₁ * wronskiano y₁ y₁' y₂ y₂' x₀ = 0 := by
    unfold wronskiano; linear_combination y₂' x₀ * hval - y₂ x₀ * hder
  have hc2 : c₂ * wronskiano y₁ y₁' y₂ y₂' x₀ = 0 := by
    unfold wronskiano; linear_combination y₁ x₀ * hder - y₁' x₀ * hval
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hW, (mul_eq_zero.mp hc2).resolve_right hW⟩

/-- Linearità dello spazio delle soluzioni dell'omogenea. -/
theorem solOmogenea2_linear {p q y y' y₁ y₁' y₂ y₂' : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hy : SolOmogenea2 p q y y' a b)
    (h₁ : SolOmogenea2 p q y₁ y₁' a b)
    (h₂ : SolOmogenea2 p q y₂ y₂' a b) :
    SolOmogenea2 p q
      (fun x => y x - c₁ * y₁ x - c₂ * y₂ x)
      (fun x => y' x - c₁ * y₁' x - c₂ * y₂' x) a b := by
  intro x hx
  obtain ⟨hdy, hdy'⟩ := hy x hx
  obtain ⟨hd1, hd1'⟩ := h₁ x hx
  obtain ⟨hd2, hd2'⟩ := h₂ x hx
  constructor
  · exact (hdy.sub (hd1.const_mul c₁)).sub (hd2.const_mul c₂)
  · refine ((hdy'.sub (hd1'.const_mul c₁)).sub (hd2'.const_mul c₂)).congr_deriv ?_
    ring

/-- Unicità di Cauchy per l'EDO lineare omogenea del 2° ordine via energia
`E(x) = z(x)^2 + z'(x)^2`. -/
theorem unicita_cauchy_omogenea2 {p q z z' : ℝ → ℝ} {a b x₀ : ℝ}
    (hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ x ∈ Icc a b, |p x| ≤ P)
    (hQ : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x ∈ Icc a b, |q x| ≤ Q)
    (hz : SolOmogenea2 p q z z' a b)
    (hx₀ : x₀ ∈ Icc a b)
    (hz0 : z x₀ = 0) (hz'0 : z' x₀ = 0) :
    ∀ x ∈ Icc a b, z x = 0 ∧ z' x = 0 := by
  obtain ⟨P, hP0, hPb⟩ := hP
  obtain ⟨Q, hQ0, hQb⟩ := hQ
  set K : ℝ := 1 + Q + 2 * P
  let E : ℝ → ℝ := fun x => z x ^ 2 + z' x ^ 2
  have hE_d : ∀ x ∈ Icc a b,
      HasDerivAt E (2 * z x * z' x + 2 * z' x * (-p x * z' x - q x * z x)) x := by
    intro x hx
    obtain ⟨hd, hd'⟩ := hz x hx
    refine ((hd.pow 2).add (hd'.pow 2)).congr_deriv ?_
    ring
  have hE_bound : ∀ x ∈ Icc a b,
      |2 * z x * z' x + 2 * z' x * (-p x * z' x - q x * z x)| ≤ K * E x := by
    intro x hx
    have h1 : |2 * z x * z' x| ≤ z x ^ 2 + z' x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (|z x| - |z' x|), sq_abs (z x), sq_abs (z' x)]
    have h2 : |2 * z' x * (-p x * z' x)| ≤ 2 * P * z' x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg]
      calc 2 * |z' x| * (|p x| * |z' x|)
          = 2 * |p x| * |z' x| ^ 2 := by ring
        _ = 2 * |p x| * z' x ^ 2 := by rw [sq_abs]
        _ ≤ 2 * P * z' x ^ 2 := by nlinarith [hPb x hx, sq_nonneg (z' x)]
    have h3 : |2 * z' x * (-q x * z x)| ≤ Q * (z x ^ 2 + z' x ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg]
      have hprod : 2 * |z' x| * |z x| ≤ z x ^ 2 + z' x ^ 2 := by
        nlinarith [sq_nonneg (|z x| - |z' x|), sq_abs (z x), sq_abs (z' x)]
      calc 2 * |z' x| * (|q x| * |z x|)
          = |q x| * (2 * |z' x| * |z x|) := by ring
        _ ≤ Q * (z x ^ 2 + z' x ^ 2) :=
            mul_le_mul (hQb x hx) hprod (by positivity) hQ0
    calc |2 * z x * z' x + 2 * z' x * (-p x * z' x - q x * z x)|
        = |(2 * z x * z' x + 2 * z' x * (-p x * z' x)) + 2 * z' x * (-q x * z x)| := by ring_nf
      _ ≤ |2 * z x * z' x + 2 * z' x * (-p x * z' x)| + |2 * z' x * (-q x * z x)| := abs_add_le _ _
      _ ≤ |2 * z x * z' x| + |2 * z' x * (-p x * z' x)| + |2 * z' x * (-q x * z x)| := by
          linarith [abs_add_le (2 * z x * z' x) (2 * z' x * (-p x * z' x))]
      _ ≤ K * E x := by simp only [K, E]; nlinarith [sq_nonneg (z x)]
  intro x hx
  have hE0 : E x₀ = 0 := by simp [E, hz0, hz'0]
  have hE_zero : E x = 0 := by
    rcases le_total x₀ x with hle | hle
    · let g : ℝ → ℝ := fun t => E t * Real.exp (-K * (t - x₀))
      have hg_d : ∀ t ∈ Icc x₀ x, HasDerivAt g
          ((2 * z t * z' t + 2 * z' t * (-p t * z' t - q t * z t) - K * E t) *
            Real.exp (-K * (t - x₀))) t := by
        intro t ht
        have ht' : t ∈ Icc a b := ⟨le_trans hx₀.1 ht.1, le_trans ht.2 hx.2⟩
        have hlin : HasDerivAt (fun s => -K * (s - x₀)) (-K) t := by
          simpa using ((hasDerivAt_id t).sub_const x₀).const_mul (-K)
        refine ((hE_d t ht').mul hlin.exp).congr_deriv ?_; ring
      have hanti : AntitoneOn g (Icc x₀ x) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
          (fun t ht => (hg_d t ht).differentiableAt.continuousAt.continuousWithinAt)
          (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Icc a b :=
              ⟨le_trans hx₀.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩
            rw [(hg_d t (interior_subset ht)).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg
              (by linarith [(abs_le.mp (hE_bound t ht')).2]) (Real.exp_pos _).le)
      have hgx : g x ≤ 0 := by
        have := hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
        simpa [g, hE0] using this
      have hE_le : E x ≤ 0 := by
        by_contra hpos; push_neg at hpos
        linarith [mul_pos hpos (Real.exp_pos (-K * (x - x₀)))]
      exact le_antisymm hE_le (by simp only [E]; positivity)
    · let g : ℝ → ℝ := fun t => E t * Real.exp (K * (t - x₀))
      have hg_d : ∀ t ∈ Icc x x₀, HasDerivAt g
          ((2 * z t * z' t + 2 * z' t * (-p t * z' t - q t * z t) + K * E t) *
            Real.exp (K * (t - x₀))) t := by
        intro t ht
        have ht' : t ∈ Icc a b := ⟨le_trans hx.1 ht.1, le_trans ht.2 hx₀.2⟩
        have hlin : HasDerivAt (fun s => K * (s - x₀)) K t := by
          simpa using ((hasDerivAt_id t).sub_const x₀).const_mul K
        refine ((hE_d t ht').mul hlin.exp).congr_deriv ?_; ring
      have hmono : MonotoneOn g (Icc x x₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
          (fun t ht => (hg_d t ht).differentiableAt.continuousAt.continuousWithinAt)
          (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Icc a b :=
              ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx₀.2⟩
            rw [(hg_d t (interior_subset ht)).deriv]
            exact mul_nonneg
              (by linarith [(abs_le.mp (hE_bound t ht')).1]) (Real.exp_pos _).le)
      have hgx : g x ≤ 0 := by
        have := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
        simpa [g, hE0] using this
      have hE_le : E x ≤ 0 := by
        by_contra hpos; push_neg at hpos
        linarith [mul_pos hpos (Real.exp_pos (K * (x - x₀)))]
      exact le_antisymm hE_le (by simp only [E]; positivity)
  simp only [E] at hE_zero
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z x), sq_nonneg (z' x)]),
         sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z x), sq_nonneg (z' x)])⟩

/-- Teorema della base di 2 soluzioni via wronskiano:
se `W(x₀) ≠ 0`, ogni soluzione `(y, y')` su `[a, b]` è combinazione lineare unica
`y = c₁ y₁ + c₂ y₂`, `y' = c₁ y₁' + c₂ y₂'`. -/
theorem wronskiano_base_soluzioni {p q y₁ y₁' y₂ y₂' y y' : ℝ → ℝ} {a b x₀ : ℝ}
    (hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ x ∈ Icc a b, |p x| ≤ P)
    (hQ : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x ∈ Icc a b, |q x| ≤ Q)
    (h₁ : SolOmogenea2 p q y₁ y₁' a b)
    (h₂ : SolOmogenea2 p q y₂ y₂' a b)
    (hy : SolOmogenea2 p q y y' a b)
    (hx₀ : x₀ ∈ Icc a b)
    (hW : wronskiano y₁ y₁' y₂ y₂' x₀ ≠ 0) :
    ∃! c : ℝ × ℝ, ∀ x ∈ Icc a b,
      y x = c.1 * y₁ x + c.2 * y₂ x ∧ y' x = c.1 * y₁' x + c.2 * y₂' x := by
  set W := wronskiano y₁ y₁' y₂ y₂' x₀
  set c₁ : ℝ := (y x₀ * y₂' x₀ - y' x₀ * y₂ x₀) / W
  set c₂ : ℝ := (y₁ x₀ * y' x₀ - y₁' x₀ * y x₀) / W
  have hz_sol := solOmogenea2_linear (c₁ := c₁) (c₂ := c₂) hy h₁ h₂
  have hz0 : y x₀ - c₁ * y₁ x₀ - c₂ * y₂ x₀ = 0 := by
    have hW'' : y₂' x₀ * y₁ x₀ - y₂ x₀ * y₁' x₀ ≠ 0 := by
      intro h; apply hW; change y₁ x₀ * y₂' x₀ - y₁' x₀ * y₂ x₀ = 0; linarith
    simp only [c₁, c₂, W, wronskiano]
    field_simp [hW'']; ring
  have hz'0 : y' x₀ - c₁ * y₁' x₀ - c₂ * y₂' x₀ = 0 := by
    have hW'' : y₂' x₀ * y₁ x₀ - y₂ x₀ * y₁' x₀ ≠ 0 := by
      intro h; apply hW; change y₁ x₀ * y₂' x₀ - y₁' x₀ * y₂ x₀ = 0; linarith
    simp only [c₁, c₂, W, wronskiano]
    field_simp [hW'']; ring
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := unicita_cauchy_omogenea2 hP hQ hz_sol hx₀ hz0 hz'0 x hx
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨d₁, d₂⟩ hd
    obtain ⟨hval_c, hder_c⟩ := unicita_cauchy_omogenea2 hP hQ hz_sol hx₀ hz0 hz'0 x₀ hx₀
    obtain ⟨hval_d, hder_d⟩ := hd x₀ hx₀
    have ⟨e1, e2⟩ := wronskiano_indipendenza_lineare (c₁ := d₁ - c₁) (c₂ := d₂ - c₂) hW
      (by linarith) (by linarith)
    ext
    · linarith
    · linarith

end Analisi1
