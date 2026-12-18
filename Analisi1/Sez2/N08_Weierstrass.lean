import Analisi1.Sez1.N01_Completezza
import Analisi1.Sez1.N06_BolzanoWeierstrass

/-!
# Nodo 8 · Teorema di Weierstrass (massimo e minimo assoluto)

Dipende da: `N01_Completezza` (`completezza_sup`) e `N06_BolzanoWeierstrass` (`bolzano_weierstrass`).
Ogni funzione continua `f : ℝ → ℝ` su un intervallo chiuso e limitato `[a, b]` (`a ≤ b`)
è limitata e assume massimo e minimo assoluto su `[a, b]`.
-/

open Filter Topology Set

namespace Analisi1

/-- Lemma: ogni funzione continua su `[a, b]` è superiormente limitata su `[a, b]`,
dimostrato via `bolzano_weierstrass`. -/
theorem continua_superiormente_limitata {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    BddAbove (f '' Icc a b) := by
  by_contra hnbdd
  have hex : ∀ n : ℕ, ∃ x ∈ Icc a b, (n : ℝ) < f x := by
    intro n
    have hnot : ¬ (∀ y ∈ f '' Icc a b, y ≤ (n : ℝ)) := fun h => hnbdd ⟨n, h⟩
    push Not at hnot
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hnot
    exact ⟨x, hx, hlt⟩
  choose x hx hfx using hex
  have hxbdd : ∃ M : ℝ, ∀ n : ℕ, |x n| ≤ M := by
    refine ⟨max |a| |b|, fun n => ?_⟩
    rw [abs_le]
    have h1 := hx n
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|, h1.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, h1.2]
  obtain ⟨φ, hφ, c, hc⟩ := bolzano_weierstrass hxbdd
  have hc_mem : c ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall fun k => hx (φ k))
  have hf_tend : Tendsto (fun k => f (x (φ k))) atTop (nhds (f c)) := by
    have hwithin : Tendsto (fun k => x (φ k)) atTop (nhdsWithin c (Icc a b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc
        (Eventually.of_forall fun k => hx (φ k))
    exact (hf c hc_mem).tendsto.comp hwithin
  have hdiv : Tendsto (fun k => f (x (φ k))) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (Nat.cast_le.mpr (hφ.id_le k)) (hfx (φ k)).le)
      tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ k in atTop, f (x (φ k)) < f c + 1 :=
    hf_tend.eventually (Iio_mem_nhds (by linarith))
  have hgt : ∀ᶠ k in atTop, f c + 1 ≤ f (x (φ k)) :=
    hdiv.eventually_ge_atTop (f c + 1)
  obtain ⟨k, hk1, hk2⟩ := (hlt.and hgt).exists
  linarith

/-- Teorema di Weierstrass (esistenza del massimo assoluto su `[a, b]`). -/
theorem teorema_weierstrass_max {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ x₀ ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f x₀ := by
  have hne : (f '' Icc a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hab, rfl⟩
  have hbdd : BddAbove (f '' Icc a b) := continua_superiormente_limitata hab hf
  obtain ⟨M, hM⟩ := completezza_sup hne hbdd
  have hex : ∀ n : ℕ, ∃ x ∈ Icc a b, M - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : ¬ (∀ y ∈ f '' Icc a b, y ≤ M - 1 / ((n : ℝ) + 1)) := by
      intro hle
      have := hM.2 hle
      linarith
    push Not at hnot
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hnot
    exact ⟨x, hx, hlt⟩
  choose x hx hfx using hex
  have hxbdd : ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B := by
    refine ⟨max |a| |b|, fun n => ?_⟩
    rw [abs_le]
    have h1 := hx n
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|, h1.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, h1.2]
  obtain ⟨φ, hφ, x₀, hx₀⟩ := bolzano_weierstrass hxbdd
  have hx₀_mem : x₀ ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hx₀ (Eventually.of_forall fun k => hx (φ k))
  have hf_tend : Tendsto (fun k => f (x (φ k))) atTop (nhds (f x₀)) :=
    (hf x₀ hx₀_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx₀
        (Eventually.of_forall fun k => hx (φ k)))
  have hlow_tend : Tendsto (fun k : ℕ => M - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (nhds M) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hM_tend : Tendsto (fun k => f (x (φ k))) atTop (nhds M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds
      (fun k => (hfx (φ k)).le)
      (fun k => hM.1 ⟨x (φ k), hx (φ k), rfl⟩)
  have heq : f x₀ = M := tendsto_nhds_unique hf_tend hM_tend
  refine ⟨x₀, hx₀_mem, fun y hy => ?_⟩
  rw [heq]
  exact hM.1 ⟨y, hy, rfl⟩

/-- Teorema di Weierstrass (esistenza del minimo assoluto su `[a, b]`),
dedotto applicando il massimo a `-f`. -/
theorem teorema_weierstrass_min {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ x₀ ∈ Icc a b, ∀ x ∈ Icc a b, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀, hmax⟩ := teorema_weierstrass_max hab hf.neg
  exact ⟨x₀, hx₀, fun x hx => by
    have := hmax x hx
    simp only [Pi.neg_apply] at this
    linarith⟩

/-- Forma completa del teorema di Weierstrass (esistenza sia del minimo sia del massimo). -/
theorem teorema_weierstrass {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∃ xm ∈ Icc a b, ∀ x ∈ Icc a b, f xm ≤ f x) ∧
    (∃ xM ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f xM) :=
  ⟨teorema_weierstrass_min hab hf, teorema_weierstrass_max hab hf⟩

end Analisi1
