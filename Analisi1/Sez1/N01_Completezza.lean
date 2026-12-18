import Mathlib

/-!
# Nodo 1 · Completezza di ℝ (esistenza dell'estremo superiore)

Ogni sottoinsieme non vuoto e superiormente limitato di `ℝ` ammette estremo superiore (`sup`).
Come corollario immediato, ogni sottoinsieme non vuoto e inferiormente limitato ammette
estremo inferiore (`inf`).
-/

namespace Analisi1

/-- Assioma di completezza di ℝ: ogni insieme non vuoto e superiormente limitato
ha un estremo superiore (`IsLUB`). -/
theorem completezza_sup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ s : ℝ, IsLUB S s :=
  ⟨sSup S, isLUB_csSup hne hbdd⟩

/-- Corollario: ogni insieme non vuoto e inferiormente limitato ha un estremo inferiore (`IsGLB`),
dedotto applicando `completezza_sup` all'insieme opposto `-S`. -/
theorem completezza_inf {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ m : ℝ, IsGLB S m := by
  have hne' : (Neg.neg '' S).Nonempty := hne.image Neg.neg
  have hbdd' : BddAbove (Neg.neg '' S) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hb hx)
  obtain ⟨s, hs⟩ := completezza_sup hne' hbdd'
  refine ⟨-s, ?_, ?_⟩
  · intro x hx
    have hle : -x ≤ s := hs.1 ⟨x, hx, rfl⟩
    linarith
  · intro b hb
    have hle : s ≤ -b := hs.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hb hx))
    linarith

end Analisi1
