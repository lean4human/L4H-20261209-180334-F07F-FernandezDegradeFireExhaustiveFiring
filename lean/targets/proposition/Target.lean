import Mathlib

open Matrix

/-- The coupling matrix of Fernandez's unidirectional chain. -/
noncomputable def FernandezDegradeFire.coupling (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.circulant ![1 - ε, ε, 0]

/-- Degradation at unit speed with saturation at zero. -/
noncomputable def FernandezDegradeFire.cut (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => max (x j - t) 0

noncomputable def FernandezDegradeFire.reset (x : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  Function.update x i 1

/-- Each step degrades until the unique first firing, then resets that cell. -/
def FernandezDegradeFire.IsRun (ε η : ℝ) (s : ℕ → Fin 3 → ℝ)
    (lab : ℕ → Fin 3) (τ : ℕ → ℝ) : Prop :=
  ∀ k, 0 < τ k ∧
    (∀ t, 0 ≤ t → t < τ k → ∀ j,
      η < (FernandezDegradeFire.coupling ε *ᵥ FernandezDegradeFire.cut t (s k)) j) ∧
    (FernandezDegradeFire.coupling ε *ᵥ FernandezDegradeFire.cut (τ k) (s k)) (lab k) ≤ η ∧
    (∀ j, j ≠ lab k →
      η < (FernandezDegradeFire.coupling ε *ᵥ FernandezDegradeFire.cut (τ k) (s k)) j) ∧
    (∀ t, 0 ≤ t → t ≤ τ k → Function.Injective (FernandezDegradeFire.cut t (s k))) ∧
    Function.Injective (s (k + 1)) ∧
    s (k + 1) = FernandezDegradeFire.reset (FernandezDegradeFire.cut (τ k) (s k)) (lab k)

def FernandezDegradeFire.IsPeriodic (s : ℕ → Fin 3 → ℝ) : Prop :=
  ∃ p > 0, ∀ k, s (k + p) = s k

def FernandezDegradeFire.IsExhaustive (lab : ℕ → Fin 3) : Prop :=
  ∀ k, Function.Bijective ![lab k, lab (k + 1), lab (k + 2)]

/-- The universal exclusion of periodic orbits with non-exhaustive firing. -/
def wishpool_target_prop : Prop :=
  ∀ η ε : ℝ, 0 < η → η < 1 → 1 / 2 < ε → ε < 1 - η →
    ∀ (s : ℕ → Fin 3 → ℝ) (lab : ℕ → Fin 3) (τ : ℕ → ℝ),
      (∀ j, η < (FernandezDegradeFire.coupling ε *ᵥ s 0) j) →
      FernandezDegradeFire.IsRun ε η s lab τ →
      FernandezDegradeFire.IsPeriodic s →
      FernandezDegradeFire.IsExhaustive lab
