import Target

/-!
Refutation of exhaustive firing with an explicit nine-firing periodic orbit.

Take `η = 3 / 20` and `ε = 4 / 5`, so `0 < η < 1` and `1 / 2 < ε < 1 - η`.
The nine states below, with firing labels `1, 1, 1, 0, 0, 0, 2, 2, 2` and
firing times `5 / 32, 1 / 4, 1 / 4` repeated, form one period of a run: each
block degrades every coordinate at unit speed, the labelled cell is the unique
first to reach the threshold, and the reset gives the next state. The orbit has
period nine but fires cell `1` three times in a row, so the firing sequence is
not exhaustive. The witness and the checks follow the TrureTuring declaration
`DegradeFireNonExhaustiveOrbitRefutation.result` and are restated here against
the frozen target definitions.
-/

open Matrix

private noncomputable def fernandez_states : Fin 9 → Fin 3 → ℝ :=
  ![![11 / 32, 0, 1], ![3 / 16, 1, 27 / 32], ![0, 1, 19 / 32],
    ![0, 1, 11 / 32], ![1, 27 / 32, 3 / 16], ![1, 19 / 32, 0],
    ![1, 11 / 32, 0], ![27 / 32, 3 / 16, 1], ![19 / 32, 0, 1]]

private def fernandez_labels : Fin 9 → Fin 3 := ![1, 1, 1, 0, 0, 0, 2, 2, 2]

private noncomputable def fernandez_times : Fin 9 → ℝ :=
  ![5 / 32, 1 / 4, 1 / 4, 5 / 32, 1 / 4, 1 / 4, 5 / 32, 1 / 4, 1 / 4]

private noncomputable def fernandez_orbit (k : ℕ) : Fin 3 → ℝ :=
  fernandez_states ⟨k % 9, Nat.mod_lt k (by decide)⟩

private def fernandez_firing (k : ℕ) : Fin 3 := fernandez_labels ⟨k % 9, Nat.mod_lt k (by decide)⟩

private noncomputable def fernandez_duration (k : ℕ) : ℝ :=
  fernandez_times ⟨k % 9, Nat.mod_lt k (by decide)⟩

private theorem fernandez_injective_three (x : Fin 3 → ℝ)
    (hab : x 0 ≠ x 1) (hac : x 0 ≠ x 2) (hbc : x 1 ≠ x 2) :
    Function.Injective x := by
  rw [Function.injective_iff_pairwise_ne]
  simpa only [pairwise_fin_succ_iff, Fin.forall_fin_succ,
    Fin.forall_fin_zero, Function.onFun, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Subsingleton.pairwise, and_true] using And.intro (And.intro hab.symm hac.symm)
      (And.intro (And.intro hab hac) (And.intro hbc.symm hbc))

private theorem fernandez_duration_positive (i : Fin 9) : 0 < fernandez_times i := by
  delta fernandez_times
  fin_cases i <;> norm_num

private theorem fernandez_before_threshold (i : Fin 9) (t : ℝ) (hτ : t < fernandez_times i) (j : Fin 3) :
    (3 / 20 : ℝ) < (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut t (fernandez_states i)) j := by
  delta fernandez_times fernandez_states FernandezDegradeFire.coupling FernandezDegradeFire.cut at *
  fin_cases i <;> fin_cases j <;>
    norm_num [circulant_apply, mulVec, vec3_dotProduct, vecHead, vecTail] at hτ ⊢ <;>
    simp only [max_def] <;> split_ifs <;> linarith

private theorem fernandez_at_threshold (i : Fin 9) :
    (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) (fernandez_labels i) ≤ (3 / 20 : ℝ) := by
  delta fernandez_times fernandez_states fernandez_labels FernandezDegradeFire.coupling FernandezDegradeFire.cut
  fin_cases i <;> norm_num [circulant_apply, mulVec, vec3_dotProduct, vecHead, vecTail]

private theorem fernandez_other_above (i : Fin 9) (j : Fin 3) (hj : j ≠ fernandez_labels i) :
    (3 / 20 : ℝ) < (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) j := by
  delta fernandez_times fernandez_states fernandez_labels FernandezDegradeFire.coupling FernandezDegradeFire.cut at *
  fin_cases i <;> fin_cases j <;>
    norm_num [circulant_apply, mulVec, vec3_dotProduct, vecHead, vecTail] at *

private theorem fernandez_cut_distinct (i : Fin 9) (t : ℝ) (hτ : t ≤ fernandez_times i) :
    Function.Injective (FernandezDegradeFire.cut t (fernandez_states i)) := by
  apply fernandez_injective_three
  all_goals
    delta fernandez_times fernandez_states FernandezDegradeFire.cut at *
    fin_cases i <;> norm_num at hτ ⊢ <;>
      simp only [max_def] <;> split_ifs <;> linarith

private theorem fernandez_state_distinct (i : Fin 9) : Function.Injective (fernandez_states i) := by
  delta fernandez_states
  apply fernandez_injective_three <;> fin_cases i <;> norm_num

private theorem fernandez_reset_verified (i : Fin 9) :
    fernandez_states (i + 1) = FernandezDegradeFire.reset (FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) (fernandez_labels i) := by
  delta fernandez_states fernandez_times fernandez_labels FernandezDegradeFire.reset FernandezDegradeFire.cut
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [Function.update]

private theorem fernandez_block_verified (i : Fin 9) :
    0 < fernandez_times i ∧
    (∀ t, 0 ≤ t → t < fernandez_times i → ∀ j,
      (3 / 20 : ℝ) < (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut t (fernandez_states i)) j) ∧
    (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) (fernandez_labels i) ≤ (3 / 20 : ℝ) ∧
    (∀ j, j ≠ fernandez_labels i →
      (3 / 20 : ℝ) < (FernandezDegradeFire.coupling (4 / 5) *ᵥ FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) j) ∧
    (∀ t, 0 ≤ t → t ≤ fernandez_times i → Function.Injective (FernandezDegradeFire.cut t (fernandez_states i))) ∧
    Function.Injective (fernandez_states (i + 1)) ∧
    fernandez_states (i + 1) = FernandezDegradeFire.reset (FernandezDegradeFire.cut (fernandez_times i) (fernandez_states i)) (fernandez_labels i) := by
  exact ⟨fernandez_duration_positive i, fun t _ hτ j => fernandez_before_threshold i t hτ j,
    fernandez_at_threshold i, fernandez_other_above i, fun t _ hτ => fernandez_cut_distinct i t hτ,
    fernandez_state_distinct (i + 1), fernandez_reset_verified i⟩

private theorem fernandez_run_verified : FernandezDegradeFire.IsRun (4 / 5) (3 / 20) fernandez_orbit fernandez_firing fernandez_duration := by
  intro k
  have h := fernandez_block_verified ⟨k % 9, Nat.mod_lt k (by decide)⟩
  have hi : (⟨(k + 1) % 9, Nat.mod_lt (k + 1) (by decide)⟩ : Fin 9) =
      (⟨k % 9, Nat.mod_lt k (by decide)⟩ : Fin 9) + 1 :=
    Fin.ext (Nat.add_mod k 1 9)
  delta fernandez_orbit fernandez_firing fernandez_duration
  rw [hi]
  exact h

private theorem fernandez_initial_verified : ∀ j,
    (3 / 20 : ℝ) < (FernandezDegradeFire.coupling (4 / 5) *ᵥ fernandez_orbit 0) j := by
  delta FernandezDegradeFire.coupling fernandez_orbit fernandez_states
  intro j
  fin_cases j <;> norm_num [circulant_apply, mulVec, vec3_dotProduct, vecHead, vecTail]

private theorem fernandez_periodic_verified : FernandezDegradeFire.IsPeriodic fernandez_orbit := by
  refine ⟨9, by norm_num, ?_⟩
  intro k
  exact congrArg fernandez_states (Fin.ext (Nat.add_mod_right k 9))

private theorem fernandez_non_exhaustive_verified : ¬ FernandezDegradeFire.IsExhaustive fernandez_firing := by
  intro h
  exact Fin.zero_ne_one ((h 0).1 (by rfl))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply fernandez_non_exhaustive_verified
  exact h (3 / 20) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fernandez_orbit fernandez_firing fernandez_duration fernandez_initial_verified fernandez_run_verified fernandez_periodic_verified
