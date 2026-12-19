import Mathlib

open scoped BigOperators InnerProductSpace

namespace MixedSinglet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A sum of consecutive sign-adjusted insertion vectors. The indices start after a guard. -/
def insertionWave (v : ℕ → E) (n : ℕ) : E := ∑ j ∈ Finset.range n, v (j + 1)

theorem insertionWave_norm_sq (v : ℕ → E) (n : ℕ) (q c : ℝ)
    (hnorm : ∀ i ≤ n, ‖v i‖ ^ 2 = q)
    (hneigh : ∀ i < n, (⟪v i, v (i + 1)⟫_ℂ).re = -c * q)
    (hfar : ∀ i j, i + 1 < j → j ≤ n → (⟪v i, v j⟫_ℂ).re = 0) :
    ‖insertionWave v n‖ ^ 2 = ((n : ℝ) - 2 * c * (n - 1 : ℕ)) * q := by
  induction n with
  | zero => simp [insertionWave]
  | succ n ih =>
    have hinner : (⟪insertionWave v n, v (n + 1)⟫_ℂ).re =
        if n = 0 then 0 else -c * q := by
      cases n with
      | zero => simp [insertionWave]
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, insertionWave, Finset.sum_range_succ,
          inner_add_left, Complex.add_re, sum_inner, Complex.re_sum]
        have hz : ∑ x ∈ Finset.range k, (⟪v (x + 1), v (k + 1 + 1)⟫_ℂ).re = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_range] at hx
          exact hfar _ _ (by omega) le_rfl
        rw [hz, zero_add]
        exact hneigh _ (by omega)
    have hwave : insertionWave v (n + 1) = insertionWave v n + v (n + 1) := by
      simp [insertionWave, Finset.sum_range_succ]
    rw [hwave, norm_add_sq (𝕜 := ℂ)]
    change ‖insertionWave v n‖ ^ 2 +
      2 * (⟪insertionWave v n, v (n + 1)⟫_ℂ).re + ‖v (n + 1)‖ ^ 2 = _
    rw [ih (fun i hi => hnorm i (by omega)) (fun i hi => hneigh i (by omega))
      (fun i j hij hj => hfar i j hij (by omega)), hinner, hnorm _ le_rfl]
    cases n with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      ring

/-- The truncated wave satisfies the bulk eigenvector equation up to four endpoint terms. -/
theorem insertionWave_residual (v : ℕ → E) (L : E →ₗ[ℂ] E) (n : ℕ) (c : ℂ)
    (hhop : ∀ j < n, L (v (j + 1)) = v (j + 1) - c • v j - c • v (j + 2)) :
    L (insertionWave v n) - (1 - 2 * c) • insertionWave v n =
      c • (v n + v 1 - v 0 - v (n + 1)) := by
  induction n with
  | zero => simp [insertionWave]
  | succ n ih =>
    have hwave : insertionWave v (n + 1) = insertionWave v n + v (n + 1) := by
      simp [insertionWave, Finset.sum_range_succ]
    rw [hwave, map_add, hhop n (by omega), smul_add]
    rw [add_sub_add_comm, ih (fun j hj => hhop j (by omega))]
    simp only [sub_smul, one_smul, mul_smul, two_smul, smul_sub, smul_add]
    abel

theorem insertionWave_residual_le (v : ℕ → E) (L : E →ₗ[ℂ] E) (n : ℕ) (c : ℂ) (a : ℝ)
    (hn : 0 < n)
    (hnorm : ∀ i ≤ n + 1, ‖v i‖ ≤ a)
    (hhop : ∀ j < n, L (v (j + 1)) = v (j + 1) - c • v j - c • v (j + 2)) :
    ‖L (insertionWave v n) - (1 - 2 * c) • insertionWave v n‖ ≤ 4 * ‖c‖ * a := by
  rw [insertionWave_residual v L n c hhop, norm_smul]
  have h₁ := norm_add_le (v n) (v 1)
  have h₂ := norm_sub_le (v n + v 1) (v 0)
  have h₃ := norm_sub_le (v n + v 1 - v 0) (v (n + 1))
  have h₄ : ‖v n + v 1 - v 0 - v (n + 1)‖ ≤ 4 * a := by
    linarith [hnorm 0 (by omega), hnorm 1 (by omega), hnorm n (by omega), hnorm (n+1) le_rfl]
  calc
    _ ≤ ‖c‖ * (4 * a) := mul_le_mul_of_nonneg_left h₄ (norm_nonneg c)
    _ = _ := by ring

end MixedSinglet
