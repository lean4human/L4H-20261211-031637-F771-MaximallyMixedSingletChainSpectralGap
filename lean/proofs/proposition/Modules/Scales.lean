import Mathlib

open Filter

namespace MixedSinglet

theorem eventual_polynomial_geometric (C rho : ℝ) (hr₀ : 0 ≤ rho) (hr₁ : rho < 1) :
    ∀ᶠ t : ℕ in atTop, C * ((t : ℝ) + 1) ^ 2 * rho ^ t < 1 := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have h1 := tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr₀ hr₁
  have hsum := ((h2.add (h1.const_mul 2)).add h0).const_mul C
  have ht : Tendsto (fun t : ℕ => C * ((t : ℝ) + 1) ^ 2 * rho ^ t) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero, show (fun t : ℕ =>
        C * ((t : ℝ) ^ 2 * rho ^ t + 2 * ((t : ℝ) * rho ^ t) + rho ^ t)) =
      (fun t : ℕ => C * ((t : ℝ) + 1) ^ 2 * rho ^ t) by funext t; ring] using hsum
  exact ht.eventually (Iio_mem_nhds (by norm_num))

theorem eventual_sqrt_growth (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∀ᶠ t : ℕ in atTop, M < A * Real.sqrt ((t : ℝ) + 1) := by
  have hcast : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_gt_atTop ((M / A) ^ 2))] with t ht
  have hpos : 0 ≤ M / A := div_nonneg hM hA.le
  have hsmall : M / A < Real.sqrt ((t : ℝ) + 1) :=
    (Real.lt_sqrt hpos).mpr (by linarith)
  exact (div_lt_iff₀' hA).mp hsmall

theorem choose_wave_scale (A M C rho : ℝ) (hA : 0 < A) (hM : 0 ≤ M)
    (hr₀ : 0 ≤ rho) (hr₁ : rho < 1) :
    ∃ t : ℕ, M < A * Real.sqrt ((t : ℝ) + 1) ∧
      C * ((t : ℝ) + 1) ^ 2 * rho ^ t < 1 :=
  ((eventual_sqrt_growth A M hA hM).and (eventual_polynomial_geometric C rho hr₀ hr₁)).exists

open scoped ComplexOrder

theorem relative_residual_of_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →ₗ[ℂ] E) (x y : E) (g : ℂ) (eta B U : ℝ) (heta : 0 < eta)
    (hB : 0 ≤ B) (hU : 0 < U)
    (hlarge : ((B + 2) / eta + 1) * U ≤ ‖y‖)
    (hideal : ‖L y - g • y‖ ≤ B * U)
    (hnear : ‖x - y‖ ≤ U) (herror : ‖L (x - y) - g • (x - y)‖ ≤ U) :
    x ≠ 0 ∧ ‖L x - g • x‖ ≤ eta * ‖x‖ := by
  have htriangle : ‖y‖ ≤ ‖x‖ + U := by
    calc
      ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + U := add_le_add_right (by simpa only [norm_sub_rev] using hnear) _
  have hnorm : (B + 2) / eta * U ≤ ‖x‖ := by
    calc
      _ = ((B + 2) / eta + 1) * U - U := by ring
      _ ≤ ‖y‖ - U := sub_le_sub_right hlarge _
      _ ≤ ‖x‖ := by linarith
  have hx : x ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (div_pos (by linarith) heta) hU).trans_le hnorm)
  have hsplit : L x - g • x = (L y - g • y) + (L (x - y) - g • (x - y)) := by
    simp only [map_sub, smul_sub]
    abel
  refine ⟨hx, ?_⟩
  calc
    ‖L x - g • x‖ ≤ ‖L y - g • y‖ + ‖L (x - y) - g • (x - y)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ B * U + U := add_le_add hideal herror
    _ ≤ (B + 2) * U := by nlinarith [hU]
    _ = eta * ((B + 2) / eta * U) := by field_simp
    _ ≤ eta * ‖x‖ := mul_le_mul_of_nonneg_left hnorm heta.le

end MixedSinglet
