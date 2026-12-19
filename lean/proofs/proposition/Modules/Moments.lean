import Mathlib

open scoped InnerProductSpace

namespace MixedSinglet

/-- A small relative residual at a positive energy controls both energy moments. -/
theorem moments_of_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) {g eps eta : ℝ} (hg : 0 < g) (he : 0 < eps) (hη : 0 ≤ eta)
    (hηg : eta ≤ g / 2) (hηe : eta ≤ eps / 4)
    (hx : x ≠ 0) (hres : ‖y - (g : ℂ) • x‖ ≤ eta * ‖x‖) :
    0 < (⟪x, y⟫_ℂ).re ∧ ‖y‖ ^ 2 < (g + eps) * (⟪x, y⟫_ℂ).re := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
  let v : E := (g : ℂ) • x
  have hvnorm : ‖v‖ = g * ‖x‖ := by
    simp [v, norm_smul, abs_of_pos hg]
  have hvinner (z : E) : (⟪v, z⟫_ℂ).re = g * (⟪x, z⟫_ℂ).re := by
    simp [v]
  have hre (z w : E) : (⟪z, w⟫_ℂ).re ≤ ‖z‖ * ‖w‖ := re_inner_le_norm (𝕜 := ℂ) z w
  have hself (z : E) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  have hsub (z w u : E) :
      (⟪z - w, u⟫_ℂ).re = (⟪z, u⟫_ℂ).re - (⟪w, u⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re]
  have hlow : (g - eta) * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
    have h := hre (v - y) x
    have hsym : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y x
    rw [hsub, hvinner, hself, hsym, norm_sub_rev] at h
    have hu := mul_le_mul_of_nonneg_right hres (norm_nonneg x)
    change ‖y - v‖ * ‖x‖ ≤ _ at hu
    nlinarith only [h, hu]
  have hy : ‖y‖ ≤ (g + eta) * ‖x‖ := by
    calc
      ‖y‖ = ‖(y - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ eta * ‖x‖ + g * ‖x‖ := add_le_add hres hvnorm.le
      _ = _ := by ring
  have hdiff : ‖y‖ ^ 2 - g * (⟪x, y⟫_ℂ).re ≤ eta * (g + eta) * ‖x‖ ^ 2 := by
    have h := hre (y - v) y
    rw [hsub, hself, hvinner] at h
    have hu := mul_le_mul hres hy (norm_nonneg y) (mul_nonneg hη (norm_nonneg x))
    change ‖y - v‖ * ‖y‖ ≤ _ at hu
    nlinarith only [h, hu]
  have hhalf : g / 2 * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re :=
    (mul_le_mul_of_nonneg_right (by linarith : g / 2 ≤ g - eta) hx2.le).trans hlow
  have hsmall : eta * (g + eta) ≤ eps * g * (3 / 8) := by
    calc
      eta * (g + eta) ≤ (eps / 4) * (3 * g / 2) :=
        mul_le_mul hηe (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hstrict : eta * (g + eta) * ‖x‖ ^ 2 < eps * (⟪x, y⟫_ℂ).re := by
    calc
      _ ≤ (eps * g * (3 / 8)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall hx2.le
      _ < (eps * g * (1 / 2)) * ‖x‖ ^ 2 := by
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left (by norm_num) (mul_pos he hg)) hx2
      _ = eps * (g / 2 * ‖x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf he.le
  refine ⟨(mul_pos (by positivity) hx2).trans_le hhalf, ?_⟩
  nlinarith only [hdiff, hstrict]

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Rectangular matrices as a Hilbert space with the Hilbert–Schmidt inner product. -/
def flatten (A : Matrix ι κ ℂ) : EuclideanSpace ℂ (ι × κ) :=
  (WithLp.equiv 2 _).symm fun ij => A ij.1 ij.2

theorem flatten_inner (A B : Matrix ι κ ℂ) :
    ⟪flatten A, flatten B⟫_ℂ = Matrix.trace (A.conjTranspose * B) := by
  classical
  simp only [PiLp.inner_apply, flatten, WithLp.equiv_symm_apply,
    RCLike.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem flatten_norm_sq (A : Matrix ι κ ℂ) :
    ‖flatten A‖ ^ 2 = (Matrix.trace (A.conjTranspose * A)).re := by
  rw [← flatten_inner, inner_self_eq_norm_sq_to_K]
  norm_cast


end Matrix

theorem trace_ground_sandwich {ι : Type*} [Fintype ι]
    (P A B : Matrix ι ι ℂ) (hP : P.conjTranspose = P) (hPP : P * P = P) :
    Matrix.trace ((A * P).conjTranspose * (B * P)) =
      Matrix.trace (P * A.conjTranspose * B) := by
  rw [Matrix.conjTranspose_mul, hP, ← mul_assoc, Matrix.trace_mul_comm
    (P * A.conjTranspose * B) P, ← mul_assoc P (P * A.conjTranspose) B,
    ← mul_assoc P P, hPP]

end MixedSinglet
