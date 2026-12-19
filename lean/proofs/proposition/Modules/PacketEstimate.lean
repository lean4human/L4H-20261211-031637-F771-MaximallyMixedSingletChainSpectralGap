import Scales
import CupWave
import ChainFilter
import FinalBridge

open scoped BigOperators Matrix

namespace MixedSinglet

noncomputable def endpointBound (d : ℕ) : ℝ :=
  4 * ‖(d : ℂ)⁻¹‖ * Real.sqrt (d : ℝ)

theorem energy_le_one (d : ℕ) : gapEnergy d ≤ 1 := by
  dsimp [gapEnergy]
  linarith [show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity]

theorem energy_complex (d : ℕ) :
    (gapEnergy d : ℂ) = 1 - 2 * (d : ℂ)⁻¹ := by
  simp [gapEnergy, div_eq_mul_inv]

theorem signedCupPacket_lower {d t : ℕ} (hd : 3 ≤ d)
    {κ : Type*} [Fintype κ] (Q : Matrix (Word d ((6 * t + 2) + 2)) κ ℂ)
    (hQ : ∀ p : Fin ((6*t+2)+1), (cupInsert d (6*t+2) p)ᴴ * Q = 0) :
    Real.sqrt ((t : ℝ) + 1) * ‖flatten Q‖ ≤ ‖flatten (signedCupPacket Q)‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), signedCupPacket_norm_sq (show d ≠ 0 by omega) Q hQ]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h := mul_le_mul_of_nonneg_left hdR
    (show (0 : ℝ) ≤ ((6*t+2+1 : ℕ) : ℝ) by positivity)
  push_cast at h ⊢
  linarith

theorem signedCupPacket_close {d t : ℕ} {κ : Type*} [Fintype κ]
    (R Q : Matrix (Word d ((6 * t + 2) + 2)) κ ℂ) {U rho : ℝ}
    (hU : 0 ≤ U) (hr : 0 ≤ rho)
    (hRQ : ‖flatten (R - Q)‖ ≤ rho ^ t * U)
    (hdecay : (36 * Real.sqrt (d : ℝ)) * ((t : ℝ) + 1)^2 * rho ^ t < 1) :
    ‖flatten (signedCupPacket R) - flatten (signedCupPacket Q)‖ ≤ U := by
  rw [← flatten_sub, ← signedCupPacket_sub]
  apply (signedCupPacket_norm_le (R - Q)).trans
  have h₁ : (((6*t+2)+1 : ℕ) : ℝ) ≤ 6 * ((t : ℝ) + 1) := by
    push_cast
    linarith
  have ht : 1 ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  calc
    _ ≤ (6 * ((t : ℝ) + 1)) * (Real.sqrt (d : ℝ) * (rho ^ t * U)) :=
      mul_le_mul h₁ (mul_le_mul_of_nonneg_left hRQ (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    _ ≤ (36 * Real.sqrt (d : ℝ) * ((t : ℝ) + 1)^2 * rho ^ t) * U := by
      have hcoeff : 6 * ((t : ℝ)+1) ≤ 36 * ((t : ℝ)+1)^2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff
        (show 0 ≤ Real.sqrt (d : ℝ) * rho ^ t * U by positivity)
      nlinarith only [hmul]
    _ ≤ U := by simpa using mul_le_mul_of_nonneg_right hdecay.le hU

theorem signedCupPacket_error {d t : ℕ} (hd : 3 ≤ d) {κ : Type*} [Fintype κ]
    (R Q : Matrix (Word d ((6 * t + 2) + 2)) κ ℂ) {U rho : ℝ}
    (hU : 0 ≤ U) (hr : 0 ≤ rho)
    (hRQ : ‖flatten (R - Q)‖ ≤ rho ^ t * U)
    (hdecay : (36 * Real.sqrt (d : ℝ)) * ((t : ℝ) + 1)^2 * rho ^ t < 1) :
    let Z := flatten (signedCupPacket R) - flatten (signedCupPacket Q)
    ‖flattenLeftMul (cupHamiltonian d ((6*t+2)+2)) Z - (gapEnergy d : ℂ) • Z‖ ≤ U := by
  dsimp only
  rw [← flatten_sub, ← signedCupPacket_sub, flattenLeftMul_flatten]
  let V := signedCupPacket (R - Q)
  have hH : ‖flatten (cupHamiltonian d ((6*t+2)+2) * V)‖ ≤
      ((((6*t+2)+2)+1 : ℕ) : ℝ) * ‖flatten V‖ := by
    exact cupHamiltonian_sum_hs_le d ((6*t+2)+2) V
  have hg : ‖(gapEnergy d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (energy_pos d hd)]
    exact energy_le_one d
  have hV := (signedCupPacket_norm_le (R - Q)).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hRQ (Real.sqrt_nonneg _)) (by positivity))
  change ‖flatten (cupHamiltonian d ((6*t+2)+2) * V) - (gapEnergy d : ℂ) • flatten V‖ ≤ _
  calc
    _ ≤ ‖flatten (cupHamiltonian d ((6*t+2)+2) * V)‖ + ‖(gapEnergy d : ℂ) • flatten V‖ :=
      norm_sub_le _ _
    _ ≤ (6 * ((t : ℝ) + 1)) * ‖flatten V‖ := by
      rw [norm_smul]
      have hs := mul_le_mul_of_nonneg_right hg (norm_nonneg (flatten V))
      push_cast at hH
      nlinarith only [hH, hs]
    _ ≤ (6 * ((t : ℝ) + 1)) *
        ((((6*t+2)+1 : ℕ) : ℝ) * (Real.sqrt (d : ℝ) * (rho ^ t * U))) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ (36 * Real.sqrt (d : ℝ) * ((t : ℝ) + 1)^2 * rho ^ t) * U := by
      have h₁ : (((6*t+2)+1 : ℕ) : ℝ) ≤ 6 * ((t : ℝ) + 1) := by
        push_cast
        linarith
      have h := mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ 6 * ((t : ℝ) + 1) * (Real.sqrt (d : ℝ) * (rho ^ t * U)) by positivity)
      nlinarith only [h]
    _ ≤ U := by simpa using mul_le_mul_of_nonneg_right hdecay.le hU

theorem filtered_packet_relative_residual {d t : ℕ} (hd : 3 ≤ d)
    {κ : Type*} [Fintype κ] (R Q : Matrix (Word d ((6 * t + 2) + 2)) κ ℂ)
    {eta U rho : ℝ} (heta : 0 < eta) (hU : 0 < U) (hr : 0 ≤ rho)
    (hQ : ∀ p : Fin ((6*t+2)+1), (cupInsert d (6*t+2) p)ᴴ * Q = 0)
    (hQU : ‖flatten Q‖ ≤ U) (hUQ : U ≤ (5 * (d : ℝ)) * ‖flatten Q‖)
    (hRQ : ‖flatten (R - Q)‖ ≤ rho ^ t * U)
    (hlarge : (endpointBound d + 2) / eta + 1 <
      (5 * (d : ℝ))⁻¹ * Real.sqrt ((t : ℝ) + 1))
    (hdecay : (36 * Real.sqrt (d : ℝ)) * ((t : ℝ) + 1)^2 * rho ^ t < 1) :
    let X := signedCupPacket R
    flatten X ≠ 0 ∧
      ‖flatten (cupHamiltonian d ((6*t+2)+2) * X) - (gapEnergy d : ℂ) • flatten X‖ ≤
        eta * ‖flatten X‖ := by
  dsimp only
  let L : EuclideanSpace ℂ (Word d (((6*t+2)+2)+2) × κ) →ₗ[ℂ] _ :=
    flattenLeftMul (cupHamiltonian d ((6*t+2)+2))
  have h5 : 0 < 5 * (d : ℝ) := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    positivity
  have hlower : ((endpointBound d + 2) / eta + 1) * U ≤ ‖flatten (signedCupPacket Q)‖ := by
    calc
      _ ≤ ((5 * (d : ℝ))⁻¹ * Real.sqrt ((t : ℝ) + 1)) * U :=
        mul_le_mul_of_nonneg_right hlarge.le hU.le
      _ = Real.sqrt ((t : ℝ) + 1) * (U / (5 * (d : ℝ))) := by rw [div_eq_mul_inv]; ring
      _ ≤ Real.sqrt ((t : ℝ) + 1) * ‖flatten Q‖ :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' h5).mpr hUQ) (Real.sqrt_nonneg _)
      _ ≤ _ := signedCupPacket_lower hd Q hQ
  have hideal : ‖L (flatten (signedCupPacket Q)) - (gapEnergy d : ℂ) • flatten (signedCupPacket Q)‖
      ≤ endpointBound d * U := by
    dsimp only [L]
    rw [flattenLeftMul_flatten, energy_complex, ← flatten_smul, ← flatten_sub]
    apply (signedCupPacket_residual_le (show d ≠ 0 by omega) Q hQ).trans
    have hc : 0 ≤ endpointBound d := by unfold endpointBound; positivity
    simpa only [endpointBound, mul_assoc] using mul_le_mul_of_nonneg_left hQU hc
  simpa only [L, flattenLeftMul_flatten] using relative_residual_of_approx L
    (flatten (signedCupPacket R)) (flatten (signedCupPacket Q)) (gapEnergy d : ℂ)
    eta (endpointBound d) U heta (by unfold endpointBound; positivity) hU hlower hideal
    (signedCupPacket_close R Q hU.le hr hRQ hdecay)
    (signedCupPacket_error hd R Q hU.le hr hRQ hdecay)

end MixedSinglet
