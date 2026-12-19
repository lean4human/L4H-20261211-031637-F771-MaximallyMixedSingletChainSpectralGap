import PacketEstimate
import FilterPadding

open scoped BigOperators Matrix

namespace MixedSinglet

theorem fixed_singlet_gap_upper : wishpool_target_prop := by
  apply frozen_target_of_canonical_witnesses
  intro d hd eta heta
  have hd0 : d ≠ 0 := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hB : 0 ≤ endpointBound d := by unfold endpointBound; positivity
  obtain ⟨t, hlarge, hdecay⟩ := choose_wave_scale
    (5 * (d : ℝ))⁻¹ ((endpointBound d + 2) / eta + 1) (36 * Real.sqrt (d : ℝ))
    (chainFilterRatio d) (by positivity) (by positivity)
    (chainFilterRatio_nonneg d) (chainFilterRatio_lt_one hd)
  let n := 6 * t + 2
  let m := n + 2
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hf := congrArg Fin.val h
    exact Nat.zero_ne_one hf
  let i : Fin (n + 3) := ⟨3 * t + 2, by dsimp [n]; omega⟩
  have hi : 0 < i.val := by dsimp [i]; omega
  have hi' : i.val < n + 2 := by dsimp [i, n]; omega
  let P := groundProjection d m
  let D := deletePair d (n+2) i a b
  let Q := groundProjection d n * (D * P)
  let R := filteredDeletion d t a b * P
  have htrace : 0 < P.trace.re := groundProjection_trace_re_pos d m hd
  have hPnorm : ‖flatten P‖ ^ 2 = P.trace.re := by
    rw [flatten_norm_sq]
    dsimp only [P]
    rw [groundProjection_adjoint, groundProjection_mul_self]
  have hU : 0 < ‖flatten P‖ := by
    by_contra! hh
    have hn : ‖flatten P‖ = 0 := le_antisymm hh (norm_nonneg _)
    simp [hn] at hPnorm
    exact htrace.ne' hPnorm.symm
  have hQ : ∀ p : Fin (n + 1), (cupInsert d n p)ᴴ * Q = 0 := by
    intro p
    apply cupInsert_adjoint_mul_eq_zero_of_bond_mul_eq_zero hd0 p
    dsimp only [Q]
    rw [← Matrix.mul_assoc, bond_mul_groundProjection, Matrix.zero_mul]
  have hQU : ‖flatten Q‖ ≤ ‖flatten P‖ := groundProjection_deletePair_hs_le i a b P
  have hUQ : ‖flatten P‖ ≤ (5 * (d : ℝ)) * ‖flatten Q‖ :=
    projectedDeletion_hs_lower d n hd i hi hi' a b hab
  have hRQ : ‖flatten (R - Q)‖ ≤ (chainFilterRatio d)^t * ‖flatten P‖ :=
    filteredDeletion_hs_dist_le d t hd a b
  obtain ⟨hX0, hXres⟩ := filtered_packet_relative_residual hd R Q
    heta hU (chainFilterRatio_nonneg d) hQ hQU hUQ hRQ hlarge hdecay
  let inner := interiorChainFilterMatrix d t (2*t) *
    deletePair d n (⟨3*t+1, by dsimp [n]; omega⟩ : Fin (n+1)) a b
  let A : Matrix (Word d m) (Word d m) ℂ :=
    ∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) • (cupInsert d n j * inner)
  have hpad : pad A = signedCupPacket (filteredDeletion d t a b) := by
    rw [filteredDeletion_eq_pad]
    exact (signedCupPacket_pad inner).symm
  have hX : signedCupPacket R = pad A * P := by
    change signedCupPacket (filteredDeletion d t a b * P) = _
    rw [signedCupPacket_mul, ← hpad]
  refine ⟨m, by dsimp [m, n]; omega, P, A, groundProjection_adjoint d m,
    groundProjection_mul_self d m, ?_, htrace, ?_, ?_⟩
  · intro x
    exact groundProjection_fixed_iff_sum_bond_mulVec_zero d m hd0 x
  · rwa [hX] at hX0
  · rw [hX, ← Matrix.mul_assoc] at hXres
    exact hXres

end MixedSinglet
