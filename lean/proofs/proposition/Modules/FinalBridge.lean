import Padding
import Moments

open scoped BigOperators

namespace MixedSinglet

noncomputable def cupHamiltonian (d m : ℕ) : Matrix (Word d (m + 2)) (Word d (m + 2)) ℂ :=
  ∑ i : Fin (m + 1), bond d m i

noncomputable abbrev gapEnergy (d : ℕ) : ℝ := 1 - 2 / (d : ℝ)

/-- The open singlet Hamiltonian in the signed spin basis. -/
noncomputable def signedHamiltonian (d m : ℕ) : Matrix (Word d (m + 2)) (Word d (m + 2)) ℂ :=
  fun u v =>
    ∑ i : Fin (m + 1),
      if (u i.castSucc).val + (u i.succ).val = d - 1 ∧
          (v i.castSucc).val + (v i.succ).val = d - 1 then
        ((-1 : ℂ) ^ ((u i.castSucc).val + (v i.castSucc).val) / (d : ℂ)) *
          (∏ j, if j = i.castSucc ∨ j = i.succ ∨ u j = v j then (1 : ℂ) else 0)
      else 0

/-- Finite padded witnesses for the upper bound in the signed basis. -/
def SignedLocalGapClaim : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ eps : ℝ, 0 < eps →
    ∃ m : ℕ, 1 ≤ m ∧
      ∃ P : Matrix (Word d (m + 2)) (Word d (m + 2)) ℂ,
        P.conjTranspose = P ∧ P * P = P ∧
        (∀ x : Word d (m + 2) → ℂ, P.mulVec x = x ↔ (signedHamiltonian d m).mulVec x = 0) ∧
        0 < P.trace.re ∧
        ∃ A : Matrix (Word d m) (Word d m) ℂ,
          let E := signedHamiltonian d m * pad A
          0 < (P * (pad A).conjTranspose * E).trace.re / P.trace.re ∧
          (P * E.conjTranspose * E).trace.re / P.trace.re <
            (gapEnergy d + eps) * ((P * (pad A).conjTranspose * E).trace.re / P.trace.re)

theorem energy_pos (d : ℕ) (hd : 3 ≤ d) : 0 < gapEnergy d := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  change 0 < 1 - 2 / (d : ℝ)
  have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < d)).mpr
    (by linarith : (2 : ℝ) < 1 * d)
  linarith

theorem canonical_moments_of_residual {ι : Type*} [Fintype ι]
    (H P A : Matrix ι ι ℂ) (g eps eta : ℝ) (hg : 0 < g) (he : 0 < eps)
    (hη : 0 ≤ eta) (hηg : eta ≤ g / 2) (hηe : eta ≤ eps / 4)
    (hP : P.conjTranspose = P) (hPP : P * P = P) (htrace : 0 < P.trace.re)
    (hx : flatten (A * P) ≠ 0)
    (hres : ‖flatten ((H * A) * P) - (g : ℂ) • flatten (A * P)‖ ≤ eta * ‖flatten (A * P)‖) :
    0 < (P * A.conjTranspose * (H * A)).trace.re / P.trace.re ∧
      (P * (H * A).conjTranspose * (H * A)).trace.re / P.trace.re <
        (g + eps) * ((P * A.conjTranspose * (H * A)).trace.re / P.trace.re) := by
  obtain ⟨hfirst, hsecond⟩ :=
    moments_of_residual (flatten (A * P)) (flatten ((H * A) * P)) hg he hη hηg hηe hx hres
  rw [flatten_inner, trace_ground_sandwich P A (H * A) hP hPP] at hfirst
  rw [flatten_norm_sq, flatten_inner, trace_ground_sandwich P A (H * A) hP hPP,
    trace_ground_sandwich P (H * A) (H * A) hP hPP] at hsecond
  refine ⟨div_pos hfirst htrace, ?_⟩
  rw [← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right htrace).mpr hsecond

/-- Conversion from a padded canonical-cup residual witness to the signed spin target. -/
theorem frozen_target_of_canonical_witnesses
    (h : ∀ (d : ℕ), 3 ≤ d → ∀ eta : ℝ, 0 < eta →
      ∃ m : ℕ, 1 ≤ m ∧
      ∃ (P : Matrix (Word d (m + 2)) (Word d (m + 2)) ℂ) (A : Matrix (Word d m) (Word d m) ℂ),
        P.conjTranspose = P ∧ P * P = P ∧
        (∀ x : Word d (m + 2) → ℂ, P.mulVec x = x ↔ (cupHamiltonian d m).mulVec x = 0) ∧
        0 < P.trace.re ∧
        flatten (pad A * P) ≠ 0 ∧
        ‖flatten (((cupHamiltonian d m) * pad A) * P) -
            ((gapEnergy d : ℝ) : ℂ) • flatten (pad A * P)‖ ≤ eta * ‖flatten (pad A * P)‖) :
    SignedLocalGapClaim := by
  intro d hd eps he
  let g := gapEnergy d
  have hg : 0 < g := energy_pos d hd
  let eta := min (g / 2) (eps / 4)
  have hη : 0 < eta := lt_min (by positivity) (by positivity)
  obtain ⟨m, hm, P, A, hP, hPP, hker, htrace, hx, hres⟩ := h d hd eta hη
  let bit : Fin (m + 2) → Bool := oddSite
  let H := cupHamiltonian d m
  let Q := gauge bit P
  let A' := gauge (fun j => bit j.castSucc.succ) A
  have hpad : pad A' = gauge bit (pad A) := (gauge_pad bit A).symm
  have hQ : Q.conjTranspose = Q := by
    simp [Q, gauge_adj, hP]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    rw [← gauge_mul, hPP]
  have hQtrace : Q.trace = P.trace := gauge_trace bit P
  have hQker (x : Word d (m + 2) → ℂ) :
      Q.mulVec x = x ↔ (gauge bit H).mulVec x = 0 := by
    obtain ⟨y, rfl⟩ := (gaugeVec_surjective bit) x
    dsimp only [Q]
    rw [gauge_mulVec, gauge_mulVec, ← gaugeVec_zero (d := d) bit]
    exact ((gaugeVec_injective bit).eq_iff).trans ((hker y).trans (gaugeVec_injective bit).eq_iff.symm)
  have htarget (u v : Word d (m + 2)) : gauge bit H u v =
      ∑ i : Fin (m + 1),
        if (u i.castSucc).val + (u i.succ).val = d - 1 ∧
            (v i.castSucc).val + (v i.succ).val = d - 1 then
          ((-1 : ℂ) ^ ((u i.castSucc).val + (v i.castSucc).val) / (d : ℂ)) *
            (∏ j, if j = i.castSucc ∨ j = i.succ ∨ u j = v j then (1 : ℂ) else 0)
        else 0 := by
    dsimp only [H, cupHamiltonian]
    rw [gauge_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => gauge_bond_eq_target i u v
  obtain ⟨hfirst, hsecond⟩ := canonical_moments_of_residual H P (pad A) g eps eta
    hg he hη.le (min_le_left _ _) (min_le_right _ _) hP hPP htrace hx hres
  have hgauge_first :
      (Q * (pad A').conjTranspose * (gauge bit H * pad A')).trace =
        (P * (pad A).conjTranspose * (H * pad A)).trace := by
    dsimp only [Q]
    rw [hpad, gauge_adj, ← gauge_mul, ← gauge_mul, ← gauge_mul, gauge_trace]
  have hgauge_second :
      (Q * (gauge bit H * pad A').conjTranspose * (gauge bit H * pad A')).trace =
        (P * (H * pad A).conjTranspose * (H * pad A)).trace := by
    dsimp only [Q]
    rw [hpad, ← gauge_mul, gauge_adj, ← gauge_mul, ← gauge_mul, gauge_trace]
  refine ⟨m, hm, ?_⟩
  dsimp only
  have ht : signedHamiltonian d m = gauge bit H := Matrix.ext fun u v => (htarget u v).symm
  rw [ht]
  refine ⟨Q, hQ, hQQ, hQker, ?_, A', ?_⟩
  · simpa only [hQtrace] using htrace
  · simpa only [hgauge_first, hgauge_second, hQtrace] using And.intro hfirst hsecond

end MixedSinglet
