import Mathlib

open scoped BigOperators InnerProductSpace

namespace MixedSinglet

section ProjectionEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem projection_inner (P : E →ₗ[ℂ] E) (hP : P.IsSymmetric)
    (hPP : ∀ x, P (P x) = P x) (x : E) :
    Complex.re ⟪x, P x⟫_ℂ = ‖P x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (P x), hP x (P x), hPP]
  rfl

private theorem projection_far_nonneg (P Q : E →ₗ[ℂ] E)
    (hP : P.IsSymmetric) (hPP : ∀ x, P (P x) = P x)
    (hQ : Q.IsSymmetric) (hQQ : ∀ x, Q (Q x) = Q x)
    (hPQ : ∀ x, P (Q x) = Q (P x)) (x : E) :
    0 ≤ Complex.re ⟪P x, Q x⟫_ℂ := by
  have heq : ⟪P x, Q x⟫_ℂ = ⟪Q x, P (Q x)⟫_ℂ := by
    calc
      _ = ⟪x, P (Q x)⟫_ℂ := hP _ _
      _ = ⟪x, Q (P (Q x))⟫_ℂ := by rw [← hPQ, hQQ]
      _ = _ := (hQ _ _).symm
  rw [heq, projection_inner P hP hPP]
  positivity

private theorem projection_near_lower
    (P Q : E →ₗ[ℂ] E) (hP : P.IsSymmetric) (hQ : Q.IsSymmetric)
    (hPP : ∀ x, P (P x) = P x) (hQQ : ∀ x, Q (Q x) = Q x)
    {c : ℝ} (hc : 0 ≤ c) (hQPQ : ∀ x, Q (P (Q x)) = ((c ^ 2 : ℝ) : ℂ) • Q x)
    (x : E) :
    -(c * (‖P x‖ ^ 2 + ‖Q x‖ ^ 2)) ≤ 2 * Complex.re ⟪P x, Q x⟫_ℂ := by
  have hn : ‖P (Q x)‖ ^ 2 = (c * ‖Q x‖) ^ 2 := by
    rw [← projection_inner P hP hPP, hQ x (P (Q x)), hQPQ]
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      projection_inner Q hQ hQQ, mul_pow]
  have hnorm : ‖P (Q x)‖ = c * ‖Q x‖ := by
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hn
  have hinner : ⟪P x, Q x⟫_ℂ = ⟪P x, P (Q x)⟫_ℂ := by
    rw [← hP, hPP]
  have hbound := (Complex.abs_re_le_norm (⟪P x, P (Q x)⟫_ℂ)).trans
    (norm_inner_le_norm (P x) (P (Q x)))
  rw [← hinner, hnorm] at hbound
  have hlo := (abs_le.mp hbound).1
  have hsq : 0 ≤ c * (‖P x‖ - ‖Q x‖) ^ 2 := mul_nonneg hc (sq_nonneg _)
  linarith [show c * (‖P x‖ - ‖Q x‖) ^ 2 =
    c * (‖P x‖ ^ 2 + ‖Q x‖ ^ 2) - 2 * (‖P x‖ * (c * ‖Q x‖)) by ring]

private theorem projection_chain_norm_lower
    (p : ℕ → E →ₗ[ℂ] E) (n : ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j → ∀ x, p i (p j x) = p j (p i x))
    {c : ℝ} (hc : 0 ≤ c)
    (hnear : ∀ i x, p (i + 1) (p i (p (i + 1) x)) = ((c ^ 2 : ℝ) : ℂ) • p (i + 1) x)
    (x : E) :
    (1 - 2 * c) * (∑ i ∈ Finset.range n, ‖p i x‖ ^ 2) ≤
      ‖∑ i ∈ Finset.range n, p i x‖ ^ 2 := by
  have hstrong (k : ℕ) : (1 - 2 * c) * (∑ i ∈ Finset.range (k+1), ‖p i x‖ ^ 2) +
      c * ‖p k x‖ ^ 2 ≤ ‖∑ i ∈ Finset.range (k+1), p i x‖ ^ 2 := by
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one]
      have hp : 0 ≤ c * ‖p 0 x‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      linarith
    | succ k ih =>
      have hcross : -(c * (‖p k x‖ ^ 2 + ‖p (k+1) x‖ ^ 2)) ≤
          2 * Complex.re ⟪∑ i ∈ Finset.range (k+1), p i x, p (k+1) x⟫_ℂ := by
        rw [sum_inner, Finset.sum_range_succ]
        change _ ≤ 2 * Complex.reAddGroupHom ((_ : ℂ) + _)
        rw [map_add, map_sum]
        have hpos : 0 ≤ ∑ i ∈ Finset.range k, Complex.reAddGroupHom ⟪p i x, p (k+1) x⟫_ℂ := by
          apply Finset.sum_nonneg
          intro i hi
          have hi' := Finset.mem_range.mp hi
          exact projection_far_nonneg _ _ (hsym i) (hidem i) (hsym (k+1)) (hidem (k+1))
            (hfar i (k+1) (by omega)) x
        have hlo := projection_near_lower _ _ (hsym k) (hsym (k+1))
          (hidem k) (hidem (k+1)) hc (hnear k) x
        change 0 ≤ ∑ i ∈ Finset.range k, Complex.re ⟪p i x, p (k+1) x⟫_ℂ at hpos
        change _ ≤ 2 * ((∑ i ∈ Finset.range k, Complex.re ⟪p i x, p (k+1) x⟫_ℂ) +
          Complex.re ⟪p k x, p (k+1) x⟫_ℂ)
        linarith
      rw [Finset.sum_range_succ (fun i => p i x) (k+1), norm_add_sq (𝕜 := ℂ),
        Finset.sum_range_succ (fun i => ‖p i x‖ ^ 2) (k+1)]
      have hlast : 0 ≤ c * ‖p (k+1) x‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
      change _ ≤ _ + 2 * Complex.re ⟪∑ i ∈ Finset.range (k+1), p i x, p (k+1) x⟫_ℂ + _
      linarith
  cases n with
  | zero => simp
  | succ k =>
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))) (hstrong k)

private theorem projectionChain_pairing_eq_sum
    (p : ℕ → E →ₗ[ℂ] E) (n : ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x) (x : E) :
    Complex.re ⟪x, (∑ i ∈ Finset.range n, p i) x⟫_ℂ =
      ∑ i ∈ Finset.range n, ‖p i x‖ ^ 2 := by
  rw [LinearMap.sum_apply, inner_sum]
  change Complex.reAddGroupHom (∑ i ∈ Finset.range n, ⟪x, p i x⟫_ℂ) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => projection_inner _ (hsym i) (hidem i) x)

/-- The open-chain sum of projections satisfies the quadratic spectral-gap bound
when the nearest-neighbor overlap is `c`. -/
theorem projectionChain_energy_inequality
    (p : ℕ → E →ₗ[ℂ] E) (n : ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j → ∀ x, p i (p j x) = p j (p i x))
    {c : ℝ} (hc : 0 ≤ c)
    (hnear : ∀ i x, p (i + 1) (p i (p (i + 1) x)) = ((c ^ 2 : ℝ) : ℂ) • p (i + 1) x)
    (x : E) :
    (1 - 2 * c) * Complex.re ⟪x, (∑ i ∈ Finset.range n, p i) x⟫_ℂ ≤
      ‖(∑ i ∈ Finset.range n, p i) x‖ ^ 2 := by
  rw [projectionChain_pairing_eq_sum p n hsym hidem, LinearMap.sum_apply]
  exact projection_chain_norm_lower p n hsym hidem hfar hc hnear x

end ProjectionEstimates

section SpectralGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]

/-- A nonnegative symmetric map with quadratic lower bound on its square has
the corresponding Rayleigh bound on the orthogonal complement of its kernel. -/
theorem gap_of_square_lower (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (γ : ℝ)
    (hpos : ∀ x, 0 ≤ Complex.re ⟪x, H x⟫_ℂ)
    (hsq : ∀ x, γ * Complex.re ⟪x, H x⟫_ℂ ≤ ‖H x‖ ^ 2)
    (x : E) (hx : ∀ y, H y = 0 → ⟪y, x⟫_ℂ = 0) :
    γ * ‖x‖ ^ 2 ≤ Complex.re ⟪x, H x⟫_ℂ := by
  let dim := Module.finrank ℂ E
  let b := hH.eigenvectorBasis (rfl : Module.finrank ℂ E = dim)
  let eig := hH.eigenvalues (rfl : Module.finrank ℂ E = dim)
  have heig (i : Fin dim) : H (b i) = (eig i : ℂ) • b i := hH.apply_eigenvectorBasis rfl i
  have hRay (i : Fin dim) : Complex.re ⟪b i, H (b i)⟫_ℂ = eig i := by
    rw [heig]
    have hn := b.orthonormal.norm_eq_one i
    simp [inner_self_eq_norm_sq_to_K, hn]
  have hEval (i : Fin dim) : ‖H (b i)‖ ^ 2 = (eig i) ^ 2 := by
    have hn := b.orthonormal.norm_eq_one i
    rw [heig, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heig_gap (i : Fin dim) (hne : eig i ≠ 0) : γ ≤ eig i := by
    have hp := hpos (b i)
    have hsq' := hsq (b i)
    rw [hRay] at hp
    rw [hRay, hEval, pow_two] at hsq'
    exact le_of_mul_le_mul_right hsq' (lt_of_le_of_ne hp (Ne.symm hne))
  have hz (i : Fin dim) (hi : eig i = 0) : b.repr x i = 0 := by
    rw [OrthonormalBasis.repr_apply_apply]
    apply hx
    rw [heig, hi, Complex.ofReal_zero, zero_smul]
  have hrw (i : Fin dim) : b.repr (H x) i = (eig i : ℂ) * b.repr x i :=
    hH.eigenvectorBasis_apply_self_apply rfl x i
  have hcoord (i : Fin dim) :
      Complex.re ⟪b.repr x i, b.repr (H x) i⟫_ℂ = eig i * ‖b.repr x i‖ ^ 2 := by
    rw [hrw]
    change Complex.re ⟪b.repr x i, (eig i : ℂ) • b.repr x i⟫_ℂ = _
    rw [inner_smul_right]
    simp only [inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change eig i * Complex.re ((‖b.repr x i‖ : ℂ) ^ 2) = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm : ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
    simpa using EuclideanSpace.norm_sq_eq (b.repr x)
  rw [hnorm, Finset.mul_sum, ← b.repr.inner_map_map, PiLp.inner_apply]
  change _ ≤ Complex.reAddGroupHom (∑ i, ⟪b.repr x i, b.repr (H x) i⟫_ℂ)
  rw [map_sum]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ Complex.re ⟪b.repr x i, b.repr (H x) i⟫_ℂ
  rw [hcoord]
  by_cases hi : eig i = 0
  · simp [hz i hi]
  · exact mul_le_mul_of_nonneg_right (heig_gap i hi) (sq_nonneg _)

/-- The lower bound on the sum of bond energies after removing the common kernel. -/
theorem projectionChain_rayleigh_gap
    (p : ℕ → E →ₗ[ℂ] E) (n : ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j → ∀ x, p i (p j x) = p j (p i x))
    {c : ℝ} (hc : 0 ≤ c)
    (hnear : ∀ i x, p (i + 1) (p i (p (i + 1) x)) = ((c ^ 2 : ℝ) : ℂ) • p (i + 1) x)
    (x : E) (hx : ∀ y, (∀ i < n, p i y = 0) → ⟪y, x⟫_ℂ = 0) :
    (1 - 2 * c) * ‖x‖ ^ 2 ≤ ∑ i ∈ Finset.range n, ‖p i x‖ ^ 2 := by
  let H : E →ₗ[ℂ] E := ∑ i ∈ Finset.range n, p i
  have hr (v : E) : Complex.re ⟪v, H v⟫_ℂ = ∑ i ∈ Finset.range n, ‖p i v‖ ^ 2 :=
    projectionChain_pairing_eq_sum p n hsym hidem v
  have hH : H.IsSymmetric := by
    intro v w
    simp only [H, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun i _ => hsym i v w)
  rw [← hr]
  apply gap_of_square_lower H hH (1 - 2 * c)
  · intro v
    rw [hr]
    positivity
  · exact projectionChain_energy_inequality p n hsym hidem hfar hc hnear
  · intro y hy
    apply hx y
    intro i hi
    have htotal := hr y
    rw [hy] at htotal
    simp only [inner_zero_right, Complex.zero_re] at htotal
    have hle := Finset.single_le_sum
      (f := fun j => ‖p j y‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)
    rw [← htotal] at hle
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (p i y)])

end SpectralGap

section LocalFilter

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Apply the complements of the listed bond projections in list order. -/
def projectionSweep (p : ℕ → E →ₗ[ℂ] E) : List ℕ → E → E
  | [], x => x
  | i :: rest, x => projectionSweep p rest (x - p i x)

private theorem projectionSweep_filter_eq (p : ℕ → E →ₗ[ℂ] E) (s : ℕ → Bool)
    (l : List ℕ) (x : E)
    (hcomm : l.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hzero : ∀ i ∈ l, s i = false → p i x = 0) :
    projectionSweep p (l.filter s) x = projectionSweep p l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcomm
    have hnext : ∀ j ∈ l, s j = false → p j (x - p i x) = 0 := by
      intro j hj hsj
      rw [map_sub, ← hhead j hj, hzero j (by simp [hj]) hsj, map_zero, sub_zero]
    rw [List.filter_cons]
    cases hs : s i
    · simp only [Bool.false_eq_true, ite_false, projectionSweep]
      rw [hzero i (by simp) hs, sub_zero]
      exact ih x htail (fun j hj => hzero j (by simp [hj]))
    · simp only [ite_true, projectionSweep]
      exact ih (x - p i x) htail hnext

private theorem projectionSweep_preserves_zero (p : ℕ → E →ₗ[ℂ] E)
    (l : List ℕ) (x : E) (i : ℕ) (hx : p i x = 0)
    (hcomm : ∀ j ∈ l, ∀ y, p i (p j y) = p j (p i y)) :
    p i (projectionSweep p l x) = 0 := by
  induction l generalizing x with
  | nil => exact hx
  | cons j l ih =>
    change p i (projectionSweep p l (x - p j x)) = 0
    apply ih
    · rw [map_sub, hcomm j (by simp), hx, map_zero, sub_zero]
    · exact fun k hk => hcomm k (by simp [hk])

def inBondInterval (center radius i : ℕ) : Bool :=
  decide (i ≤ center + radius ∧ center ≤ i + radius)

/-- The output after a layer has no violations at distance more than one from the
old supported interval. The pruned layer agrees exactly with the full layer. -/
theorem projectionSweep_local (p : ℕ → E →ₗ[ℂ] E) (l : List ℕ) (x : E)
    (center radius : ℕ)
    (hcomm : l.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hfar : ∀ i j, i + 1 < j ∨ j + 1 < i → ∀ y, p i (p j y) = p j (p i y))
    (hx : ∀ i, inBondInterval center radius i = false → p i x = 0) :
    projectionSweep p (l.filter (inBondInterval center radius)) x =
        projectionSweep p l x ∧
      ∀ i, inBondInterval center (radius + 1) i = false →
        p i (projectionSweep p l x) = 0 := by
  have heq := projectionSweep_filter_eq p _ l x hcomm (fun i _ => hx i)
  refine ⟨heq, fun i hi => ?_⟩
  rw [← heq]
  apply projectionSweep_preserves_zero
  · apply hx
    simp only [inBondInterval, decide_eq_false_iff_not] at hi ⊢
    omega
  · intro j hj
    have Hj := (List.mem_filter.mp hj).2
    simp only [inBondInterval, decide_eq_true_eq] at Hj
    simp only [inBondInterval, decide_eq_false_iff_not] at hi
    exact hfar i j (by omega)

/-- Apply the first `n` layers, from index zero upwards. -/
def projectionLayers (p : ℕ → E →ₗ[ℂ] E) (layers : ℕ → List ℕ) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => projectionSweep p (layers n) (projectionLayers p layers x n)

/-- Starting with violations at only one bond, the first `n` layers can be
pruned to radius `j` around that bond in layer `j`. -/
theorem projectionLayers_local (p : ℕ → E →ₗ[ℂ] E) (layers : ℕ → List ℕ)
    (x : E) (center n : ℕ)
    (hcomm : ∀ k, (layers k).Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hfar : ∀ i j, i + 1 < j ∨ j + 1 < i → ∀ y, p i (p j y) = p j (p i y))
    (hx : ∀ i, i ≠ center → p i x = 0) :
    projectionLayers p (fun k => (layers k).filter (inBondInterval center k)) x n =
        projectionLayers p layers x n ∧
      ∀ i, inBondInterval center n i = false → p i (projectionLayers p layers x n) = 0 := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi => hx i ?_⟩
    simp only [inBondInterval, decide_eq_false_iff_not] at hi
    omega
  | succ n ih =>
    have hstep := projectionSweep_local p (layers n) (projectionLayers p layers x n)
      center n (hcomm n) hfar ih.2
    simpa only [projectionLayers, ih.1] using hstep

end LocalFilter

section SweepContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (p : ℕ → E →ₗ[ℂ] E)

private theorem projection_step_norm_sq (i : ℕ) (hP : (p i).IsSymmetric)
    (hi : ∀ x, p i (p i x) = p i x) (x : E) :
    ‖x - p i x‖ ^ 2 + ‖p i x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hinner := projection_inner (p i) hP hi x
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖x‖ ^ 2 - 2 * Complex.re ⟪x, p i x⟫_ℂ + ‖p i x‖ ^ 2 + ‖p i x‖ ^ 2 = _
  linarith

private theorem projection_step_norm_le (i : ℕ) (hP : (p i).IsSymmetric)
    (hi : ∀ x, p i (p i x) = p i x) (x : E) :
    ‖x - p i x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [projection_step_norm_sq p i hP hi x, sq_nonneg ‖p i x‖]

private theorem projection_norm_le (i : ℕ) (hP : (p i).IsSymmetric)
    (hi : ∀ x, p i (p i x) = p i x) (x : E) :
    ‖p i x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [projection_step_norm_sq p i hP hi x, sq_nonneg ‖x - p i x‖]

private theorem projectionSweep_norm_le (l : List ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x) (x : E) :
    ‖projectionSweep p l x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    exact (ih (x - p i x)).trans (projection_step_norm_le p i (hsym i) (hidem i) x)

private theorem projectionSweep_annihilates_mem (l : List ℕ)
    (hidem : ∀ i x, p i (p i x) = p i x)
    (hcomm : l.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (x : E) (i : ℕ) (hi : i ∈ l) : p i (projectionSweep p l x) = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcomm
    rcases List.mem_cons.mp hi with rfl | hi
    · change p i (projectionSweep p l (x - p i x)) = 0
      apply projectionSweep_preserves_zero
      · rw [map_sub, hidem, sub_self]
      · exact hhead
    · exact ih htail (x - p j x) hi

private theorem projectionSweep_inner_fixed (l : List ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (x y : E) (hy : ∀ i ∈ l, p i y = 0) :
    ⟪y, projectionSweep p l x⟫_ℂ = ⟪y, x⟫_ℂ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change ⟪y, projectionSweep p l (x - p i x)⟫_ℂ = _
    rw [ih (x - p i x) (fun j hj => hy j (by simp [hj])), inner_sub_right,
      ← hsym i y x, hy i (by simp)]
    simp

private def sweepHistory : List ℕ → E → List (ℕ × ℝ)
  | [], _ => []
  | i :: l, x => (i, ‖p i x‖) :: sweepHistory l (x - p i x)

private theorem sweepHistory_indices (l : List ℕ) (x : E) :
    (sweepHistory p l x).map Prod.fst = l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [sweepHistory, ih]

private theorem sweepHistory_nodup (l : List ℕ) (x : E) (hl : l.Nodup) :
    (sweepHistory p l x).Nodup := by
  rw [← sweepHistory_indices p l x] at hl
  exact hl.of_map _

private theorem sweepHistory_sq_sum (l : List ℕ) (x : E)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x) :
    ‖projectionSweep p l x‖ ^ 2 + ((sweepHistory p l x).map fun j => j.2 ^ 2).sum = ‖x‖ ^ 2 := by
  induction l generalizing x with
  | nil => simp [sweepHistory, projectionSweep]
  | cons i l ih =>
    simp only [sweepHistory, projectionSweep, List.map_cons, List.sum_cons]
    have heq := ih (x - p i x)
    linarith [projection_step_norm_sq p i (hsym i) (hidem i) x]

private def adjacentBonds (i j : ℕ) : Bool := decide (i + 1 = j ∨ j + 1 = i)

private theorem violation_norm_le_history (l : List ℕ) (x : E) (i : ℕ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j ∨ j + 1 < i → ∀ y, p i (p j y) = p j (p i y))
    (hli : i ∉ l) :
    ‖p i (projectionSweep p l x)‖ ≤ ‖p i x‖ +
      (((sweepHistory p l x).filter fun item => adjacentBonds i item.1).map Prod.snd).sum := by
  induction l generalizing x with
  | nil => simp [projectionSweep, sweepHistory]
  | cons j l ih =>
    have htail : i ∉ l := fun hi => hli (by simp [hi])
    have hij : i ≠ j := fun hij => hli (by simp [hij])
    have hprev := ih (x - p j x) htail
    by_cases hnear : adjacentBonds i j = true
    · have hstep : ‖p i (x - p j x)‖ ≤ ‖p i x‖ + ‖p j x‖ := by
        rw [map_sub]
        exact (norm_sub_le _ _).trans (add_le_add_right (projection_norm_le p i (hsym i)
          (hidem i) (p j x)) _)
      simp only [projectionSweep, sweepHistory, List.filter_cons, hnear, ite_true, List.map_cons,
        List.sum_cons] at *
      linarith
    · have hfar' : i + 1 < j ∨ j + 1 < i := by
        simp [adjacentBonds] at hnear
        omega
      have hstep : ‖p i (x - p j x)‖ ≤ ‖p i x‖ := by
        rw [map_sub, hfar i j hfar']
        exact projection_step_norm_le p j (hsym j) (hidem j) (p i x)
      have hz : adjacentBonds i j = false := Bool.eq_false_iff.mpr hnear
      simp only [projectionSweep, sweepHistory, List.filter_cons, hz, Bool.false_eq_true,
        ite_false] at *
      linarith

private theorem sweepHistory_index_injective (l : List ℕ) (x : E) (hl : l.Nodup)
    {a b : ℕ × ℝ} (ha : a ∈ sweepHistory p l x) (hb : b ∈ sweepHistory p l x)
    (hab : a.1 = b.1) : a = b := by
  induction l generalizing x with
  | nil => simp [sweepHistory] at ha
  | cons i l ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hl
    simp only [sweepHistory, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exfalso
      apply hnot
      rw [← sweepHistory_indices p l (x - p i x)]
      exact List.mem_map.mpr ⟨b, hb, hab.symm⟩
    · exfalso
      apply hnot
      rw [← sweepHistory_indices p l (x - p i x)]
      exact List.mem_map.mpr ⟨a, ha, hab⟩
    · exact ih (x - p i x) hnd ha hb

private theorem adjacentBonds_mem_pair {i j : ℕ} (h : adjacentBonds i j = true) :
    j ∈ ({i - 1, i + 1} : Finset ℕ) := by
  simp only [adjacentBonds, decide_eq_true_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem adjacentBonds_comm (i j : ℕ) :
    adjacentBonds i j = adjacentBonds j i := by
  simp [adjacentBonds, or_comm]

private theorem history_near_card_le_two (l : List ℕ) (x : E) (hl : l.Nodup) (i : ℕ) :
    ((sweepHistory p l x).toFinset.filter fun h => adjacentBonds i h.1 = true).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := {i - 1, i + 1}) Prod.fst ?_ ?_).trans
    Finset.card_le_two
  · intro pair hp
    exact adjacentBonds_mem_pair (Finset.mem_filter.mp hp).2
  · intro a ha b hb he
    exact sweepHistory_index_injective p l x hl
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
      (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) he

/-- The sum of the final squared violations of two commuting layers is
bounded by four times the squared norm lost during the sweep. -/
theorem projectionSweep_two_layers_energy
    (n : ℕ) (first second : List ℕ) (x : E)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j ∨ j + 1 < i → ∀ y, p i (p j y) = p j (p i y))
    (hc₁ : first.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hc₂ : second.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hnd : second.Nodup) (hcover : ∀ i < n, i ∈ first ∨ i ∈ second) :
    let y := projectionSweep p first x
    let z := projectionSweep p second y
    (∑ i ∈ Finset.range n, ‖p i z‖ ^ 2) ≤ 4 * (‖x‖ ^ 2 - ‖z‖ ^ 2) := by
  classical
  let y := projectionSweep p first x
  let z := projectionSweep p second y
  let hist := (sweepHistory p second y).toFinset
  let nearHist (i : ℕ) := hist.filter fun h => adjacentBonds i h.1 = true
  have hb' := sweepHistory_nodup p second y hnd
  have heach (i : ℕ) (hi : i < n) :
      ‖p i z‖ ^ 2 ≤ 2 * (∑ a ∈ nearHist i, a.2 ^ 2) := by
    by_cases himem : i ∈ second
    · have hz : p i z = 0 := projectionSweep_annihilates_mem p second hidem hc₂ y i himem
      simp [hz]
      positivity
    · have hzer : p i y = 0 :=
        projectionSweep_annihilates_mem p first hidem hc₁ x i ((hcover i hi).resolve_right himem)
      have hb := violation_norm_le_history p second y i hsym hidem hfar himem
      rw [hzer, norm_zero, zero_add, ← List.sum_toFinset Prod.snd (hb'.filter _),
        List.toFinset_filter] at hb
      change ‖p i z‖ ≤ ∑ a ∈ nearHist i, a.2 at hb
      have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb
      have hcs := sq_sum_le_card_mul_sum_sq (s := nearHist i) (f := fun a => a.2)
      have hcard : ((nearHist i).card : ℝ) ≤ 2 := by
        exact_mod_cast history_near_card_le_two p second y hnd i
      exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hbudget :
      (∑ i ∈ Finset.range n, ∑ a ∈ nearHist i, a.2 ^ 2) ≤ 2 * (∑ a ∈ hist, a.2 ^ 2) := by
    simp only [nearHist, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hcard : ((Finset.range n).filter (fun i => adjacentBonds i a.1 = true)).card ≤ 2 := by
      refine (Finset.card_le_card (t := {a.1 - 1, a.1 + 1}) ?_).trans Finset.card_le_two
      intro i hi
      exact adjacentBonds_mem_pair (by
        rw [adjacentBonds_comm]
        exact (Finset.mem_filter.mp hi).2)
    exact_mod_cast hcard
  have hloss := sweepHistory_sq_sum p second y hsym hidem
  rw [← List.sum_toFinset (fun a => a.2 ^ 2) hb'] at hloss
  change ‖z‖ ^ 2 + (∑ a ∈ hist, a.2 ^ 2) = ‖y‖ ^ 2 at hloss
  have hy := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mpr
    (projectionSweep_norm_le p first hsym hidem x)
  change (∑ i ∈ Finset.range n, ‖p i z‖ ^ 2) ≤ _
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => heach i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum] at hsum
  linarith

private theorem projectionSweep_sub (l : List ℕ) (x y : E) :
    projectionSweep p l (x - y) = projectionSweep p l x - projectionSweep p l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    simp only [projectionSweep, map_sub]
    have heq : x - y - (p i x - p i y) = (x - p i x) - (y - p i y) := by abel
    rw [heq, ih]

private theorem projectionSweep_fixed (l : List ℕ) (w : E) (hw : ∀ i ∈ l, p i w = 0) :
    projectionSweep p l w = w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [projectionSweep, hw i (by simp), sub_zero]
    exact ih (fun j hj => hw j (by simp [hj]))

/-- Repeating the two layers contracts the distance to a common-kernel vector
when the initial difference is orthogonal to the common kernel. -/
theorem projectionLayers_alternating_dist_le
    (n : ℕ) (first second : List ℕ) (x w : E) (t : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hsym : ∀ i, (p i).IsSymmetric) (hidem : ∀ i x, p i (p i x) = p i x)
    (hfar : ∀ i j, i + 1 < j ∨ j + 1 < i → ∀ y, p i (p j y) = p j (p i y))
    (hc₁ : first.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hc₂ : second.Pairwise (fun i j => ∀ y, p i (p j y) = p j (p i y)))
    (hnd : second.Nodup) (hcover : ∀ i < n, i ∈ first ∨ i ∈ second)
    (hfirst : ∀ i ∈ first, i < n) (hsecond : ∀ i ∈ second, i < n)
    (hgap : ∀ z, (∀ v, (∀ i < n, p i v = 0) → ⟪v, z⟫_ℂ = 0) →
      γ * ‖z‖ ^ 2 ≤ ∑ i ∈ Finset.range n, ‖p i z‖ ^ 2)
    (hw : ∀ i < n, p i w = 0)
    (hx : ∀ v, (∀ i < n, p i v = 0) → ⟪v, x - w⟫_ℂ = 0) :
    ‖projectionLayers p (fun j => if j % 2 = 0 then first else second) x (2 * t) - w‖ ≤
      (Real.sqrt (4 / (4 + γ))) ^ t * ‖x - w‖ := by
  let layers : ℕ → List ℕ := fun j => if j % 2 = 0 then first else second
  let z (t : ℕ) := projectionLayers p layers x (2 * t) - w
  let ρ := Real.sqrt (4 / (4 + γ))
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hstep (t : ℕ) : z (t+1) = projectionSweep p second (projectionSweep p first (z t)) := by
    have hodd : layers (2*t+1) = second := by simp [layers, Nat.add_mod]
    have heven : layers (2*t) = first := by simp [layers]
    have hsub (l : List ℕ) (v : E) (hl : ∀ i ∈ l, i < n) :
        projectionSweep p l v - w = projectionSweep p l (v - w) := by
      rw [projectionSweep_sub, projectionSweep_fixed p l w (fun i hi => hw i (hl i hi))]
    have ht : 2 * (t+1) = 2*t+1+1 := by omega
    simp only [z, ht, projectionLayers, hodd, heven]
    rw [hsub second _ hsecond, hsub first _ hfirst]
  have hboth (t : ℕ) :
      (∀ v, (∀ i < n, p i v = 0) → ⟪v, z t⟫_ℂ = 0) ∧
      ‖z t‖ ≤ ρ^t * ‖x - w‖ := by
    induction t with
    | zero =>
      simp only [z, projectionLayers, pow_zero, one_mul]
      exact ⟨hx, le_rfl⟩
    | succ t ih =>
      have hortho (v : E) (hv : ∀ i < n, p i v = 0) : ⟪v, z (t+1)⟫_ℂ = 0 := by
        rw [hstep, projectionSweep_inner_fixed p second hsym _ v (fun i hi => hv i (hsecond i hi)),
          projectionSweep_inner_fixed p first hsym _ v (fun i hi => hv i (hfirst i hi))]
        exact ih.1 v hv
      refine ⟨hortho, ?_⟩
      have henergy := projectionSweep_two_layers_energy p n first second (z t)
        hsym hidem hfar hc₁ hc₂ hnd hcover
      dsimp only at henergy
      rw [← hstep] at henergy
      have hcombined := (hgap (z (t+1)) hortho).trans henergy
      have hdenom : 0 < 4 + γ := by linarith
      have hrhoSq : ρ^2 = 4 / (4+γ) := Real.sq_sqrt (by positivity)
      have hsquared : ‖z (t+1)‖ ^ 2 ≤ (ρ * ‖z t‖) ^ 2 := by
        rw [mul_pow, hrhoSq, div_mul_eq_mul_div]
        apply (le_div_iff₀ hdenom).mpr
        linarith
      have hnorm := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp hsquared
      rw [pow_succ']
      exact hnorm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hρ)
  exact (hboth t).2

end SweepContraction

end MixedSinglet
