import Ground
import Deletion
import Filter
import Moments

open Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace MixedSinglet

private theorem toEuclidean_mul_apply {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq β] [DecidableEq κ]
    (A : Matrix α β ℂ) (B : Matrix β κ ℂ) (x : EuclideanSpace ℂ κ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Extend the chain of bond maps by zero beyond the last bond. -/
noncomputable def chainBond (d n i : ℕ) : ChainSpace d (n+2) →ₗ[ℂ] ChainSpace d (n+2) :=
  if h : i < n + 1 then (bond d n ⟨i,h⟩).toEuclideanLin else 0

/-- The complementary filter gate at a bond, in matrix coordinates. -/
noncomputable def bondComplement (d n i : ℕ) : Matrix (Word d (n+2)) (Word d (n+2)) ℂ :=
  if h : i < n + 1 then 1 - bond d n ⟨i,h⟩ else 1

/-- All valid bonds of the parity specified by the layer index. -/
def alternatingBondLayer (n k : ℕ) : List ℕ :=
  (List.range (n+1)).filter fun i => decide (i % 2 = k % 2)

/-- Matrix of a sequence of complementary bond gates, with the head acting first. -/
noncomputable def chainFilterLayerMatrix (d n : ℕ) :
    List ℕ → Matrix (Word d (n+2)) (Word d (n+2)) ℂ
  | [] => 1
  | i :: rest => chainFilterLayerMatrix d n rest * bondComplement d n i

/-- Product of the first layers restricted to an increasing radius about the seam. -/
noncomputable def chainFilterMatrix (d n seam : ℕ) :
    ℕ → Matrix (Word d (n+2)) (Word d (n+2)) ℂ
  | 0 => 1
  | k+1 =>
    chainFilterLayerMatrix d n ((alternatingBondLayer n k).filter (inBondInterval seam k)) *
      chainFilterMatrix d n seam k

/-- The deletion is between compressed bonds of indices `seam` and `seam+1`. -/
noncomputable def filteredDeletion (d t : ℕ) (a b : Fin d) :
    Matrix (Word d ((6*t+2)+2)) (Word d (((6*t+2)+2)+2)) ℂ :=
  chainFilterMatrix d (6*t+2) (3*t+1) (2*t) *
    deletePair d ((6*t+2)+2) (⟨3*t+2, by omega⟩ : Fin (((6*t+2)+2)+1)) a b

private theorem bondComplement_apply (d n i : ℕ) (v : ChainSpace d (n+2)) :
    (bondComplement d n i).toEuclideanLin v = v - chainBond d n i v := by
  by_cases hi : i < n + 1
  · simp only [bondComplement, chainBond, dite_eq_left hi, map_sub, LinearMap.sub_apply]
    congr 1
    apply WithLp.ofLp_injective
    simp
  · simp only [bondComplement, chainBond, dite_eq_right hi, LinearMap.zero_apply, sub_zero]
    apply WithLp.ofLp_injective
    simp

private theorem chainFilterLayerMatrix_apply (d n : ℕ) (l : List ℕ) (x : ChainSpace d (n+2)) :
    (chainFilterLayerMatrix d n l).toEuclideanLin x = projectionSweep (chainBond d n) l x := by
  induction l generalizing x with
  | nil =>
    change (1 : Matrix (Word d (n+2)) (Word d (n+2)) ℂ).toEuclideanLin x = x
    apply WithLp.ofLp_injective
    simp
  | cons i l ih =>
    rw [chainFilterLayerMatrix, toEuclidean_mul_apply, bondComplement_apply, ih]
    rfl

private theorem chainFilterMatrix_apply (d n seam k : ℕ) (x : ChainSpace d (n+2)) :
    (chainFilterMatrix d n seam k).toEuclideanLin x =
      projectionLayers (chainBond d n)
        (fun j => (alternatingBondLayer n j).filter (inBondInterval seam j)) x k := by
  induction k with
  | zero =>
    apply WithLp.ofLp_injective
    simp [chainFilterMatrix, projectionLayers]
  | succ k ih =>
    rw [chainFilterMatrix, toEuclidean_mul_apply, chainFilterLayerMatrix_apply, ih]
    rfl

private theorem chainBond_symmetric (d n i : ℕ) : (chainBond d n i).IsSymmetric := by
  by_cases h : i < n + 1
  · rw [chainBond, dite_eq_left h]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (bond_adjoint _)
  · simp [chainBond, h]

private theorem chainBond_idem (d n : ℕ) (hd : d ≠ 0) (i : ℕ) (v : ChainSpace d (n+2)) :
    chainBond d n i (chainBond d n i v) = chainBond d n i v := by
  by_cases h : i < n + 1
  · rw [chainBond, dite_eq_left h, ← toEuclidean_mul_apply, bond_mul_self hd]
  · simp [chainBond, h]

private theorem bond_comm_general {d n : ℕ} (i j : Fin (n+1)) (h : i.val+1 < j.val) :
    bond d n i * bond d n j = bond d n j * bond d n i := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  exact bond_mul_bond_comm_of_disjoint i j h

private theorem chainBond_far (d n i j : ℕ) (hij : i + 1 < j ∨ j + 1 < i)
    (v : ChainSpace d (n+2)) : chainBond d n i (chainBond d n j v) =
      chainBond d n j (chainBond d n i v) := by
  by_cases hi : i < n+1 <;> by_cases hj : j < n+1
  · simp only [chainBond, dite_eq_left hi, dite_eq_left hj]
    rw [← toEuclidean_mul_apply, ← toEuclidean_mul_apply]
    rcases hij with h | h
    · rw [bond_comm_general _ _ h]
    · rw [bond_comm_general ⟨j,hj⟩ ⟨i,hi⟩ h]
  · simp [chainBond, hi, hj]
  · simp [chainBond, hi, hj]
  · simp [chainBond, hi, hj]

private theorem chainBond_near (d n i : ℕ) (v : ChainSpace d (n+2)) :
    chainBond d n (i+1) (chainBond d n i (chainBond d n (i+1) v)) =
      (((1 / (d : ℝ))^2 : ℝ) : ℂ) • chainBond d n (i+1) v := by
  by_cases h : i + 1 < n+1
  · have hi : i < n+1 := by omega
    let j : Fin n := ⟨i, by omega⟩
    simp only [chainBond, dite_eq_left h, dite_eq_left hi]
    rw [← toEuclidean_mul_apply, ← toEuclidean_mul_apply]
    change (bond d n j.succ * bond d n j.castSucc * bond d n j.succ).toEuclideanLin v = _
    rw [bond_adjacent_mul_mul_rev, map_smul, LinearMap.smul_apply]
    have hscalar : ((((1 / (d : ℝ))^2 : ℝ) : ℂ)) = ((d : ℂ)⁻¹)^2 := by
      push_cast
      simp [one_div]
    rw [hscalar]
    congr 1
  · simp [chainBond, h]

private theorem alternatingBondLayer_nodup (n k : ℕ) :
    (alternatingBondLayer n k).Nodup :=
  (List.nodup_range).filter _

private theorem alternatingBondLayer_mem {n k i : ℕ} :
    i ∈ alternatingBondLayer n k ↔ i < n+1 ∧ i % 2 = k % 2 := by
  simp [alternatingBondLayer]

private theorem alternatingBondLayer_pairwise (d n k : ℕ) :
    (alternatingBondLayer n k).Pairwise
      (fun i j => ∀ v, chainBond d n i (chainBond d n j v) =
        chainBond d n j (chainBond d n i v)) := by
  have hn := alternatingBondLayer_nodup n k
  apply List.pairwise_iff_get.mpr
  intro i j hij v
  have hne : (alternatingBondLayer n k).get i ≠ (alternatingBondLayer n k).get j :=
    (List.pairwise_iff_get.mp hn) i j hij
  have hi := alternatingBondLayer_mem.mp (List.get_mem (l := alternatingBondLayer n k) i)
  have hj := alternatingBondLayer_mem.mp (List.get_mem (l := alternatingBondLayer n k) j)
  exact chainBond_far d n _ _ (by omega) v

/-- The uniform contraction rate for one full two-layer sweep. -/
noncomputable def chainFilterRatio (d : ℕ) : ℝ :=
  Real.sqrt (4 / (4 + (1 - 2 / (d : ℝ))))

/-- After deleting the pair, every compressed constraint except the seam can
be imposed without further correction. This estimate filters the remaining
violation using only the retained gates. -/
theorem chainFilterMatrix_dist_le (d n seam t : ℕ) (hd : 3 ≤ d)
    (x : ChainSpace d (n+2))
    (hx : ∀ i : Fin (n+1), i.val ≠ seam → (bond d n i).toEuclideanLin x = 0) :
    ‖(chainFilterMatrix d n seam (2*t)).toEuclideanLin x -
      (groundProjection d n).toEuclideanLin x‖ ≤ (chainFilterRatio d)^t * ‖x‖ := by
  let p := chainBond d n
  let w := (ground d n).starProjection x
  let first := alternatingBondLayer n 0
  let second := alternatingBondLayer n 1
  let γ : ℝ := 1 - 2 / (d : ℝ)
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hγ : 0 < γ := by
    dsimp [γ]
    have h : (2 : ℝ) / (d : ℝ) < 1 := (div_lt_iff₀ hd0).mpr (by linarith)
    linarith
  have hsym i : (p i).IsSymmetric := chainBond_symmetric d n i
  have hidem i v : p i (p i v) = p i v := chainBond_idem d n (by omega) i v
  have hfar i j (h : i + 1 < j ∨ j + 1 < i) v : p i (p j v) = p j (p i v) :=
    chainBond_far d n i j h v
  have hzero : ∀ i, i ≠ seam → p i x = 0 := by
    intro i hi
    by_cases h : i < n+1
    · simpa only [p, chainBond, dite_eq_left h] using hx ⟨i,h⟩ hi
    · simp [p, chainBond, h]
  have hloc := (projectionLayers_local p (alternatingBondLayer n) x seam (2*t)
    (alternatingBondLayer_pairwise d n) hfar hzero).1
  have hfirst i (hi : i ∈ first) : i < n+1 := (alternatingBondLayer_mem.mp hi).1
  have hsecond i (hi : i ∈ second) : i < n+1 := (alternatingBondLayer_mem.mp hi).1
  have hcover i (hi : i < n+1) : i ∈ first ∨ i ∈ second := by
    by_cases he : i % 2 = 0
    · exact Or.inl (alternatingBondLayer_mem.mpr ⟨hi, by simpa using he⟩)
    · have ho : i % 2 = 1 := by omega
      exact Or.inr (alternatingBondLayer_mem.mpr ⟨hi, by simpa using ho⟩)
  have hgap (v : ChainSpace d (n+2))
      (hv : ∀ z, (∀ i < n+1, p i z = 0) → ⟪z,v⟫_ℂ = 0) :
      γ * ‖v‖^2 ≤ ∑ i ∈ Finset.range (n+1), ‖p i v‖^2 := by
    have h := projectionChain_rayleigh_gap p (n+1) hsym hidem
      (fun i j h => hfar i j (Or.inl h)) (c := 1 / (d : ℝ)) (by positivity)
      (chainBond_near d n) v hv
    convert h using 2
    dsimp [γ]
    ring
  have hw : ∀ i < n+1, p i w = 0 := by
    intro i hi
    have hw' : w ∈ ground d n := (ground d n).starProjection_apply_mem x
    simpa only [p, chainBond, dite_eq_left hi] using (mem_ground_iff.mp hw') ⟨i,hi⟩
  have horth : ∀ v, (∀ i < n+1, p i v = 0) → ⟪v,x-w⟫_ℂ = 0 := by
    intro v hv
    have hv' : v ∈ ground d n := by
      refine mem_ground_iff.mpr fun i => ?_
      simpa only [p, chainBond, dite_eq_left i.isLt] using hv i.val i.isLt
    exact ((ground d n).mem_orthogonal _).mp
      ((ground d n).sub_starProjection_mem_orthogonal x) v hv'
  have hnorm : ‖x-w‖ ≤ ‖x‖ := by
    let G := ground d n
    have hdiff : x - w = Gᗮ.starProjection x :=
      sub_eq_of_eq_add ((G.starProjection_add_starProjection_orthogonal x).symm.trans
        (add_comm _ _))
    rw [hdiff]
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x G
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg ‖G.starProjection x‖]
  have hparity : (fun j => if j % 2 = 0 then first else second) = alternatingBondLayer n := by
    funext j
    by_cases hj : j % 2 = 0
    · simp [first, alternatingBondLayer, hj]
    · have hjo : j % 2 = 1 := by omega
      simp [second, alternatingBondLayer, hjo]
  have hcontract := projectionLayers_alternating_dist_le p (n+1) first second x w t γ hγ
    hsym hidem hfar (alternatingBondLayer_pairwise d n 0) (alternatingBondLayer_pairwise d n 1)
    (alternatingBondLayer_nodup n 1) hcover hfirst hsecond hgap hw horth
  rw [hparity] at hcontract
  rw [chainFilterMatrix_apply, hloc, groundProjection_toEuclideanLin]
  exact hcontract.trans (mul_le_mul_of_nonneg_left hnorm (pow_nonneg (Real.sqrt_nonneg _) _))

private def columnVector {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℂ) (j : κ) :
    EuclideanSpace ℂ ι := WithLp.toLp 2 (A.col j)

private theorem flatten_norm_sq_columns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    ‖flatten A‖ ^ 2 = ∑ j, ‖columnVector A j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, flatten, columnVector, WithLp.equiv_symm_apply,
    Matrix.col, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem columnVector_mul {α β κ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (B : Matrix β κ ℂ) (j : κ) :
    columnVector (A * B) j = A.toEuclideanLin (columnVector B j) := by
  apply WithLp.ofLp_injective
  simp only [columnVector, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.col_mul_eq_mulVec_col]

private theorem columnVector_sub {ι κ : Type*} [Fintype ι] (A B : Matrix ι κ ℂ) (j : κ) :
    columnVector (A - B) j = columnVector A j - columnVector B j := rfl

theorem chainFilterRatio_nonneg (d : ℕ) : 0 ≤ chainFilterRatio d :=
  Real.sqrt_nonneg _

theorem chainFilterRatio_lt_one {d : ℕ} (hd : 3 ≤ d) : chainFilterRatio d < 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hγ : 0 < 1 - 2 / (d : ℝ) := sub_pos.mpr ((div_lt_iff₀ hd0).mpr (by linarith))
  have hlt : 4 / (4 + (1 - 2 / (d : ℝ))) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 + (1 - 2 / (d : ℝ))), one_mul]
    linarith
  simpa [chainFilterRatio] using Real.sqrt_lt_sqrt (by positivity) hlt

/-- The same contraction estimate for rectangular matrices with all columns
satisfying the compressed constraints off the seam. -/
theorem chainFilterMatrix_hs_dist_le {κ : Type*} [Fintype κ]
    (d n seam t : ℕ) (hd : 3 ≤ d) (X : Matrix (Word d (n+2)) κ ℂ)
    (hX : ∀ i : Fin (n+1), i.val ≠ seam → bond d n i * X = 0) :
    ‖flatten (chainFilterMatrix d n seam (2*t) * X - groundProjection d n * X)‖ ≤
      (chainFilterRatio d)^t * ‖flatten X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (chainFilterRatio_nonneg d) _)
    (norm_nonneg _))).mp
  rw [flatten_norm_sq_columns, mul_pow, flatten_norm_sq_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [columnVector_sub, columnVector_mul, columnVector_mul, ← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (chainFilterRatio_nonneg d) _)
    (norm_nonneg _))).mpr
  apply chainFilterMatrix_dist_le d n seam t hd
  intro i hi
  rw [← columnVector_mul, hX i hi]
  rfl

/-- Every bond annihilates the orthogonal projection onto the common kernel. -/
theorem bond_mul_groundProjection (d n : ℕ) (i : Fin (n+1)) :
    bond d n i * groundProjection d n = 0 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [toEuclidean_mul_apply, groundProjection_toEuclideanLin, map_zero, LinearMap.zero_apply]
  exact (mem_ground_iff.mp ((ground d n).starProjection_apply_mem x)) i

private theorem deletePair_hs_le {d n : ℕ} {κ : Type*} [Fintype κ]
    (i : Fin (n+1)) (a b : Fin d) (X : Matrix (Word d (n+2)) κ ℂ) :
    ‖flatten (deletePair d n i a b * X)‖ ≤ ‖flatten X‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [flatten_norm_sq_columns, flatten_norm_sq_columns]
  apply Finset.sum_le_sum
  intro j _
  simp only [EuclideanSpace.norm_sq_eq, columnVector,
    Matrix.col_mul_eq_mulVec_col, deletePair_mulVec]
  let e := insertPair i a b
  have hinj : Function.Injective e := by
    intro x y h
    have h' := congrArg (erasePair i) h
    simpa [e, erasePair_insertPair] using h'
  calc
    _ = ∑ w ∈ Finset.univ.image e, ‖X.col j w‖ ^ 2 := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

/-- With the two exterior sites fixed by the retained gates, the filtered
deletion approaches the ground-projected deletion uniformly in the columns. -/
theorem filteredDeletion_hs_dist_le (d t : ℕ) (hd : 3 ≤ d) (a b : Fin d) :
    let n := 6*t+2
    let P := groundProjection d (n+2)
    let D := deletePair d (n+2) (⟨3*t+2, by omega⟩ : Fin ((n+2)+1)) a b
    ‖flatten (filteredDeletion d t a b * P - groundProjection d n * (D * P))‖ ≤
      (chainFilterRatio d)^t * ‖flatten P‖ := by
  dsimp only
  let n := 6*t+2
  let P := groundProjection d (n+2)
  let i : Fin ((n+2)+1) := ⟨3*t+2, by dsimp [n]; omega⟩
  let D := deletePair d (n+2) i a b
  change ‖flatten (filteredDeletion d t a b * P - groundProjection d n * (D * P))‖ ≤ _
  have hseam (p : Fin (n+1)) (hp : p.val ≠ 3*t+1) : bond d n p * (D * P) = 0 := by
    apply bond_mul_delete_eq_zero_of_not_seam i p _ a b P (bond_mul_groundProjection d (n+2))
    dsimp [i]
    omega
  have h := chainFilterMatrix_hs_dist_le d n (3*t+1) t hd (D*P) hseam
  have hD := deletePair_hs_le i a b P
  rw [filteredDeletion, Matrix.mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hD (pow_nonneg (chainFilterRatio_nonneg d) _))

private theorem flatten_mul_hs_le_of_norm_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hop : ∀ v, ‖A.toEuclideanLin v‖ ≤ c * ‖v‖) :
    ‖flatten (A * X)‖ ≤ c * ‖flatten X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [flatten_norm_sq_columns, mul_pow, flatten_norm_sq_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [columnVector_mul, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr (hop _)

private theorem projection_matrix_op_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hAA : A * A = A) (v : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin v‖ ≤ ‖v‖ := by
  let p := A.toEuclideanLin
  have hp : p.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hpp : p (p v) = p v := by
    dsimp only [p]
    rw [← toEuclidean_mul_apply, hAA]
  have hinner : ⟪p v, v - p v⟫_ℂ = 0 := by
    rw [hp, map_sub, hpp, sub_self]
    simp
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
  have he : p v + (v - p v) = v := by abel
  rw [he] at hnorm
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖p v‖ ^ 2 ≤ ‖v‖ ^ 2
  nlinarith [sq_nonneg ‖v - p v‖]

/-- Left multiplication by the open-chain Hamiltonian has Hilbert–Schmidt
norm at most the number of bonds. -/
theorem cupHamiltonian_sum_hs_le {κ : Type*} [Fintype κ]
    (d m : ℕ) (X : Matrix (Word d (m+2)) κ ℂ) :
    ‖flatten ((∑ i : Fin (m+1), bond d m i) * X)‖ ≤
      ((m+1 : ℕ) : ℝ) * ‖flatten X‖ := by
  apply flatten_mul_hs_le_of_norm_le _ _ (by positivity)
  intro v
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ ≤ ∑ i : Fin (m+1), ‖(bond d m i).toEuclideanLin v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin (m+1), ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply projection_matrix_op_norm_le _ (bond_adjoint i)
      by_cases hd : d = 0
      · subst d
        simp [bond]
      · exact bond_mul_self hd i
    _ = _ := by simp [nsmul_eq_mul]

/-- Deleting a specified pair and projecting the shorter chain onto its ground
space are both Hilbert–Schmidt contractions for left multiplication. -/
theorem groundProjection_deletePair_hs_le {d n : ℕ} {κ : Type*} [Fintype κ]
    (i : Fin (n+3)) (a b : Fin d) (X : Matrix (Word d (n+4)) κ ℂ) :
    ‖flatten (groundProjection d n * (deletePair d (n+2) i a b * X))‖ ≤ ‖flatten X‖ := by
  apply le_trans _ (deletePair_hs_le i a b X)
  simpa only [one_mul] using flatten_mul_hs_le_of_norm_le
    (groundProjection d n) (deletePair d (n+2) i a b * X) (c := 1) zero_le_one
    (fun v => by
      rw [one_mul]
      exact projection_matrix_op_norm_le _ (groundProjection_adjoint d n)
        (groundProjection_mul_self d n) v)

/-- The ground projection fixes exactly the kernel of the sum of the bond projections. -/
theorem groundProjection_fixed_iff_sum_bond_mulVec_zero (d n : ℕ) (hd : d ≠ 0)
    (x : Word d (n+2) → ℂ) :
    (groundProjection d n).mulVec x = x ↔
      (∑ i : Fin (n+1), bond d n i).mulVec x = 0 := by
  let v : ChainSpace d (n+2) := WithLp.toLp 2 x
  have hp :
      (groundProjection d n).mulVec x = x ↔ (ground d n).starProjection v = v := by
    have heq : (ground d n).starProjection v = (groundProjection d n).toEuclideanLin v := by
      rw [groundProjection_toEuclideanLin]
      rfl
    rw [heq]
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    simp only [Matrix.toLpLin_apply, v]
  have hzero :
      (∑ i : Fin (n+1), bond d n i).mulVec x = 0 ↔
        (∑ i : Fin (n+1), (bond d n i).toEuclideanLin v) = 0 := by
    rw [← (WithLp.ofLp_injective 2).eq_iff, ← LinearMap.sum_apply, ← map_sum]
    simp only [Matrix.toLpLin_apply, v, WithLp.ofLp_toLp, WithLp.ofLp_zero]
  rw [hp, hzero, Submodule.starProjection_eq_self_iff, mem_ground_iff]
  constructor
  · intro h
    simp [h]
  · intro h i
    have henergy (j : Fin (n+1)) :
        Complex.re ⟪v, (bond d n j).toEuclideanLin v⟫_ℂ =
          ‖(bond d n j).toEuclideanLin v‖ ^ 2 := by
      let p := (bond d n j).toEuclideanLin
      have hsym : p.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (bond_adjoint j)
      have hpp : p (p v) = p v := by
        dsimp only [p]
        rw [← toEuclidean_mul_apply, bond_mul_self hd]
      change Complex.re ⟪v, p v⟫_ℂ = ‖p v‖ ^ 2
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsym, hpp]
      rfl
    have hre : Complex.re ⟪v, ∑ j : Fin (n+1), (bond d n j).toEuclideanLin v⟫_ℂ = 0 := by
      rw [h]
      simp
    rw [inner_sum] at hre
    change Complex.reAddGroupHom (∑ j : Fin (n+1), ⟪v, (bond d n j).toEuclideanLin v⟫_ℂ) = 0 at hre
    rw [map_sum] at hre
    change (∑ j : Fin (n+1), Complex.re ⟪v, (bond d n j).toEuclideanLin v⟫_ℂ) = 0 at hre
    simp_rw [henergy] at hre
    have hbound := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (n+1) => ‖(bond d n j).toEuclideanLin v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hre] at hbound
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((bond d n i).toEuclideanLin v)])

theorem groundProjection_trace_re_pos (d n : ℕ) (hd : 3 ≤ d) :
    0 < (groundProjection d n).trace.re := by
  let e := (WithLp.linearEquiv 2 ℂ (Word d (n+2) → ℂ)).symm
  let f : coordinateGround d (n+2) →ₗ[ℂ] ground d n :=
    (e.toLinearMap.comp (coordinateGround d (n+2)).subtype).codRestrict (ground d n)
      (fun x => (ofLp_mem_coordinateGround_iff (by omega : d ≠ 0) (e x.val)).mp x.prop)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hpos := (groundDimension_pos d hd (n+2)).trans_le hle
  rw [groundProjection_trace, Complex.natCast_re]
  exact_mod_cast hpos

end MixedSinglet
