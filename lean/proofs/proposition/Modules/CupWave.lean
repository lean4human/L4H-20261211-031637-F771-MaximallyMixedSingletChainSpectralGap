import Insertion
import Moments
import Wave
import LocalGates

open scoped BigOperators Matrix InnerProductSpace

namespace MixedSinglet

private theorem cupInsert_adjoint_mul_of_next {d n : ℕ} (i j : Fin (n + 1))
    (h : j.val = i.val + 1) :
    (cupInsert d n i)ᴴ * cupInsert d n j = 1 := by
  let k : Fin n := ⟨i.val, by omega⟩
  have hi : i = k.castSucc := Fin.ext rfl
  have hj : j = k.succ := Fin.ext h
  rw [hi, hj, cupInsert_adjoint_mul_next]

theorem cupGround_norm_sq {d n : ℕ} {κ : Type*} [Fintype κ]
    (i : Fin (n + 1)) (Q : Matrix (Word d n) κ ℂ) :
    ‖flatten (cupInsert d n i * Q)‖ ^ 2 = (d : ℝ) * ‖flatten Q‖ ^ 2 := by
  rw [flatten_norm_sq, flatten_norm_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᴴ, Matrix.mul_assoc Qᴴ, ← Matrix.mul_assoc ((cupInsert d n i)ᴴ),
    cupInsert_adjoint_mul_same, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp

theorem cupGround_inner_next {d n : ℕ} {κ : Type*} [Fintype κ]
    (i j : Fin (n + 1)) (h : j.val = i.val + 1) (Q : Matrix (Word d n) κ ℂ) :
    ⟪flatten (cupInsert d n i * Q), flatten (cupInsert d n j * Q)⟫_ℂ =
      (‖flatten Q‖ ^ 2 : ℝ) := by
  rw [flatten_inner, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((cupInsert d n i)ᴴ), cupInsert_adjoint_mul_of_next i j h,
    Matrix.one_mul, ← flatten_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem cupGround_inner_disjoint {d n : ℕ} {κ : Type*} [Fintype κ]
    (i j : Fin (n + 3)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (Q : Matrix (Word d (n+2)) κ ℂ)
    (hQ : ∀ p : Fin (n+1), (cupInsert d n p)ᴴ * Q = 0) :
    ⟪flatten (cupInsert d (n+2) i * Q), flatten (cupInsert d (n+2) j * Q)⟫_ℂ = 0 := by
  rw [flatten_inner, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((cupInsert d (n+2) i)ᴴ), cupInsert_adjoint_mul_zero_of_disjoint i j h Q hQ,
    Matrix.mul_zero, Matrix.trace_zero]

/-- The Hamiltonian acts on an inserted cup by nearest-neighbor hopping. -/
theorem sum_bond_mul_cup_ground {d n : ℕ} {κ : Type*} (hd : d ≠ 0)
    (i : Fin (n + 1)) (Q : Matrix (Word d (n + 2)) κ ℂ)
    (hQ : ∀ p : Fin (n + 1), (cupInsert d n p)ᴴ * Q = 0) :
    (∑ j : Fin (n + 3), bond d (n+2) j) * (cupInsert d (n+2) i.succ.castSucc * Q) =
      cupInsert d (n+2) i.succ.castSucc * Q +
        (d : ℂ)⁻¹ • (cupInsert d (n+2) i.castSucc.castSucc * Q) +
        (d : ℂ)⁻¹ • (cupInsert d (n+2) i.succ.succ * Q) := by
  let l : Fin (n+3) := i.castSucc.castSucc
  let c : Fin (n+3) := i.succ.castSucc
  let r : Fin (n+3) := i.succ.succ
  have hcl : c ≠ l := by
    intro h
    have hv := congrArg Fin.val h
    simp [c, l] at hv
  have hcr : c ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    simp [c, r] at hv
  have hlr : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    simp [l, r] at hv
    omega
  change (∑ j : Fin (n+3), bond d (n+2) j) * (cupInsert d (n+2) c * Q) = _
  rw [Matrix.sum_mul]
  have hsum : (∑ j ∈ ({c,l,r} : Finset (Fin (n+3))), bond d (n+2) j *
      (cupInsert d (n+2) c * Q)) =
      ∑ j : Fin (n+3), bond d (n+2) j * (cupInsert d (n+2) c * Q) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h₁ : j.val ≠ c.val := fun h => hj.1 (Fin.ext h)
    have h₂ : j.val ≠ l.val := fun h => hj.2.1 (Fin.ext h)
    have h₃ : j.val ≠ r.val := fun h => hj.2.2 (Fin.ext h)
    apply bond_mul_cup_of_disjoint j c _ Q hQ
    dsimp [l, c, r] at h₁ h₂ h₃ ⊢
    omega
  rw [← hsum, Finset.sum_insert (by simp [hcl, hcr]), Finset.sum_insert (by simp [hlr]),
    Finset.sum_singleton]
  rw [← Matrix.mul_assoc, bond_mul_cup_same hd]
  have hleft : bond d (n+2) l * (cupInsert d (n+2) c * Q) =
      (d : ℂ)⁻¹ • (cupInsert d (n+2) l * Q) := by
    rw [← Matrix.mul_assoc]
    change bond d (n+2) i.castSucc.castSucc * cupInsert d (n+2) i.castSucc.succ * Q = _
    rw [bond_mul_cup_next (d := d) i.castSucc, Matrix.smul_mul]
  have hright : bond d (n+2) r * (cupInsert d (n+2) c * Q) =
      (d : ℂ)⁻¹ • (cupInsert d (n+2) r * Q) := by
    rw [← Matrix.mul_assoc]
    change bond d (n+2) i.succ.succ * cupInsert d (n+2) i.succ.castSucc * Q = _
    rw [bond_next_mul_cup (d := d) i.succ, Matrix.smul_mul]
  rw [hleft, hright]
  exact (add_assoc _ _ _).symm


theorem flatten_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ℂ) (A : Matrix ι κ ℂ) : flatten (z • A) = z • flatten A := by
  apply WithLp.ofLp_injective
  rfl

theorem flatten_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) : flatten (A + B) = flatten A + flatten B := by
  apply WithLp.ofLp_injective
  rfl

theorem flatten_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) : flatten (A - B) = flatten A - flatten B := by
  apply WithLp.ofLp_injective
  rfl

theorem flatten_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    flatten (0 : Matrix ι κ ℂ) = 0 := by
  apply WithLp.ofLp_injective
  rfl

theorem flatten_sum {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset σ) (A : σ → Matrix ι κ ℂ) :
    flatten (∑ i ∈ s, A i) = ∑ i ∈ s, flatten (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flatten_zero]
  | insert i s hi ih => simp [hi, flatten_add, ih]

/-- Left matrix multiplication on the rectangular Hilbert–Schmidt space. -/
def flattenLeftMul {ι κ : Type*} [Fintype ι] [Fintype κ] (H : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) where
  toFun x := (WithLp.equiv 2 _).symm fun ij => ∑ v, H ij.1 v * x.ofLp (v, ij.2)
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext p
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' z x := by
    apply WithLp.ofLp_injective
    funext p
    simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem flattenLeftMul_flatten {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) :
    flattenLeftMul H (flatten A) = flatten (H * A) := by
  apply WithLp.ofLp_injective
  rfl

/-- The inserted cup has alternating sign, with two guard bonds included. -/
noncomputable def signedCupGround {d n : ℕ} {κ : Type*}
    (Q : Matrix (Word d (n+2)) κ ℂ) (i : ℕ) :
    Matrix (Word d (n+4)) κ ℂ :=
  if h : i < n + 3 then (-1 : ℂ)^i • (cupInsert d (n+2) ⟨i,h⟩ * Q) else 0

theorem signedCupGround_norm_sq {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) (i : ℕ) (hi : i < n+3) :
    ‖flatten (signedCupGround Q i)‖ ^ 2 = (d : ℝ) * ‖flatten Q‖ ^ 2 := by
  rw [signedCupGround, dite_eq_left hi, flatten_smul, norm_smul]
  simp [cupGround_norm_sq]

theorem signedCupGround_inner_next {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) (i : ℕ) (hi : i + 1 < n+3) :
    (⟪flatten (signedCupGround Q i), flatten (signedCupGround Q (i+1))⟫_ℂ).re =
      -‖flatten Q‖ ^ 2 := by
  have hi₁ : i < n+3 := by omega
  rw [signedCupGround, signedCupGround, dite_eq_left hi₁, dite_eq_left hi,
    flatten_smul, flatten_smul, inner_smul_left, inner_smul_right,
    cupGround_inner_next _ _ rfl]
  have hsign : star ((-1 : ℂ)^i) * (-1 : ℂ)^(i+1) = -1 := by
    rw [star_pow, star_neg, star_one, pow_succ, ← mul_assoc, ← mul_pow]
    simp
  rw [← mul_assoc]
  change (star ((-1 : ℂ)^i) * (-1 : ℂ)^(i+1) * (‖flatten Q‖^2 : ℝ)).re = _
  rw [hsign, neg_one_mul, Complex.neg_re, Complex.ofReal_re]

theorem signedCupGround_inner_disjoint {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ)
    (hQ : ∀ p : Fin (n+1), (cupInsert d n p)ᴴ * Q = 0)
    (i j : ℕ) (hij : i+1 < j) (hj : j < n+3) :
    (⟪flatten (signedCupGround Q i), flatten (signedCupGround Q j)⟫_ℂ).re = 0 := by
  have hi : i < n+3 := by omega
  rw [signedCupGround, signedCupGround, dite_eq_left hi, dite_eq_left hj,
    flatten_smul, flatten_smul, inner_smul_left, inner_smul_right,
    cupGround_inner_disjoint _ _ (Or.inl hij) Q hQ]
  simp

theorem sum_bond_mul_signedCupGround {d n : ℕ} {κ : Type*} (hd : d ≠ 0)
    (Q : Matrix (Word d (n+2)) κ ℂ)
    (hQ : ∀ p : Fin (n+1), (cupInsert d n p)ᴴ * Q = 0)
    (j : ℕ) (hj : j < n+1) :
    (∑ i : Fin (n+3), bond d (n+2) i) * signedCupGround Q (j+1) =
      signedCupGround Q (j+1) - (d : ℂ)⁻¹ • signedCupGround Q j -
        (d : ℂ)⁻¹ • signedCupGround Q (j+2) := by
  have hj₀ : j < n+3 := by omega
  have hj₁ : j+1 < n+3 := by omega
  have hj₂ : j+2 < n+3 := by omega
  let i : Fin (n+1) := ⟨j,hj⟩
  simp only [signedCupGround, dite_eq_left hj₁, dite_eq_left hj₀, dite_eq_left hj₂, Matrix.mul_smul]
  change (-1 : ℂ)^(j+1) •
      ((∑ k : Fin (n+3), bond d (n+2) k) * (cupInsert d (n+2) i.succ.castSucc * Q)) = _
  rw [sum_bond_mul_cup_ground hd i Q hQ, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  have h₁ : (-1 : ℂ)^(j+1) * (d : ℂ)⁻¹ = -((d : ℂ)⁻¹ * (-1 : ℂ)^j) := by
    rw [pow_succ]
    ring
  have h₂ : (-1 : ℂ)^(j+1) * (d : ℂ)⁻¹ = -((d : ℂ)⁻¹ * (-1 : ℂ)^(j+2)) := by
    rw [show (-1 : ℂ)^(j+2) = (-1 : ℂ)^(j+1) * (-1) from pow_succ _ _]
    ring
  congr 1
  · congr 1
    rw [h₁]
    rfl
  · rw [h₂]
    rfl

/-- The alternating packet formed from a patch of adjacent internal bonds. -/
noncomputable def signedCupPacket {d n : ℕ} {κ : Type*}
    (Q : Matrix (Word d (n+2)) κ ℂ) : Matrix (Word d (n+4)) κ ℂ :=
  ∑ j ∈ Finset.range (n+1), signedCupGround Q (j+1)

theorem flatten_signedCupPacket {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) :
    flatten (signedCupPacket Q) =
      insertionWave (fun j => flatten (signedCupGround Q j)) (n+1) := by
  rw [signedCupPacket, insertionWave, flatten_sum]


theorem signedCupGround_norm {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) (i : ℕ) (hi : i < n+3) :
    ‖flatten (signedCupGround Q i)‖ = Real.sqrt (d : ℝ) * ‖flatten Q‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (flatten (signedCupGround Q i))),
    signedCupGround_norm_sq Q i hi, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem signedCupPacket_norm_sq {d n : ℕ} {κ : Type*} [Fintype κ] (hd : d ≠ 0)
    (Q : Matrix (Word d (n+2)) κ ℂ)
    (hQ : ∀ p : Fin (n+1), (cupInsert d n p)ᴴ * Q = 0) :
    ‖flatten (signedCupPacket Q)‖ ^ 2 = (((n+1 : ℕ) : ℝ) * d - 2 * n) * ‖flatten Q‖ ^ 2 := by
  rw [flatten_signedCupPacket]
  have hw := insertionWave_norm_sq (fun j => flatten (signedCupGround Q j)) (n+1)
    ((d : ℝ) * ‖flatten Q‖ ^ 2) (d : ℝ)⁻¹
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [hw]
  · simp only [Nat.add_sub_cancel]
    field_simp
  · intro i hi
    exact signedCupGround_norm_sq Q i (by omega)
  · intro i hi
    rw [signedCupGround_inner_next Q i (by omega)]
    field_simp
  · intro i j hij hj
    exact signedCupGround_inner_disjoint Q hQ i j hij (by omega)

theorem signedCupPacket_residual_le {d n : ℕ} {κ : Type*} [Fintype κ] (hd : d ≠ 0)
    (Q : Matrix (Word d (n+2)) κ ℂ)
    (hQ : ∀ p : Fin (n+1), (cupInsert d n p)ᴴ * Q = 0) :
    ‖flatten ((∑ i : Fin (n+3), bond d (n+2) i) * signedCupPacket Q -
      (1 - 2 * (d : ℂ)⁻¹) • signedCupPacket Q)‖ ≤
      4 * ‖(d : ℂ)⁻¹‖ * (Real.sqrt (d : ℝ) * ‖flatten Q‖) := by
  rw [flatten_sub, flatten_smul, ← flattenLeftMul_flatten, flatten_signedCupPacket]
  apply insertionWave_residual_le _ _ _ _ _ (by omega)
  · intro i hi
    exact (signedCupGround_norm Q i (by omega)).le
  · intro j hj
    rw [flattenLeftMul_flatten, sum_bond_mul_signedCupGround hd Q hQ j hj,
      flatten_sub, flatten_sub, flatten_smul, flatten_smul]


theorem signedCupPacket_sub {d n : ℕ} {κ : Type*}
    (Q R : Matrix (Word d (n+2)) κ ℂ) :
    signedCupPacket (Q - R) = signedCupPacket Q - signedCupPacket R := by
  simp only [signedCupPacket, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j + 1 < n + 3 := by
    rw [Finset.mem_range] at hj
    omega
  simp [signedCupGround, h, Matrix.mul_sub, smul_sub]

theorem signedCupPacket_mul {d n : ℕ} {κ σ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) (P : Matrix κ σ ℂ) :
    signedCupPacket (Q * P) = signedCupPacket Q * P := by
  simp only [signedCupPacket, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j + 1 < n + 3 := by
    rw [Finset.mem_range] at hj
    omega
  simp [signedCupGround, h, Matrix.smul_mul, Matrix.mul_assoc]

theorem signedCupPacket_norm_le {d n : ℕ} {κ : Type*} [Fintype κ]
    (Q : Matrix (Word d (n+2)) κ ℂ) :
    ‖flatten (signedCupPacket Q)‖ ≤
      ((n+1 : ℕ) : ℝ) * (Real.sqrt (d : ℝ) * ‖flatten Q‖) := by
  rw [signedCupPacket, flatten_sum]
  refine (norm_sum_le _ _).trans_eq ?_
  calc
    (∑ j ∈ Finset.range (n+1), ‖flatten (signedCupGround Q (j+1))‖) =
        ∑ _j ∈ Finset.range (n+1), Real.sqrt (d : ℝ) * ‖flatten Q‖ := by
      refine Finset.sum_congr rfl fun j hj => signedCupGround_norm Q _ ?_
      rw [Finset.mem_range] at hj
      omega
    _ = _ := by simp [nsmul_eq_mul]

theorem signedCupPacket_pad {d n m : ℕ} (A : Matrix (Word d n) (Word d m) ℂ) :
    signedCupPacket (pad A) =
      pad (∑ j : Fin (n+1), (-1 : ℂ)^(j.val+1) • (cupInsert d n j * A)) := by
  rw [signedCupPacket, pad_sum,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ => signedCupGround (pad A) (j+1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pad_smul, pad_mul, ← cupInsert_innerBond_eq_pad]
  rw [signedCupGround, dite_eq_left (by omega)]
  rfl

end MixedSinglet
