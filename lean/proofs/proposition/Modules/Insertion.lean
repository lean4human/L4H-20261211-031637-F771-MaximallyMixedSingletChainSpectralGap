import Cup

open scoped BigOperators Matrix

namespace MixedSinglet

/-- Insertions at disjoint ordered pairs commute after reindexing the insertion sites. -/
theorem insertPair_swap {d n : ℕ} (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b c e : Fin d) (w : Word d n) :
    insertPair i a b (insertPair q c e w) = insertPair j c e (insertPair p a b w) := by
  funext z
  have hiL : i.castSucc.val = p.val := hi
  have hiR : i.succ.val = p.val + 1 := by simp [hi]
  have hjL : j.castSucc.val = q.val + 2 := hj
  have hjR : j.succ.val = q.val + 3 := by simp [hj, Nat.add_assoc]
  by_cases hz : z.val < p.val
  · rw [insertPair_apply_before i _ _ _ _ (by omega),
      insertPair_apply_before j _ _ _ _ (by omega),
      insertPair_apply_before q _ _ _ _ (by change z.val < q.val; omega),
      insertPair_apply_before p _ _ _ _ (by change z.val < p.val; exact hz)]
  by_cases hzL : z.val = p.val
  · have hzi : z = i.castSucc := Fin.ext (hzL.trans hiL.symm)
    rw [hzi, insertPair_left, insertPair_apply_before j _ _ _ _ (by omega)]
    have he : (⟨i.castSucc.val, by omega⟩ : Fin (n + 2)) = p.castSucc := Fin.ext hiL
    rw [he, insertPair_left]
  by_cases hzR : z.val = p.val + 1
  · have hzi : z = i.succ := Fin.ext (hzR.trans hiR.symm)
    rw [hzi, insertPair_right, insertPair_apply_before j _ _ _ _ (by omega)]
    have he : (⟨i.succ.val, by omega⟩ : Fin (n + 2)) = p.succ := Fin.ext hiR
    rw [he, insertPair_right]
  by_cases hzt : z.val < q.val + 2
  · rw [insertPair_apply_after i _ _ _ _ (by omega),
      insertPair_apply_before j _ _ _ _ (by omega),
      insertPair_apply_before q _ _ _ _ (by change z.val - 2 < q.val; omega),
      insertPair_apply_after p _ _ _ _ (by change p.val + 1 < z.val; omega)]
  by_cases hztL : z.val = q.val + 2
  · have hzj : z = j.castSucc := Fin.ext (hztL.trans hjL.symm)
    rw [hzj, insertPair_left, insertPair_apply_after i _ _ _ _ (by omega)]
    have he : (⟨j.castSucc.val - 2, by omega⟩ : Fin (n + 2)) = q.castSucc :=
      Fin.ext (by change j.castSucc.val - 2 = q.val; omega)
    rw [he, insertPair_left]
  by_cases hztR : z.val = q.val + 3
  · have hzj : z = j.succ := Fin.ext (hztR.trans hjR.symm)
    rw [hzj, insertPair_right, insertPair_apply_after i _ _ _ _ (by omega)]
    have he : (⟨j.succ.val - 2, by omega⟩ : Fin (n + 2)) = q.succ :=
      Fin.ext (by change j.succ.val - 2 = q.val + 1; omega)
    rw [he, insertPair_right]
  · rw [insertPair_apply_after i _ _ _ _ (by omega),
      insertPair_apply_after j _ _ _ _ (by omega),
      insertPair_apply_after q _ _ _ _ (by change q.val + 1 < z.val - 2; omega),
      insertPair_apply_after p _ _ _ _ (by change p.val + 1 < z.val - 2; omega)]

/-- The overlap of disjoint cups inserts the right cup after taking the left cap. -/
theorem cupInsert_adjoint_mul_disjoint {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val) :
    (cupInsert d (n + 2) i)ᴴ * cupInsert d (n + 2) j =
      cupInsert d n q * (cupInsert d n p)ᴴ := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cupInsert_adjoint_mulVec,
    cupInsert_mulVec]
  have h (a : Fin d) : insertPair i a a w =
      insertPair j (w q.castSucc) (w q.succ) (insertPair p a a (erasePair q w)) := by
    rw [← insertPair_swap i j p q hi hj hpq, insertPair_erasePair]
  simp_rw [h, cupInsert_mulVec, insertPair_left, insertPair_right, erasePair_insertPair]
  by_cases he : w q.castSucc = w q.succ
  · simp [he, cupInsert_adjoint_mulVec]
  · simp [he]

theorem cupInsert_adjoint_mul_disjoint_zero {d n : ℕ} {κ : Type*}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (Q : Matrix (Word d (n + 2)) κ ℂ) (hQ : (cupInsert d n p)ᴴ * Q = 0) :
    (cupInsert d (n + 2) i)ᴴ * cupInsert d (n + 2) j * Q = 0 := by
  rw [cupInsert_adjoint_mul_disjoint i j p q hi hj hpq, Matrix.mul_assoc, hQ, Matrix.mul_zero]

theorem cupInsert_adjoint_mul_disjoint_zero_rev {d n : ℕ} {κ : Type*}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (Q : Matrix (Word d (n + 2)) κ ℂ) (hQ : (cupInsert d n q)ᴴ * Q = 0) :
    (cupInsert d (n + 2) j)ᴴ * cupInsert d (n + 2) i * Q = 0 := by
  have h := congrArg Matrix.conjTranspose (cupInsert_adjoint_mul_disjoint (d := d) i j p q hi hj hpq)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  rw [h, Matrix.mul_assoc, hQ, Matrix.mul_zero]


theorem cupInsert_adjoint_mul_zero_of_disjoint {d n : ℕ} {κ : Type*}
    (i j : Fin (n + 3)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (Q : Matrix (Word d (n + 2)) κ ℂ)
    (hQ : ∀ p : Fin (n + 1), (cupInsert d n p)ᴴ * Q = 0) :
    (cupInsert d (n + 2) i)ᴴ * cupInsert d (n + 2) j * Q = 0 := by
  rcases h with h | h
  · let p : Fin (n + 1) := ⟨i.val, by omega⟩
    let q : Fin (n + 1) := ⟨j.val - 2, by omega⟩
    exact cupInsert_adjoint_mul_disjoint_zero i j p q rfl (by dsimp [q]; omega)
      (by dsimp [p, q]; omega) Q (hQ p)
  · let p : Fin (n + 1) := ⟨j.val, by omega⟩
    let q : Fin (n + 1) := ⟨i.val - 2, by omega⟩
    exact cupInsert_adjoint_mul_disjoint_zero_rev j i p q rfl (by dsimp [q]; omega)
      (by dsimp [p, q]; omega) Q (hQ q)

theorem bond_mul_cup_of_disjoint {d n : ℕ} {κ : Type*}
    (i j : Fin (n + 3)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (Q : Matrix (Word d (n + 2)) κ ℂ)
    (hQ : ∀ p : Fin (n + 1), (cupInsert d n p)ᴴ * Q = 0) :
    bond d (n + 2) i * (cupInsert d (n + 2) j * Q) = 0 := by
  rw [bond, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((cupInsert d (n + 2) i)ᴴ),
    cupInsert_adjoint_mul_zero_of_disjoint i j h Q hQ, Matrix.mul_zero, smul_zero]

theorem cupInsert_mul_cupInsert_swap {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val) :
    cupInsert d (n + 2) i * cupInsert d n q = cupInsert d (n + 2) j * cupInsert d n p := by
  apply Matrix.mulVec_injective
  funext f v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let a := v i.castSucc
  let b := v i.succ
  let w := erasePair i v
  let c := w q.castSucc
  let e := w q.succ
  let z := erasePair q w
  have hw : v = insertPair i a b (insertPair q c e z) := by
    dsimp [a, b, w, c, e, z]
    simp only [insertPair_erasePair]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw, insertPair_swap i j p q hi hj hpq]
  simp only [cupInsert_mulVec, insertPair_left, insertPair_right, erasePair_insertPair]
  by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]

theorem bond_mul_bond_comm_of_disjoint {d n : ℕ}
    (i j : Fin (n + 3)) (h : i.val + 1 < j.val) :
    bond d (n + 2) i * bond d (n + 2) j = bond d (n + 2) j * bond d (n + 2) i := by
  let p : Fin (n + 1) := ⟨i.val, by omega⟩
  let q : Fin (n + 1) := ⟨j.val - 2, by omega⟩
  have hi : i.val = p.val := rfl
  have hj : j.val = q.val + 2 := by dsimp [q]; omega
  have hpq : p.val ≤ q.val := by dsimp [p, q]; omega
  let S := cupInsert d (n + 2) j * cupInsert d n p
  have hprod : bond d (n + 2) i * bond d (n + 2) j =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) • (S * Sᴴ) := by
    unfold bond
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((cupInsert d (n + 2) i)ᴴ),
      cupInsert_adjoint_mul_disjoint i j p q hi hj hpq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (cupInsert d (n + 2) i),
      cupInsert_mul_cupInsert_swap i j p q hi hj hpq]
    simp [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hself : (bond d (n + 2) i * bond d (n + 2) j)ᴴ =
      bond d (n + 2) i * bond d (n + 2) j := by
    rw [hprod, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp
  simpa only [Matrix.conjTranspose_mul, bond_adjoint] using hself.symm

theorem cupInsert_adjoint_mul_eq_zero_of_bond_mul_eq_zero {d n : ℕ} {κ : Type*}
    (hd : d ≠ 0) (i : Fin (n + 1)) (Q : Matrix (Word d (n + 2)) κ ℂ)
    (hQ : bond d n i * Q = 0) : (cupInsert d n i)ᴴ * Q = 0 := by
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h := congrArg (fun X => (cupInsert d n i)ᴴ * X) hQ
  simpa only [bond, Matrix.mul_smul, Matrix.mul_zero, ← Matrix.mul_assoc,
    cupInsert_adjoint_mul_same, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hdc, one_smul] using h

/-- The neighboring projections satisfy the Temperley–Lieb relation. -/
theorem bond_adjacent_mul_mul {d n : ℕ} (i : Fin n) :
    bond d n i.castSucc * bond d n i.succ * bond d n i.castSucc =
      ((d : ℂ)⁻¹)^2 • bond d n i.castSucc := by
  change (bond d n i.castSucc * bond d n i.succ) *
      ((d : ℂ)⁻¹ • (cupInsert d n i.castSucc * (cupInsert d n i.castSucc)ᴴ)) =
    ((d : ℂ)⁻¹)^2 • ((d : ℂ)⁻¹ • (cupInsert d n i.castSucc * (cupInsert d n i.castSucc)ᴴ))
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc (bond d n i.castSucc),
    bond_next_mul_cup, Matrix.mul_smul, bond_mul_cup_next, Matrix.smul_mul, Matrix.smul_mul]
  simp [smul_smul, pow_two, mul_assoc]

theorem bond_adjacent_mul_mul_rev {d n : ℕ} (i : Fin n) :
    bond d n i.succ * bond d n i.castSucc * bond d n i.succ =
      ((d : ℂ)⁻¹)^2 • bond d n i.succ := by
  change (bond d n i.succ * bond d n i.castSucc) *
      ((d : ℂ)⁻¹ • (cupInsert d n i.succ * (cupInsert d n i.succ)ᴴ)) =
    ((d : ℂ)⁻¹)^2 • ((d : ℂ)⁻¹ • (cupInsert d n i.succ * (cupInsert d n i.succ)ᴴ))
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc (bond d n i.succ),
    bond_mul_cup_next, Matrix.mul_smul, bond_next_mul_cup, Matrix.smul_mul, Matrix.smul_mul]
  simp [smul_smul, pow_two, mul_assoc]

end MixedSinglet
