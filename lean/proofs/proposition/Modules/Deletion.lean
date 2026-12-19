import Insertion

open scoped BigOperators Matrix

namespace MixedSinglet

/-- Contract a specified pair of basis vectors and keep the other sites in order. -/
def deletePair (d n : ℕ) (i : Fin (n + 1)) (a b : Fin d) :
    Matrix (Word d n) (Word d (n + 2)) ℂ :=
  fun u v => if insertPair i a b u = v then 1 else 0

theorem deletePair_mulVec {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (f : Word d (n + 2) → ℂ) (w : Word d n) :
    (deletePair d n i a b *ᵥ f) w = f (insertPair i a b w) := by
  simp [deletePair, Matrix.mulVec, dotProduct]

private theorem cupInsert_adjoint_mul_delete_right {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    (cupInsert d n p)ᴴ * deletePair d (n + 2) j a b =
      deletePair d n q a b * (cupInsert d (n + 2) i)ᴴ := by
  apply Matrix.mulVec_injective
  funext f w
  simp only [← Matrix.mulVec_mulVec, cupInsert_adjoint_mulVec, deletePair_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [insertPair_swap i j p q hi hj hpq]

private theorem cupInsert_adjoint_mul_delete_left {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    (cupInsert d n q)ᴴ * deletePair d (n + 2) i a b =
      deletePair d n p a b * (cupInsert d (n + 2) j)ᴴ := by
  apply Matrix.mulVec_injective
  funext f w
  simp only [← Matrix.mulVec_mulVec, cupInsert_adjoint_mulVec, deletePair_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [insertPair_swap i j p q hi hj hpq]

private theorem delete_right_mul_cupInsert {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    deletePair d (n + 2) j a b * cupInsert d (n + 2) i =
      cupInsert d n p * deletePair d n q a b := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let c := w p.castSucc
  let e := w p.succ
  let z := erasePair p w
  have h : w = insertPair p c e z := (insertPair_erasePair p w).symm
  conv_lhs => rw [h, deletePair_mulVec, ← insertPair_swap i j p q hi hj hpq]
  conv_rhs => rw [h]
  simp only [cupInsert_mulVec, deletePair_mulVec, insertPair_left, insertPair_right,
    erasePair_insertPair]

private theorem delete_left_mul_cupInsert {d n : ℕ}
    (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    deletePair d (n + 2) i a b * cupInsert d (n + 2) j =
      cupInsert d n q * deletePair d n p a b := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let c := w q.castSucc
  let e := w q.succ
  let z := erasePair q w
  have h : w = insertPair q c e z := (insertPair_erasePair q w).symm
  conv_lhs => rw [h, deletePair_mulVec, insertPair_swap i j p q hi hj hpq]
  conv_rhs => rw [h]
  simp only [cupInsert_mulVec, deletePair_mulVec, insertPair_left, insertPair_right,
    erasePair_insertPair]

/-- A deletion commutes past a residual bond on its left. -/
theorem bond_mul_delete_right {d n : ℕ} (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    bond d n p * deletePair d (n + 2) j a b =
      deletePair d (n + 2) j a b * bond d (n + 2) i := by
  simp only [bond, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [cupInsert_adjoint_mul_delete_right i j p q hi hj hpq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, delete_right_mul_cupInsert i j p q hi hj hpq, Matrix.mul_assoc]

/-- A deletion commutes past a residual bond on its right. -/
theorem bond_mul_delete_left {d n : ℕ} (i j : Fin (n + 3)) (p q : Fin (n + 1))
    (hi : i.val = p.val) (hj : j.val = q.val + 2) (hpq : p.val ≤ q.val)
    (a b : Fin d) :
    bond d n q * deletePair d (n + 2) i a b =
      deletePair d (n + 2) i a b * bond d (n + 2) j := by
  simp only [bond, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [cupInsert_adjoint_mul_delete_left i j p q hi hj hpq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, delete_left_mul_cupInsert i j p q hi hj hpq, Matrix.mul_assoc]

/-- A nearest-neighbor residual bond stems from an old bond unless it straddles the cut. -/
theorem bond_mul_delete_eq_zero_of_not_seam {d n : ℕ} {κ : Type*}
    (i : Fin (n + 3)) (p : Fin (n + 1)) (h : p.val + 1 ≠ i.val)
    (a b : Fin d) (Q : Matrix (Word d (n + 4)) κ ℂ)
    (hQ : ∀ j, bond d (n + 2) j * Q = 0) :
    bond d n p * (deletePair d (n + 2) i a b * Q) = 0 := by
  by_cases hp : p.val + 1 < i.val
  · let j : Fin (n + 3) := ⟨p.val, by omega⟩
    let q : Fin (n + 1) := ⟨i.val - 2, by omega⟩
    rw [← Matrix.mul_assoc, bond_mul_delete_right j i p q rfl (by dsimp [q]; omega)
      (by dsimp [q]; omega), Matrix.mul_assoc, hQ, Matrix.mul_zero]
  · let j : Fin (n + 3) := ⟨p.val + 2, by omega⟩
    let q : Fin (n + 1) := ⟨i.val, by omega⟩
    rw [← Matrix.mul_assoc, bond_mul_delete_left i j q p rfl rfl
      (by dsimp [q]; omega), Matrix.mul_assoc, hQ, Matrix.mul_zero]


theorem deletePair_adjoint_mulVec {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (f : Word d n → ℂ) (w : Word d (n + 2)) :
    ((deletePair d n i a b)ᴴ *ᵥ f) w =
      if w i.castSucc = a ∧ w i.succ = b then f (erasePair i w) else 0 := by
  have h (u : Word d n) :
      insertPair i a b u = w ↔ u = erasePair i w ∧ w i.castSucc = a ∧ w i.succ = b := by
    constructor
    · intro hu
      rw [← hu, erasePair_insertPair, insertPair_left, insertPair_right]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, hl, hr⟩
      rw [← hl, ← hr, insertPair_erasePair]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, deletePair, h]
  by_cases hpair : w i.castSucc = a ∧ w i.succ = b
  · simp [hpair]
  · simp [hpair]

theorem deletePair_mul_adjoint {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d) :
    deletePair d n i a b * (deletePair d n i a b)ᴴ = 1 := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, deletePair_mulVec, deletePair_adjoint_mulVec, Matrix.one_mulVec]
  simp

end MixedSinglet
