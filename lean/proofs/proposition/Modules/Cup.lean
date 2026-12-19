import Mathlib

open scoped BigOperators Matrix

namespace MixedSinglet

abbrev Word (d N : ℕ) := Fin N → Fin d

def insertPair {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d) (w : Word d n) :
    Word d (n + 2) :=
  Fin.insertNth i.castSucc a (Fin.insertNth i b w)

def erasePair {d n : ℕ} (i : Fin (n + 1)) (w : Word d (n + 2)) : Word d n :=
  Fin.removeNth i (Fin.removeNth i.castSucc w)

@[simp] theorem insertPair_left {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (w : Word d n) : insertPair i a b w i.castSucc = a := by
  simp [insertPair]

@[simp] theorem insertPair_right {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (w : Word d n) : insertPair i a b w i.succ = b := by
  have h : i.castSucc.succAbove i = i.succ :=
    Fin.succAbove_of_le_castSucc _ _ le_rfl
  simp only [insertPair, ← h, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]

@[simp] theorem erasePair_insertPair {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (w : Word d n) : erasePair i (insertPair i a b w) = w := by
  simp [erasePair, insertPair]

@[simp] theorem insertPair_erasePair {d n : ℕ} (i : Fin (n + 1)) (w : Word d (n + 2)) :
    insertPair i (w i.castSucc) (w i.succ) (erasePair i w) = w := by
  have h : (Fin.removeNth i.castSucc w) i = w i.succ := by
    rw [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ le_rfl]
  rw [← h]
  simp [insertPair, erasePair]

/-- Splitting a word into the selected pair and its ordered complement. -/
def insertPairEquiv (d n : ℕ) (i : Fin (n + 1)) :
    (Fin d × Fin d × Word d n) ≃ Word d (n + 2) where
  toFun x := insertPair i x.1 x.2.1 x.2.2
  invFun w := (w i.castSucc, w i.succ, erasePair i w)
  left_inv x := by simp
  right_inv w := insertPair_erasePair i w

/-- The unnormalized insertion of the cup on sites i and i+1. -/
def cupInsert (d n : ℕ) (i : Fin (n + 1)) :
    Matrix (Word d (n + 2)) (Word d n) ℂ :=
  fun u v => if u i.castSucc = u i.succ ∧ erasePair i u = v then 1 else 0

@[simp] theorem cupInsert_apply_insertPair {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (u v : Word d n) :
    cupInsert d n i (insertPair i a b u) v = if a = b ∧ u = v then 1 else 0 := by
  simp [cupInsert]

/-- The singlet projection of an open chain, in the basis in which its cup is diagonal. -/
noncomputable def bond (d n : ℕ) (i : Fin (n + 1)) :
    Matrix (Word d (n + 2)) (Word d (n + 2)) ℂ :=
  (d : ℂ)⁻¹ • (cupInsert d n i * (cupInsert d n i)ᴴ)

theorem cupInsert_adjoint_mulVec {d n : ℕ} (i : Fin (n + 1)) (f : Word d (n + 2) → ℂ)
    (w : Word d n) :
    ((cupInsert d n i)ᴴ *ᵥ f) w = ∑ a : Fin d, f (insertPair i a a w) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    _ = ∑ x : Fin d × Fin d × Word d n,
        star (cupInsert d n i (insertPair i x.1 x.2.1 x.2.2) w) *
          f (insertPair i x.1 x.2.1 x.2.2) := by
      simpa only [Matrix.conjTranspose_apply, insertPairEquiv, Equiv.coe_fn_mk] using
        ((insertPairEquiv d n i).sum_comp
          (fun z => star (cupInsert d n i z w) * f z)).symm
    _ = _ := by
      simp only [cupInsert_apply_insertPair, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

theorem cupInsert_mulVec {d n : ℕ} (i : Fin (n + 1)) (f : Word d n → ℂ)
    (w : Word d (n + 2)) :
    ((cupInsert d n i) *ᵥ f) w =
      if w i.castSucc = w i.succ then f (erasePair i w) else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (erasePair i w)]
  · simp [cupInsert, apply_ite (fun c : ℂ => c * f (erasePair i w))]
  · intro b _ hb
    simp [cupInsert, Ne.symm hb]
  · simp

theorem cupInsert_adjoint_mul_same {d n : ℕ} (i : Fin (n + 1)) :
    (cupInsert d n i)ᴴ * cupInsert d n i = (d : ℂ) • (1 : Matrix (Word d n) (Word d n) ℂ) := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, cupInsert_adjoint_mulVec]
  simp [cupInsert_mulVec, Matrix.smul_mulVec, Pi.smul_apply]

theorem bond_apply {d n : ℕ} (i : Fin (n + 1)) (u v : Word d (n + 2)) :
    bond d n i u v =
      if u i.castSucc = u i.succ ∧ v i.castSucc = v i.succ ∧ erasePair i u = erasePair i v
      then (d : ℂ)⁻¹ else 0 := by
  rw [bond, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (erasePair i u)]
  · by_cases hu : u i.castSucc = u i.succ <;>
      by_cases hv : v i.castSucc = v i.succ <;>
      by_cases h : erasePair i u = erasePair i v <;>
      simp [cupInsert, hu, hv, h, eq_comm]
  · intro w _ hw
    simp [cupInsert, Ne.symm hw]
  · simp

theorem bond_adjoint {d n : ℕ} (i : Fin (n + 1)) : (bond d n i)ᴴ = bond d n i := by
  rw [bond, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp

theorem bond_mul_self {d n : ℕ} (hd : d ≠ 0) (i : Fin (n + 1)) :
    bond d n i * bond d n i = bond d n i := by
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold bond
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((cupInsert d n i)ᴴ), cupInsert_adjoint_mul_same,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  simp [smul_smul, hdc]


/-- The order-preserving embedding of the undeleted sites. -/
def skipPair {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 2) :=
  i.castSucc.succAbove (i.succAbove j)

theorem skipPair_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (skipPair i j).val = if j.val < i.val then j.val else j.val + 2 := by
  by_cases h : j.val < i.val
  · have h₁ : j.castSucc < i := h
    have h₂ : j.castSucc.castSucc < i.castSucc := h
    simp [skipPair, Fin.succAbove_of_castSucc_lt, h₁, h₂, h]
  · have h₁ : i ≤ j.castSucc := Nat.le_of_not_gt h
    have h₂ : i.castSucc ≤ j.succ.castSucc := by
      change i.val ≤ j.val + 1
      omega
    rw [skipPair, Fin.succAbove_of_le_castSucc _ _ h₁,
      Fin.succAbove_of_le_castSucc _ _ h₂, ite_eq_right h]
    rfl

theorem erasePair_apply {d n : ℕ} (i : Fin (n + 1)) (w : Word d (n + 2)) (j : Fin n) :
    erasePair i w j = w (skipPair i j) := rfl

@[simp] theorem insertPair_skipPair {d n : ℕ} (i : Fin (n + 1))
    (a b : Fin d) (w : Word d n) (j : Fin n) :
    insertPair i a b w (skipPair i j) = w j := by
  simp [skipPair, insertPair]

theorem insertPair_apply_before {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (w : Word d n) (j : Fin (n + 2)) (h : j.val < i.val) :
    insertPair i a b w j = w ⟨j.val, by omega⟩ := by
  let t : Fin n := ⟨j.val, by omega⟩
  have ht : skipPair i t = j := Fin.ext (by simp [skipPair_val, t, h])
  exact (congrArg (insertPair i a b w) ht).symm.trans (insertPair_skipPair i a b w t)

theorem insertPair_apply_after {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d)
    (w : Word d n) (j : Fin (n + 2)) (h : i.val + 1 < j.val) :
    insertPair i a b w j = w ⟨j.val - 2, by omega⟩ := by
  let t : Fin n := ⟨j.val - 2, by omega⟩
  have ht : skipPair i t = j := Fin.ext (by
    rw [skipPair_val, ite_eq_right]
    · change j.val - 2 + 2 = j.val
      omega
    · change ¬ j.val - 2 < i.val
      omega)
  exact (congrArg (insertPair i a b w) ht).symm.trans (insertPair_skipPair i a b w t)

private theorem erasePair_adjacent {d n : ℕ} (i : Fin n) (w : Word d n) :
    erasePair i.succ (insertPair i.castSucc (w i) (w i) w) = w := by
  funext j
  rw [erasePair_apply]
  have hvalue := skipPair_val i.succ j
  rcases lt_trichotomy j i with hj | hji | hj
  · have hji : j.val < i.val := hj
    have hv : (skipPair i.succ j).val = j.val := by
      simpa only [Fin.val_succ, ite_eq_left (Nat.lt_succ_of_lt hji)] using hvalue
    rw [insertPair_apply_before _ _ _ _ _ (by simpa [hv] using hji)]
    congr 1
    exact Fin.ext hv
  · subst j
    have hv : (skipPair i.succ i).val = i.val := by
      simp [skipPair_val]
    have he : skipPair i.succ i = i.castSucc.castSucc := Fin.ext hv
    rw [he, insertPair_left]
  · have hij : i.val < j.val := hj
    have hv : (skipPair i.succ j).val = j.val + 2 := by
      simpa only [Fin.val_succ, ite_eq_right (show ¬ j.val < i.val + 1 by omega)] using hvalue
    rw [insertPair_apply_after _ _ _ _ _ (by simp [hv]; omega)]
    congr 1
    exact Fin.ext (by simp [hv])

/-- Unnormalized adjacent cups have overlap exactly the identity. -/
theorem cupInsert_adjoint_mul_next {d n : ℕ} (i : Fin n) :
    (cupInsert d n i.castSucc)ᴴ * cupInsert d n i.succ = 1 := by
  apply Matrix.mulVec_injective
  funext f w
  rw [← Matrix.mulVec_mulVec, cupInsert_adjoint_mulVec, Matrix.one_mulVec]
  have hmid : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  have hlast (a : Fin d) : insertPair i.castSucc a a w i.succ.succ = w i := by
    rw [insertPair_apply_after _ _ _ _ _ (by simp)]
    rfl
  simp only [cupInsert_mulVec, hmid, insertPair_right, hlast]
  rw [Finset.sum_eq_single (w i)]
  · simp [erasePair_adjacent]
  · intro a _ ha
    simp [ha]
  · simp

theorem cupInsert_next_adjoint_mul {d n : ℕ} (i : Fin n) :
    (cupInsert d n i.succ)ᴴ * cupInsert d n i.castSucc = 1 := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (cupInsert_adjoint_mul_next (d := d) i)

theorem bond_mul_cup_same {d n : ℕ} (hd : d ≠ 0) (i : Fin (n + 1)) :
    bond d n i * cupInsert d n i = cupInsert d n i := by
  rw [bond, Matrix.smul_mul, Matrix.mul_assoc, cupInsert_adjoint_mul_same, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), one_smul]

theorem bond_mul_cup_next {d n : ℕ} (i : Fin n) :
    bond d n i.castSucc * cupInsert d n i.succ = (d : ℂ)⁻¹ • cupInsert d n i.castSucc := by
  rw [bond, Matrix.smul_mul, Matrix.mul_assoc, cupInsert_adjoint_mul_next, Matrix.mul_one]

theorem bond_next_mul_cup {d n : ℕ} (i : Fin n) :
    bond d n i.succ * cupInsert d n i.castSucc = (d : ℂ)⁻¹ • cupInsert d n i.succ := by
  rw [bond, Matrix.smul_mul, Matrix.mul_assoc, cupInsert_next_adjoint_mul, Matrix.mul_one]

end MixedSinglet
