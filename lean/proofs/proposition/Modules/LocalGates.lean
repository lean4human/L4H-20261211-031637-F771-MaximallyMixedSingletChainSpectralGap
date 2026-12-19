import Deletion
import Padding

open scoped BigOperators Matrix

namespace MixedSinglet

/-- An interior bond viewed after one site is added to each end. -/
def innerBond {n : ℕ} (i : Fin (n + 1)) : Fin (n + 3) :=
  i.succ.castSucc

@[simp] theorem innerBond_val {n : ℕ} (i : Fin (n + 1)) :
    (innerBond i).val = i.val + 1 := rfl

private theorem interiorWord_insertPair {d n : ℕ} (i : Fin (n + 1))
    (a b : Fin d) (w : Word d (n + 2)) :
    interiorWord (insertPair (innerBond i) a b w) =
      insertPair i a b (interiorWord w) := by
  funext j
  change insertPair (innerBond i) a b w j.castSucc.succ =
    insertPair i a b (interiorWord w) j
  by_cases hlt : j.val < i.val
  · rw [insertPair_apply_before _ _ _ _ _ (by simpa using hlt),
      insertPair_apply_before _ _ _ _ _ hlt, interiorWord]
    exact congrArg w (Fin.ext rfl)
  by_cases hleft : j.val = i.val
  · have hj : j = i.castSucc := Fin.ext hleft
    subst j
    have h : i.castSucc.castSucc.succ = (innerBond i).castSucc := Fin.ext rfl
    rw [h, insertPair_left, insertPair_left]
  by_cases hright : j.val = i.val + 1
  · have hj : j = i.succ := Fin.ext hright
    subst j
    have h : i.succ.castSucc.succ = (innerBond i).succ := rfl
    rw [h, insertPair_right, insertPair_right]
  · have hj : i.val + 1 < j.val := by omega
    rw [insertPair_apply_after _ _ _ _ _ (by simp; omega),
      insertPair_apply_after _ _ _ _ _ hj, interiorWord]
    congr 1
    apply Fin.ext
    simp
    omega

private theorem insertPair_inner_first {d n : ℕ} (i : Fin (n + 1))
    (a b : Fin d) (w : Word d (n + 2)) :
    insertPair (innerBond i) a b w 0 = w 0 := by
  rw [insertPair_apply_before _ _ _ _ _ (by simp)]
  rfl

private theorem insertPair_inner_last {d n : ℕ} (i : Fin (n + 1))
    (a b : Fin d) (w : Word d (n + 2)) :
    insertPair (innerBond i) a b w (Fin.last (n + 3)) = w (Fin.last (n + 1)) := by
  rw [insertPair_apply_after _ _ _ _ _ (by simp; omega)]
  rfl

private theorem erasePair_inner_first {d n : ℕ} (i : Fin (n + 1))
    (w : Word d (n + 4)) : erasePair (innerBond i) w 0 = w 0 := by
  rw [erasePair_apply]
  exact congrArg w (Fin.ext (by simp [skipPair_val]))

private theorem erasePair_inner_last {d n : ℕ} (i : Fin (n + 1))
    (w : Word d (n + 4)) :
    erasePair (innerBond i) w (Fin.last (n + 1)) = w (Fin.last (n + 3)) := by
  rw [erasePair_apply]
  congr 1
  apply Fin.ext
  rw [skipPair_val, ite_eq_right (by simp; omega)]
  rfl

private theorem interiorWord_erasePair {d n : ℕ} (i : Fin (n + 1))
    (w : Word d (n + 4)) :
    interiorWord (erasePair (innerBond i) w) = erasePair i (interiorWord w) := by
  let a := w (innerBond i).castSucc
  let b := w (innerBond i).succ
  calc
    _ = erasePair i (insertPair i a b (interiorWord (erasePair (innerBond i) w))) :=
      (erasePair_insertPair ..).symm
    _ = _ := by rw [← interiorWord_insertPair, insertPair_erasePair]

private theorem eq_iff_ends_interior {d n : ℕ} (u v : Word d (n + 2)) :
    u = v ↔ u 0 = v 0 ∧ u (Fin.last (n+1)) = v (Fin.last (n+1)) ∧
      interiorWord u = interiorWord v := by
  refine ⟨fun h => by rw [h]; simp, ?_⟩
  rintro ⟨h₀, h₁, hmid⟩
  funext j
  by_cases hj : j.val = 0
  · rw [show j = 0 from Fin.ext hj, h₀]
  by_cases hk : j.val = n + 1
  · rw [show j = Fin.last (n + 1) from Fin.ext hk, h₁]
  let k : Fin n := ⟨j.val - 1, by omega⟩
  have he : k.castSucc.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
  rw [← he]
  exact congrFun hmid k

theorem cupInsert_innerBond_eq_pad {d n : ℕ} (i : Fin (n + 1)) :
    cupInsert d (n + 2) (innerBond i) = pad (cupInsert d n i) := by
  ext u v
  have hl : u (innerBond i).castSucc = interiorWord u i.castSucc := rfl
  have hr : u (innerBond i).succ = interiorWord u i.succ := rfl
  simp only [cupInsert, pad, hl, hr, eq_iff_ends_interior (erasePair (innerBond i) u) v,
    erasePair_inner_first, erasePair_inner_last, interiorWord_erasePair]
  split_ifs <;> simp_all

theorem deletePair_innerBond_eq_pad {d n : ℕ} (i : Fin (n + 1)) (a b : Fin d) :
    deletePair d (n + 2) (innerBond i) a b = pad (deletePair d n i a b) := by
  ext u v
  simp only [deletePair, pad, eq_iff_ends_interior (insertPair (innerBond i) a b u) v,
    insertPair_inner_first, insertPair_inner_last, interiorWord_insertPair]
  split_ifs <;> simp_all

theorem bond_innerBond_eq_pad {d n : ℕ} (i : Fin (n + 1)) :
    bond d (n + 2) (innerBond i) = pad (bond d n i) := by
  rw [bond, bond, cupInsert_innerBond_eq_pad, pad_adjoint, ← pad_mul, ← pad_smul]

end MixedSinglet
