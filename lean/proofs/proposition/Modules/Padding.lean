import Mathlib
import Gauge

open scoped BigOperators

namespace MixedSinglet

def interiorWord {d n : ℕ} (w : Word d (n + 2)) : Word d n :=
  fun j => w j.castSucc.succ

def addGuards {d n : ℕ} (l r : Fin d) (w : Word d n) : Word d (n + 2) :=
  Fin.cons l (Fin.snoc w r)

@[simp] theorem addGuards_first {d n : ℕ} (l r : Fin d) (w : Word d n) :
    addGuards l r w 0 = l := Fin.cons_zero _ _

@[simp] theorem addGuards_last {d n : ℕ} (l r : Fin d) (w : Word d n) :
    addGuards l r w (Fin.last (n + 1)) = r := by
  rw [← Fin.succ_last, addGuards, Fin.cons_succ, Fin.snoc_last]

@[simp] theorem interiorWord_addGuards {d n : ℕ} (l r : Fin d) (w : Word d n) :
    interiorWord (addGuards l r w) = w := by
  funext j
  simp [interiorWord, addGuards]

theorem addGuards_interiorWord {d n : ℕ} (w : Word d (n + 2)) :
    addGuards (w 0) (w (Fin.last (n + 1))) (interiorWord w) = w := by
  funext i
  refine Fin.cases (by simp) (fun k => ?_) i
  refine Fin.lastCases (by rw [Fin.succ_last]; simp) (fun j => ?_) k
  simp [interiorWord, addGuards]

def guardsEquiv (d n : ℕ) : (Fin d × Fin d × Word d n) ≃ Word d (n + 2) where
  toFun x := addGuards x.1 x.2.1 x.2.2
  invFun w := (w 0, w (Fin.last (n + 1)), interiorWord w)
  left_inv _ := by simp
  right_inv := addGuards_interiorWord

/-- Extend a rectangular matrix by identities on the two exterior sites. -/
def pad {d a b : ℕ} (A : Matrix (Word d a) (Word d b) ℂ) :
    Matrix (Word d (a + 2)) (Word d (b + 2)) ℂ :=
  fun u v => if u 0 = v 0 ∧ u (Fin.last (a + 1)) = v (Fin.last (b + 1))
    then A (interiorWord u) (interiorWord v) else 0

@[simp] theorem pad_apply_addGuards {d a b : ℕ} (A : Matrix (Word d a) (Word d b) ℂ)
    (l r l' r' : Fin d) (u : Word d a) (v : Word d b) :
    pad A (addGuards l r u) (addGuards l' r' v) = if l = l' ∧ r = r' then A u v else 0 := by
  simp [pad]

theorem pad_mul {d a b c : ℕ} (A : Matrix (Word d a) (Word d b) ℂ)
    (B : Matrix (Word d b) (Word d c) ℂ) : pad (A * B) = pad A * pad B := by
  ext u v
  rw [Matrix.mul_apply]
  rw [← Equiv.sum_comp (guardsEquiv d b) (fun w => pad A u w * pad B w v)]
  simp only [guardsEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, pad, addGuards_first,
    addGuards_last, interiorWord_addGuards]
  rw [Finset.sum_eq_single (u 0)]
  · rw [Finset.sum_eq_single (u (Fin.last (a + 1)))]
    · by_cases hl : u 0 = v 0 <;>
        by_cases hr : u (Fin.last (a + 1)) = v (Fin.last (c + 1)) <;>
        simp [hl, hr, Matrix.mul_apply]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem pad_add {d a b : ℕ} (A B : Matrix (Word d a) (Word d b) ℂ) :
    pad (A + B) = pad A + pad B := by
  ext u v
  simp only [pad, Matrix.add_apply]
  split <;> simp

theorem pad_zero {d a b : ℕ} :
    pad (0 : Matrix (Word d a) (Word d b) ℂ) = 0 := by
  ext u v
  simp [pad]

theorem pad_one {d a : ℕ} :
    pad (1 : Matrix (Word d a) (Word d a) ℂ) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [pad]
  · have hcombine (h₁ : u 0 = v 0) (h₂ : u (Fin.last (a + 1)) = v (Fin.last (a + 1)))
        (h₃ : interiorWord u = interiorWord v) : False := by
      apply h
      rw [← addGuards_interiorWord u, ← addGuards_interiorWord v, h₁, h₂, h₃]
    simp only [pad, Matrix.one_apply, ite_eq_right h]
    split
    · rename_i hg
      simp [show interiorWord u ≠ interiorWord v from fun he => hcombine hg.1 hg.2 he]
    · rfl

theorem pad_sub {d a b : ℕ} (A B : Matrix (Word d a) (Word d b) ℂ) :
    pad (A - B) = pad A - pad B := by
  ext u v
  simp only [pad, Matrix.sub_apply]
  split <;> simp

theorem pad_smul {d a b : ℕ} (s : ℂ) (A : Matrix (Word d a) (Word d b) ℂ) :
    pad (s • A) = s • pad A := by
  ext u v
  simp only [pad, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

theorem pad_sum {d a b : ℕ} {J : Type*} (s : Finset J)
    (A : J → Matrix (Word d a) (Word d b) ℂ) : pad (∑ i ∈ s, A i) = ∑ i ∈ s, pad (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pad_zero]
  | insert j s hj ih => simp [Finset.sum_insert hj, pad_add, ih]

private theorem wordPhase_split {d n : ℕ} (bit : Fin (n + 2) → Bool) (w : Word d (n + 2)) :
    wordPhase bit w = sitePhase (bit 0) (w 0) *
      (wordPhase (fun j => bit j.castSucc.succ) (interiorWord w) *
        sitePhase (bit (Fin.last (n + 1))) (w (Fin.last (n + 1)))) := by
  unfold wordPhase
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [interiorWord]

theorem gauge_pad {d n : ℕ} (bit : Fin (n + 2) → Bool)
    (A : Matrix (Word d n) (Word d n) ℂ) :
    gauge bit (pad A) = pad (gauge (fun j => bit j.castSucc.succ) A) := by
  ext u v
  have hflip (i : Fin (n + 2)) : flipWord bit u i = flipWord bit v i ↔ u i = v i := by
    cases hb : bit i <;> simp [flipWord_apply, hb]
  simp only [gauge, pad, hflip]
  split
  · rename_i h
    have hinner (w : Word d (n + 2)) :
        interiorWord (flipWord bit w) = flipWord (fun j => bit j.castSucc.succ) (interiorWord w) := rfl
    rw [hinner, hinner, wordPhase_split bit u, wordPhase_split bit v, h.1, h.2]
    calc
      _ = (sitePhase (bit 0) (v 0) * sitePhase (bit 0) (v 0)) *
          (sitePhase (bit (Fin.last (n + 1))) (v (Fin.last (n + 1))) *
            sitePhase (bit (Fin.last (n + 1))) (v (Fin.last (n + 1)))) *
          (wordPhase (fun j => bit j.castSucc.succ) (interiorWord u) *
            wordPhase (fun j => bit j.castSucc.succ) (interiorWord v) *
              A (flipWord (fun j => bit j.castSucc.succ) (interiorWord u))
                (flipWord (fun j => bit j.castSucc.succ) (interiorWord v))) := by ring
      _ = _ := by rw [sitePhase_mul_self, sitePhase_mul_self, one_mul, one_mul]
  · simp


theorem pad_adjoint {d a b : ℕ} (A : Matrix (Word d a) (Word d b) ℂ) :
    (pad A).conjTranspose = pad A.conjTranspose := by
  ext u v
  simp only [pad, Matrix.conjTranspose_apply]
  by_cases hl : u 0 = v 0 <;> by_cases hr : u (Fin.last (b + 1)) = v (Fin.last (a + 1)) <;>
    simp [hl, hr, eq_comm (a := v 0), eq_comm (a := v (Fin.last (a + 1)))]

end MixedSinglet
