import Mathlib
import Cup

open scoped BigOperators

namespace MixedSinglet

variable {d N : ℕ}

/-- Reflect the spin label on the selected sublattice. -/
def flipWord (bit : Fin N → Bool) : Equiv.Perm (Word d N) :=
  Function.Involutive.toPerm (fun u i => if bit i then (u i).rev else u i) (by
    intro u
    funext i
    by_cases h : bit i <;> simp [h])

@[simp] theorem flipWord_apply (bit : Fin N → Bool) (u : Word d N) (i : Fin N) :
    flipWord bit u i = if bit i then (u i).rev else u i := rfl

def sitePhase (flip : Bool) (x : Fin d) : ℂ :=
  if flip then (-1) ^ x.val else 1

def wordPhase (bit : Fin N → Bool) (u : Word d N) : ℂ :=
  ∏ i, sitePhase (bit i) (u i)

theorem sitePhase_mul_self (b : Bool) (x : Fin d) :
    sitePhase b x * sitePhase b x = 1 := by
  cases b <;> simp [sitePhase, ← mul_pow]

theorem wordPhase_mul_self (bit : Fin N → Bool) (u : Word d N) :
    wordPhase bit u * wordPhase bit u = 1 := by
  simp [wordPhase, ← Finset.prod_mul_distrib, sitePhase_mul_self]

theorem wordPhase_ne_zero (bit : Fin N → Bool) (u : Word d N) :
    wordPhase bit u ≠ 0 := by
  intro h
  have h' := wordPhase_mul_self bit u
  simp [h] at h'

theorem wordPhase_star (bit : Fin N → Bool) (u : Word d N) :
    star (wordPhase bit u) = wordPhase bit u := by
  rw [wordPhase, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : bit i <;> simp [sitePhase]

/-- Matrix entries after the real orthogonal, sitewise signed basis change. -/
def gauge (bit : Fin N → Bool) (A : Matrix (Word d N) (Word d N) ℂ) :
    Matrix (Word d N) (Word d N) ℂ :=
  fun u v => wordPhase bit u * wordPhase bit v * A (flipWord bit u) (flipWord bit v)

theorem gauge_mul (bit : Fin N → Bool) (A B : Matrix (Word d N) (Word d N) ℂ) :
    gauge bit (A * B) = gauge bit A * gauge bit B := by
  ext u v
  simp only [gauge, Matrix.mul_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (flipWord bit)
    (fun w => wordPhase bit u * wordPhase bit v * (A (flipWord bit u) w * B w (flipWord bit v)))]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = wordPhase bit u * wordPhase bit v * (A (flipWord bit u) (flipWord bit w) *
        B (flipWord bit w) (flipWord bit v)) * (wordPhase bit w * wordPhase bit w) := by
      rw [wordPhase_mul_self, mul_one]
    _ = _ := by ring

theorem gauge_adj (bit : Fin N → Bool) (A : Matrix (Word d N) (Word d N) ℂ) :
    (gauge bit A).conjTranspose = gauge bit A.conjTranspose := by
  ext u v
  simp only [Matrix.conjTranspose_apply, gauge, star_mul, wordPhase_star]
  ring

theorem gauge_trace (bit : Fin N → Bool) (A : Matrix (Word d N) (Word d N) ℂ) :
    Matrix.trace (gauge bit A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, gauge, wordPhase_mul_self, one_mul]
  exact Equiv.sum_comp (flipWord bit) fun u => A u u

theorem gauge_sum {J : Type*} [Fintype J] (bit : Fin N → Bool)
    (A : J → Matrix (Word d N) (Word d N) ℂ) :
    gauge bit (∑ i, A i) = ∑ i, gauge bit (A i) := by
  ext u v
  simp [gauge, Matrix.sum_apply, Finset.mul_sum]

def gaugeVec (bit : Fin N → Bool) (x : Word d N → ℂ) : Word d N → ℂ :=
  fun u => wordPhase bit u * x (flipWord bit u)

theorem gaugeVec_injective (bit : Fin N → Bool) :
    Function.Injective (gaugeVec (d := d) bit) := by
  intro x y h
  funext w
  obtain ⟨u, rfl⟩ := (flipWord bit).surjective w
  exact mul_left_cancel₀ (wordPhase_ne_zero bit u) (congrFun h u)

theorem gaugeVec_surjective (bit : Fin N → Bool) :
    Function.Surjective (gaugeVec (d := d) bit) := by
  intro y
  refine ⟨fun w => wordPhase bit ((flipWord bit).symm w) * y ((flipWord bit).symm w), ?_⟩
  funext u
  simp [gaugeVec, ← mul_assoc, wordPhase_mul_self]

@[simp] theorem gaugeVec_zero (bit : Fin N → Bool) :
    gaugeVec (d := d) bit 0 = 0 := by
  funext u
  simp [gaugeVec]

theorem gauge_mulVec (bit : Fin N → Bool) (A : Matrix (Word d N) (Word d N) ℂ)
    (x : Word d N → ℂ) :
    (gauge bit A).mulVec (gaugeVec bit x) = gaugeVec bit (A.mulVec x) := by
  funext u
  simp only [gauge, gaugeVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Equiv.sum_comp (flipWord bit) (fun w => wordPhase bit u * (A (flipWord bit u) w * x w))]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = wordPhase bit u * (A (flipWord bit u) (flipWord bit w) * x (flipWord bit w)) *
        (wordPhase bit w * wordPhase bit w) := by ring
    _ = _ := by rw [wordPhase_mul_self, mul_one]


/-- Equality off the selected pair is exactly equality of the two shortened words. -/
theorem erasePair_eq_iff {n : ℕ} (i : Fin (n + 1)) (u v : Word d (n + 2)) :
    erasePair i u = erasePair i v ↔
      ∀ j, j ≠ i.castSucc → j ≠ i.succ → u j = v j := by
  constructor
  · intro h j hl hr
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
    have hki : k ≠ i := by
      intro he
      subst k
      exact hr (Fin.succAbove_of_le_castSucc _ _ le_rfl)
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
    exact congrFun h l
  · intro h
    funext j
    apply h
    · exact Fin.succAbove_ne _ _
    · rw [← Fin.succAbove_of_le_castSucc i.castSucc i le_rfl]
      exact fun he => Fin.succAbove_ne _ _ (Fin.succAbove_right_injective he)

theorem erasePair_flip_eq_iff {n : ℕ} (bit : Fin (n + 2) → Bool) (i : Fin (n + 1))
    (u v : Word d (n + 2)) :
    erasePair i (flipWord bit u) = erasePair i (flipWord bit v) ↔
      erasePair i u = erasePair i v := by
  rw [erasePair_eq_iff, erasePair_eq_iff]
  constructor <;> intro h j hl hr <;> specialize h j hl hr
  · cases hj : bit j <;> simpa [flipWord_apply, hj] using h
  · rw [flipWord_apply, flipWord_apply, h]

theorem wordPhase_pair {n : ℕ} (bit : Fin (n + 2) → Bool) (i : Fin (n + 1))
    (u v : Word d (n + 2)) (h : erasePair i u = erasePair i v) :
    wordPhase bit u * wordPhase bit v =
      (sitePhase (bit i.castSucc) (u i.castSucc) * sitePhase (bit i.castSucc) (v i.castSucc)) *
        (sitePhase (bit i.succ) (u i.succ) * sitePhase (bit i.succ) (v i.succ)) := by
  simp only [wordPhase, ← Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succAbove _ i.castSucc, Fin.prod_univ_succAbove _ i,
    Fin.succAbove_of_le_castSucc _ _ le_rfl, ← mul_assoc]
  have hh : (∏ j : Fin n,
      sitePhase (bit (i.castSucc.succAbove (i.succAbove j))) (u (i.castSucc.succAbove (i.succAbove j))) *
      sitePhase (bit (i.castSucc.succAbove (i.succAbove j))) (v (i.castSucc.succAbove (i.succAbove j)))) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    have he : u (i.castSucc.succAbove (i.succAbove j)) =
        v (i.castSucc.succAbove (i.succAbove j)) := congrFun h j
    rw [he, sitePhase_mul_self]
  rw [hh, mul_one]

private theorem rev_eq_iff_add (x y : Fin d) :
    x.rev = y ↔ x.val + y.val = d - 1 := by
  rw [Fin.ext_iff, Fin.val_rev]
  have hx := x.isLt
  have hy := y.isLt
  omega

private theorem opposite_site_phase (x y z w : Fin d)
    (hu : x.val + y.val = d - 1) (hv : z.val + w.val = d - 1) :
    (-1 : ℂ) ^ (y.val + w.val) = (-1) ^ (x.val + z.val) := by
  let a := x.val + z.val
  let b := y.val + w.val
  have hsum : b + a = (d - 1) * 2 := by
    dsimp [a, b]
    omega
  have hprod : (-1 : ℂ) ^ b * (-1) ^ a = 1 := by
    rw [← pow_add, hsum, mul_comm (d - 1) 2, pow_mul, neg_one_sq, one_pow]
  have hsquare : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by
    rw [← mul_pow]
    simp
  change (-1 : ℂ) ^ b = (-1) ^ a
  calc
    _ = (-1 : ℂ) ^ b * ((-1) ^ a * (-1) ^ a) := by rw [hsquare, mul_one]
    _ = ((-1) ^ b * (-1) ^ a) * (-1 : ℂ) ^ a := by ring
    _ = _ := by rw [hprod, one_mul]

/-- Signed singlet interactions in the spin coordinate convention of the target. -/
theorem gauge_bond {n : ℕ} (bit : Fin (n + 2) → Bool) (i : Fin (n + 1))
    (hbit : bit i.succ = !(bit i.castSucc)) (u v : Word d (n + 2)) :
    gauge bit (bond d n i) u v =
      if (u i.castSucc).val + (u i.succ).val = d - 1 ∧
          (v i.castSucc).val + (v i.succ).val = d - 1 ∧ erasePair i u = erasePair i v
      then ((-1 : ℂ) ^ ((u i.castSucc).val + (v i.castSucc).val) / (d : ℂ)) else 0 := by
  have hs (w : Word d (n + 2)) :
      flipWord bit w i.castSucc = flipWord bit w i.succ ↔
        (w i.castSucc).val + (w i.succ).val = d - 1 := by
    rw [flipWord_apply, flipWord_apply, hbit]
    cases hh : bit i.castSucc
    · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      rw [eq_comm, rev_eq_iff_add, Nat.add_comm]
    · simp [rev_eq_iff_add]
  simp only [gauge, bond_apply, hs, erasePair_flip_eq_iff]
  split
  · rename_i hh
    rw [wordPhase_pair bit i u v hh.2.2]
    cases hb : bit i.castSucc
    · simp only [hb, hbit, Bool.not_false, sitePhase, Bool.false_eq_true, ite_false,
        ite_true, one_mul, ← pow_add, div_eq_mul_inv]
      rw [opposite_site_phase _ _ _ _ hh.1 hh.2.1]
    · simp [hb, hbit, sitePhase, ← pow_add, div_eq_mul_inv]
  · simp

def oddSite {n : ℕ} (i : Fin n) : Bool := decide (i.val % 2 = 1)

theorem oddSite_next {n : ℕ} (i : Fin (n + 1)) :
    oddSite i.succ = !(oddSite i.castSucc) := by
  change decide ((i.val + 1) % 2 = 1) = !(decide (i.val % 2 = 1))
  by_cases h : i.val % 2 = 1
  · simp [h, show (i.val + 1) % 2 ≠ 1 by omega]
  · simp [h, show (i.val + 1) % 2 = 1 by omega]


private theorem equality_product {n : ℕ} (i : Fin (n + 1)) (u v : Word d (n + 2)) :
    (∏ j, if j = i.castSucc ∨ j = i.succ ∨ u j = v j then (1 : ℂ) else 0) =
      if erasePair i u = erasePair i v then 1 else 0 := by
  classical
  split
  · rename_i he
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i.castSucc
    · simp [hj]
    by_cases hk : j = i.succ
    · simp [hk]
    have hab := (erasePair_eq_iff i u v).mp he j hj hk
    simp [hab]
  · rename_i he
    rw [erasePair_eq_iff] at he
    push Not at he
    obtain ⟨j, hj, hk, huv⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hk, huv])

theorem gauge_bond_eq_target {n : ℕ} (i : Fin (n + 1)) (u v : Word d (n + 2)) :
    gauge oddSite (bond d n i) u v =
      if (u i.castSucc).val + (u i.succ).val = d - 1 ∧
          (v i.castSucc).val + (v i.succ).val = d - 1 then
        ((-1 : ℂ) ^ ((u i.castSucc).val + (v i.castSucc).val) / (d : ℂ)) *
          (∏ j, if j = i.castSucc ∨ j = i.succ ∨ u j = v j then (1 : ℂ) else 0)
      else 0 := by
  rw [gauge_bond oddSite i (oddSite_next i), equality_product]
  by_cases hu : (u i.castSucc).val + (u i.succ).val = d - 1 <;>
    by_cases hv : (v i.castSucc).val + (v i.succ).val = d - 1 <;>
    by_cases he : erasePair i u = erasePair i v <;> simp [hu, hv, he]

end MixedSinglet
