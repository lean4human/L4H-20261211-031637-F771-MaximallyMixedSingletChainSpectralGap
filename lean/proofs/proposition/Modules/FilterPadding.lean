import ChainFilter
import LocalGates

open scoped Matrix

namespace MixedSinglet

private theorem bondComplement_eq_pad {d n i : ℕ} (hlo : 1 ≤ i) (hhi : i ≤ n + 1) :
    bondComplement d (n+2) i = pad (bondComplement d n (i - 1)) := by
  have hi₁ : i < n+2+1 := by omega
  have hi₂ : i - 1 < n+1 := by omega
  have hj : (⟨i, hi₁⟩ : Fin (n+3)) = innerBond ⟨i - 1, hi₂⟩ :=
    Fin.ext (by rw [innerBond_val]; dsimp; omega)
  rw [bondComplement, dite_eq_left hi₁, bondComplement, dite_eq_left hi₂,
    hj, bond_innerBond_eq_pad, pad_sub, pad_one]

private theorem chainFilterLayerMatrix_eq_pad {d n : ℕ} (layer : List ℕ)
    (h : ∀ i ∈ layer, 1 ≤ i ∧ i ≤ n + 1) :
    chainFilterLayerMatrix d (n+2) layer =
      pad (chainFilterLayerMatrix d n (layer.map (· - 1))) := by
  induction layer with
  | nil => simp [chainFilterLayerMatrix, pad_one]
  | cons i layer ih =>
    have hi := h i (by simp)
    have htail : ∀ j ∈ layer, 1 ≤ j ∧ j ≤ n + 1 := by
      intro j hj
      exact h j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, chainFilterLayerMatrix, chainFilterLayerMatrix, pad_mul,
      ih htail, bondComplement_eq_pad hi.1 hi.2]

/-- The retained filter gates written on the chain with the outer sites removed. -/
noncomputable def interiorChainFilterMatrix (d t : ℕ) :
    ℕ → Matrix (Word d (6*t+2)) (Word d (6*t+2)) ℂ
  | 0 => 1
  | k+1 =>
    chainFilterLayerMatrix d (6*t)
      (((alternatingBondLayer (6*t+2) k).filter (inBondInterval (3*t+1) k)).map (· - 1)) *
      interiorChainFilterMatrix d t k

theorem chainFilterMatrix_eq_pad {d t k : ℕ} (hk : k ≤ 2*t) :
    chainFilterMatrix d (6*t+2) (3*t+1) k = pad (interiorChainFilterMatrix d t k) := by
  induction k with
  | zero => simp [chainFilterMatrix, interiorChainFilterMatrix, pad_one]
  | succ k ih =>
    have h : ∀ i ∈ (alternatingBondLayer (6*t+2) k).filter (inBondInterval (3*t+1) k),
        1 ≤ i ∧ i ≤ 6*t + 1 := by
      intro i hi
      have hb := (List.mem_filter.mp hi).2
      have hb' : i ≤ 3*t+1+k ∧ 3*t+1 ≤ i+k := of_decide_eq_true hb
      omega
    rw [chainFilterMatrix, interiorChainFilterMatrix, pad_mul,
      chainFilterLayerMatrix_eq_pad _ h, ih (Nat.le_of_succ_le hk)]

/-- The residual filter and deletion both act as identity on the two padded sites. -/
theorem filteredDeletion_eq_pad (d t : ℕ) (a b : Fin d) :
    filteredDeletion d t a b =
      pad (interiorChainFilterMatrix d t (2*t) *
        deletePair d (6*t+2) ⟨3*t+1, by omega⟩ a b) := by
  have hi : (⟨3*t+2, by omega⟩ : Fin (((6*t+2)+2)+1)) =
      innerBond (⟨3*t+1, by omega⟩ : Fin ((6*t+2)+1)) := rfl
  rw [filteredDeletion, chainFilterMatrix_eq_pad le_rfl, hi, deletePair_innerBond_eq_pad, pad_mul]

end MixedSinglet
