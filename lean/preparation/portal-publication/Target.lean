import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∀ ε : ℝ, 0 < ε →
      ∃ m : ℕ, 1 ≤ m ∧
        let SiteWord := Fin (m + 2) → Fin d
        let InteriorWord := Fin m → Fin d
        let left (bond : Fin (m + 1)) : Fin (m + 2) :=
          ⟨bond.val, Nat.lt_trans bond.isLt (Nat.lt_succ_self (m + 1))⟩
        let right (bond : Fin (m + 1)) : Fin (m + 2) :=
          ⟨bond.val + 1, Nat.succ_lt_succ bond.isLt⟩
        let firstSite : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
        let lastSite : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        let interior (word : SiteWord) : InteriorWord :=
          fun site =>
            word ⟨site.val + 1,
              Nat.lt_trans (Nat.succ_lt_succ site.isLt) (Nat.lt_succ_self (m + 1))⟩
        let hamiltonian : Matrix SiteWord SiteWord ℂ :=
          fun u v =>
            Finset.univ.sum fun (bond : Fin (m + 1)) =>
              if (u (left bond)).val + (u (right bond)).val = d - 1 ∧
                  (v (left bond)).val + (v (right bond)).val = d - 1 then
                ((-1 : ℂ) ^ ((u (left bond)).val + (v (left bond)).val) / (d : ℂ)) *
                  (Finset.univ.prod fun (site : Fin (m + 2)) =>
                    if site = left bond ∨ site = right bond ∨ u site = v site then
                      (1 : ℂ)
                    else 0)
              else 0
        ∃ projection : Matrix SiteWord SiteWord ℂ,
          projection.conjTranspose = projection ∧
          projection * projection = projection ∧
          (∀ v : SiteWord → ℂ, projection.mulVec v = v ↔ hamiltonian.mulVec v = 0) ∧
          0 < (Matrix.trace projection).re ∧
          ∃ observable : Matrix InteriorWord InteriorWord ℂ,
            let padded : Matrix SiteWord SiteWord ℂ :=
              fun u v =>
                if u firstSite = v firstSite ∧ u lastSite = v lastSite then
                  observable (interior u) (interior v)
                else 0
            let excitation := hamiltonian * padded
            let groundDimension := (Matrix.trace projection).re
            let firstMoment :=
              (Matrix.trace (projection * padded.conjTranspose * excitation)).re /
                groundDimension
            let secondMoment :=
              (Matrix.trace (projection * excitation.conjTranspose * excitation)).re /
                groundDimension
            0 < firstMoment ∧ secondMoment < (1 - 2 / (d : ℝ) + ε) * firstMoment
