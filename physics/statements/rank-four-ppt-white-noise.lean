import Mathlib

/-! White-noise robustness of rank-four three-qubit PPT states.
Source: Qian and Zhang, arXiv:2611.24473, §6, question 1.
The proposed universal upper bound is the threshold attained by their GHZ-diagonal example. -/

namespace OMA.Physics.rank_four_ppt_white_noise

open scoped BigOperators ComplexOrder

abbrev Basis := Fin 3 → Fin 2
abbrev Operator := Matrix Basis Basis ℂ

/-- Partial transpose in the computational basis on qubit r. -/
def partialTranspose (ρ : Operator) (r : Fin 3) : Operator :=
  fun i j => ρ (Function.update i r (j r)) (Function.update j r (i r))

/-- Amplitude at i of a tensor product of three local vectors. -/
def amplitude (v : Fin 3 → Fin 2 → ℂ) (i : Basis) : ℂ :=
  ∏ r, v r (i r)

/-- A finite convex combination of projectors onto normalised product vectors. -/
def FullySeparable (σ : Operator) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Fin 3 → Fin 2 → ℂ),
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    (∀ k r, (∑ b, Complex.normSq (v k r b)) = 1) ∧
    ∀ i j, σ i j = ∑ k, (w k : ℂ) * amplitude (v k) i * star (amplitude (v k) j)

theorem main (ρ : Operator) (hpos : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hppt : ∀ r, (partialTranspose ρ r).PosSemidef) (hrank : ρ.rank = 4) :
    let noise : ℝ := 1 - 1 / Real.sqrt 2
    FullySeparable (((1 - noise : ℝ) : ℂ) • ρ + ((noise / 8 : ℝ) : ℂ) • (1 : Operator)) := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
