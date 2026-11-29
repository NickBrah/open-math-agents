import Mathlib

/-!
# The entropy of a partition of unity

Source: https://mathoverflow.net/questions/375916 (Yakov Shklarov)
Credit: @NickBrah

We use the pointwise-product join proposed in the question. A labelled ordinary
partition is represented by zero-one weights. Empty or null labels can be
discarded without changing entropy. The pointwise assertion concerns the author's
posterior information of the observed word under an ergodic transformation.
-/

noncomputable section

namespace OMA.S_mo_375916

open MeasureTheory Filter
open scoped BigOperators ENNReal

variable {X : Type*} [MeasurableSpace X]

structure Observation (X : Type*) [MeasurableSpace X] (m : ℕ) where
  weight : Fin m → X → ℝ
  measurable_weight : ∀ i, Measurable (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  total : ∀ x, ∑ i, weight i x = 1

def Observation.Crisp {m : ℕ} (P : Observation X m) : Prop :=
  ∀ i x, P.weight i x = 0 ∨ P.weight i x = 1

def likelihood {m n : ℕ} (T : X → X) (P : Observation X m)
    (w : Fin n → Fin m) (x : X) : ℝ :=
  ∏ t : Fin n, P.weight (w t) ((T^[t.val]) x)

def information (μ : Measure X) (f : X → ℝ) : ℝ :=
  let mass := ∫ x, f x ∂μ
  ∫ x, (f x / mass) * Real.log (f x / mass) ∂μ

def blockInfo {m : ℕ} (μ : Measure X) (T : X → X)
    (P : Observation X m) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin m,
    (∫ x, likelihood T P w x ∂μ) * information μ (likelihood T P w)

-- Subadditivity gives this infimum as the limit of normalized block information.
def rate {m : ℕ} (μ : Measure X) (T : X → X) (P : Observation X m) : ℝ :=
  ⨅ n : ℕ, blockInfo μ T P (n + 1) / ((n : ℝ) + 1)

def HasWordLaw {m : ℕ} (μ : Measure X) (T : X → X) (P : Observation X m)
    (ν : Measure (ℕ → Fin m)) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin m),
    ν {y | ∀ t : Fin n, y t.val = w t} =
      ENNReal.ofReal (∫ x, likelihood T P w x ∂μ)

theorem main (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (hT : MeasurePreserving T μ μ) :
    ((⨆ (m : ℕ) (P : Observation X m), ENNReal.ofReal (rate μ T P)) =
      ⨆ (m : ℕ) (P : Observation X m) (_ : P.Crisp), ENNReal.ofReal (rate μ T P)) ∧
    (Ergodic T μ → ∀ (m : ℕ) (P : Observation X m)
      (ν : Measure (ℕ → Fin m)) [IsProbabilityMeasure ν], HasWordLaw μ T P ν →
      ∀ᵐ y ∂ν, Tendsto
        (fun n : ℕ => information μ (likelihood T P (fun t : Fin (n+1) => y t.val)) /
          ((n : ℝ) + 1)) atTop (nhds (rate μ T P))) := by
  sorry

end OMA.S_mo_375916
