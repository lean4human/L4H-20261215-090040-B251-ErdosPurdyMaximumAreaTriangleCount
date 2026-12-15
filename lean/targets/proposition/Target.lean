import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset

abbrev ErdosPurdyAreaPlane := EuclideanSpace ℝ (Fin 2)

/-- Twice the unsigned area of the triangle with vertices a, b and c. -/
noncomputable def erdosPurdyTwiceArea (a b c : ErdosPurdyAreaPlane) : ℝ :=
  |(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)|

/-- Count the three-element subsets of maximum positive area. -/
noncomputable def erdosPurdyMaximumAreaCount (P : Finset ErdosPurdyAreaPlane) : ℕ := by
  classical
  exact ((P.powersetCard 3).filter (fun T =>
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
      0 < erdosPurdyTwiceArea a b c ∧
        ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
          erdosPurdyTwiceArea x y z ≤ erdosPurdyTwiceArea a b c)).card

/-- The exact extremal maximum-area multiplicity for each finite point count. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    let bound : ℕ := if n < 3 then 0 else if n = 3 then 1 else n
    (∀ P : Finset ErdosPurdyAreaPlane, P.card = n → erdosPurdyMaximumAreaCount P ≤ bound) ∧
    (∃ P : Finset ErdosPurdyAreaPlane, P.card = n ∧ erdosPurdyMaximumAreaCount P = bound)
