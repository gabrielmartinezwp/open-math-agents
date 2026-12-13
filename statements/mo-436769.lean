import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Joint drawdown time and drawdown price for geometric Brownian motion

Source: https://mathoverflow.net/questions/436769
Credit: @gabrielmartinezwp

We give the joint subdistribution function at every finite time and price
threshold as a nested limit of finite Gaussian probabilities. This leaves
the probability of no finite hit as the missing mass. The price is the
explicit solution to the source SDE started at one, with zero drift.
-/

open Set MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal

namespace OMA.S_mo_436769
noncomputable section

def price (σ : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (σ * b t - σ ^ 2 * (t : ℝ) / 2)

/-- The drawdown equals a at t, expressed by an attained maximum on [0,t]. -/
def hit (f : ℝ≥0 → ℝ) (a : ℝ) (t : ℝ≥0) : Prop :=
  (∃ u ≤ t, f u - f t = a) ∧ ∀ u ≤ t, f u - f t ≤ a

/-- The first exact drawdown occurs by T with price at most y. -/
def joint (f : ℝ≥0 → ℝ) (T : ℝ≥0) (a y : ℝ) : Prop :=
  ∃ t ≤ T, 0 < t ∧ hit f a t ∧ (∀ s < t, ¬hit f a s) ∧ f t ≤ y

def reach (f : ℝ≥0 → ℝ) (T : ℝ≥0) (a y : ℝ) : Prop :=
  ∃ u v : ℝ≥0, u < v ∧ v ≤ T ∧ a ≤ f u - f v ∧ ∀ w < v, f w ≤ a + y

def tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def grid (d : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 := (Finset.range n).image d

/-- Candidate dates in F and monitoring dates in G. -/
def screen (f : ℝ≥0 → ℝ) (T : ℝ≥0) (a y e : ℝ) (F G : Finset ℝ≥0) : Prop :=
  ∃ u ∈ F, ∃ v ∈ F, u < v ∧ v ≤ T ∧ a - e ≤ f u - f v ∧
    ∀ w ∈ G, w < v → f w ≤ a + y + e

def extendSample (I : Finset ℝ≥0) (z : I → ℝ) (t : ℝ≥0) : ℝ :=
  if h : t ∈ I then z ⟨t, h⟩ else 0

/-- The centered Gaussian vector has covariance min(s,t) on F ∪ G.
Only coordinates in that union enter the inequalities. -/
def finiteCDF (σ : ℝ) (T : ℝ≥0) (a y e : ℝ) (F G : Finset ℝ≥0) : ℝ≥0∞ :=
  projectiveFamily (F ∪ G)
    {z | screen (price σ (extendSample (F ∪ G) z)) T a y e F G}

/-- An arbitrary enumeration with dense range, for instance of the
nonnegative rationals, gives the same joint subdistribution function. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (σ a : ℝ), 0 < σ → 0 < a → ∀ (T : ℝ≥0) (y : ℝ)
    (d : ℕ → ℝ≥0), DenseRange d →
    P {ω | joint (price σ (fun t => B t ω)) T a y} =
      ⨅ k : ℕ, ⨆ n : ℕ, ⨅ m : ℕ, finiteCDF σ T a y (tol k) (grid d n) (grid d m) := by
  sorry

end
end OMA.S_mo_436769
