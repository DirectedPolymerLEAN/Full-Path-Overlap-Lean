module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic

open scoped BigOperators Classical ENNReal
open Filter
namespace LeanPractice.PathOverlap
public section

@[expose] noncomputable def renewalCountLaplaceTransform
    (K : PMF ℕ+) (a : ℝ) (N : ℕ) : ℝ :=
  letI : MeasurableSpace ℕ+ := ⊤
  ∫ r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+,
    Real.exp (-a *
      ((Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
          j.val ≤ k.val), (r j : ℕ)) ≤ N)).card : ℝ))
    ∂MeasureTheory.Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) N) => K.toMeasure)
end
end LeanPractice.PathOverlap
