import Mathlib.Analysis.RCLike.Lemmas
import BrickPileLean.TraceClass.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Norm bounds and compactness of trace-class operators

The bounds use the chosen nuclear representation. Compactness follows
by passing to the operator-norm limit of its finite partial sums.
-/

namespace BrickPileLean.TraceClass

open InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {T : H →L[𝕜] H}

/-- A rank-one operator factors through the locally compact scalar field. -/
theorem isCompactOperator_rankOne (x y : H) :
    IsCompactOperator (InnerProductSpace.rankOne 𝕜 x y) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton 𝕜 x)).comp_clm (innerSL 𝕜 y)

namespace NuclearRepresentation

/-- Each finite partial sum is bounded by the corresponding sum of norm products. -/
theorem norm_sum_rankOne_le (r : NuclearRepresentation T) (s : Finset ℕ) :
    ‖∑ n ∈ s, InnerProductSpace.rankOne 𝕜 (r.left n) (r.right n)‖ ≤
      ∑ n ∈ s, ‖r.left n‖ * ‖r.right n‖ := by
  apply norm_sum_le_of_le
  intro n _
  simp only [InnerProductSpace.norm_rankOne, le_refl]

/-- The cost of any nuclear representation bounds the operator norm. -/
theorem norm_le (r : NuclearRepresentation T) :
    ‖T‖ ≤ ∑' n, ‖r.left n‖ * ‖r.right n‖ := by
  apply r.hasSum_rankOne.norm_le_of_bounded r.summable_norm_mul.hasSum
  intro n
  simp only [InnerProductSpace.norm_rankOne, le_refl]

/-- Every finite partial sum is compact. -/
theorem isCompactOperator_sum_rankOne (r : NuclearRepresentation T) (s : Finset ℕ) :
    IsCompactOperator (show H →L[𝕜] H from
      ∑ n ∈ s, InnerProductSpace.rankOne 𝕜 (r.left n) (r.right n)) := by
  exact (compactOperator (RingHom.id 𝕜) H H).sum_mem
    (fun n _ => isCompactOperator_rankOne (𝕜 := 𝕜) (r.left n) (r.right n))

/-- On a Hilbert space a nuclear representation gives a compact operator. -/
theorem isCompactOperator [CompleteSpace H] (r : NuclearRepresentation T) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto r.hasSum_rankOne
    (Filter.Eventually.of_forall r.isCompactOperator_sum_rankOne)

end NuclearRepresentation

/-- Every trace-class operator on a Hilbert space is compact. -/
theorem IsTraceClass.isCompactOperator [CompleteSpace H] (h : IsTraceClass T) :
    IsCompactOperator T := by
  obtain ⟨r⟩ := h
  exact r.isCompactOperator

end BrickPileLean.TraceClass
