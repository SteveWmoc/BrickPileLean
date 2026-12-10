import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Trace-class operators via nuclear representations

A trace-class operator on a Hilbert space admits an absolutely summable
sequence of rank-one operators. We take this nuclear representation as
our starting point, without requiring an infinite-dimensional singular
value decomposition.

The definitions below also make sense on inner product spaces without
assuming completeness. The intended trace-class theory is for complete
real or complex inner product spaces.

This file does not yet define the trace or trace norm, or establish
equivalence with the singular-value characterization.
-/

namespace BrickPileLean
namespace TraceClass

noncomputable section

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A nuclear representation of a bounded endomorphism as a sum of rank-one
operators, with summable products of the vector norms. The `HasSum` field
asserts convergence in the operator norm. -/
structure NuclearRepresentation (T : H →L[𝕜] H) where
  /-- Output vectors of the rank-one summands. -/
  left : ℕ → H
  /-- Vectors defining the inner product functionals of the summands. -/
  right : ℕ → H
  /-- Absolute summability of the nuclear representation. -/
  summable_norm_mul : Summable (fun n => ‖left n‖ * ‖right n‖)
  /-- The represented operator is the sum of the rank-one series. -/
  hasSum_rankOne : HasSum (fun n => InnerProductSpace.rankOne 𝕜 (left n) (right n)) T

/-- A bounded endomorphism is trace class if it admits a nuclear
representation. On a Hilbert space this is the usual nuclear
characterization of trace-class operators. -/
def IsTraceClass (T : H →L[𝕜] H) : Prop :=
  Nonempty (NuclearRepresentation T)

namespace NuclearRepresentation

/-- A nuclear representation is absolutely summable in operator norm. -/
theorem summable_norm_rankOne {T : H →L[𝕜] H} (r : NuclearRepresentation T) :
    Summable (fun n => ‖InnerProductSpace.rankOne 𝕜 (r.left n) (r.right n)‖) := by
  simpa only [InnerProductSpace.norm_rankOne] using r.summable_norm_mul

/-- The infinite rank-one sum of a nuclear representation is its operator. -/
theorem tsum_rankOne {T : H →L[𝕜] H} (r : NuclearRepresentation T) :
    (∑' n, InnerProductSpace.rankOne 𝕜 (r.left n) (r.right n)) = T :=
  r.hasSum_rankOne.tsum_eq

/-- A nuclear representation witnesses trace-class membership. -/
theorem isTraceClass {T : H →L[𝕜] H} (r : NuclearRepresentation T) :
    IsTraceClass T :=
  ⟨r⟩

/-- A single rank-one operator has a nuclear representation supported at zero. -/
def rankOne (x y : H) :
    NuclearRepresentation (InnerProductSpace.rankOne 𝕜 x y) where
  left := fun n => if n = 0 then x else 0
  right := fun _ => y
  summable_norm_mul := by
    have h : (fun n : ℕ => ‖(if n = 0 then x else 0)‖ * ‖y‖) =
        (fun n : ℕ => if n = 0 then ‖x‖ * ‖y‖ else 0) := by
      funext n
      by_cases hn : n = 0 <;> simp [hn]
    rw [h]
    exact (hasSum_ite_eq (0 : ℕ) (‖x‖ * ‖y‖)).summable
  hasSum_rankOne := by
    have h : (fun n : ℕ => InnerProductSpace.rankOne 𝕜 (if n = 0 then x else 0) y) =
        (fun n : ℕ => if n = 0 then InnerProductSpace.rankOne 𝕜 x y else 0) := by
      funext n
      by_cases hn : n = 0 <;> simp [hn]
    rw [h]
    exact hasSum_ite_eq (0 : ℕ) (InnerProductSpace.rankOne 𝕜 x y)

end NuclearRepresentation

/-- Every rank-one endomorphism is trace class. -/
theorem isTraceClass_rankOne (x y : H) :
    IsTraceClass (InnerProductSpace.rankOne 𝕜 x y) :=
  (NuclearRepresentation.rankOne (𝕜 := 𝕜) x y).isTraceClass

/-- The zero endomorphism is trace class. -/
@[simp] theorem isTraceClass_zero : IsTraceClass (0 : H →L[𝕜] H) := by
  simpa using (isTraceClass_rankOne (𝕜 := 𝕜) (0 : H) (0 : H))

end

end TraceClass
end BrickPileLean
