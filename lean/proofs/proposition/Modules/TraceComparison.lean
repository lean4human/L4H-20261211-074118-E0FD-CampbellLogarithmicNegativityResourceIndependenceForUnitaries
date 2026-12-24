import FiniteMaximum
import PureTranspose
import E0FDTraceNorm
import D5.S3.Quantum.Foundation.TraceNormTensorProduct

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open D5.S3.Quantum.Classicalization.XuImaiGuhneSimultaneousUnboundedness.Toolkit
  (traceNorm_kronecker)

namespace CampbellUnitary


theorem traceNorm_add_le {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y :=
  D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_add_le X Y

theorem traceNorm_nonneg {I : Type} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) :
    0 ≤ traceNorm X :=
  D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_nonneg X

theorem traceNorm_adjoint {I : Type} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) :
    traceNorm Xᴴ = traceNorm X :=
  E0FD.traceNorm_square_adjoint X

theorem traceNorm_smul {I : Type} [Fintype I] [DecidableEq I]
    (t : ℝ) (X : Matrix I I ℂ) (ht : 0 ≤ t) :
    traceNorm ((t : ℂ) • X) = t * traceNorm X := by
  change D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm ((t : ℂ) • X) = t * D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm X
  have htr (U : Matrix.unitaryGroup I ℂ) :
      ((U.val * ((t : ℂ) • X)).trace).re = t * ((U.val * X).trace).re := by
    simp [Matrix.trace_smul]
  have hdual := D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_eq_max_re_tr_U (n := I)
  apply le_antisymm
  · obtain ⟨U, hU⟩ := (hdual ((t : ℂ) • X)).1
    have h := (hdual X).2 ⟨U, rfl⟩
    rw [← hU, htr]
    exact mul_le_mul_of_nonneg_left h ht
  · obtain ⟨U, hU⟩ := (hdual X).1
    have h := (hdual ((t : ℂ) • X)).2 ⟨U, rfl⟩
    rwa [htr, hU] at h

theorem traceNorm_zero {I : Type} [Fintype I] [DecidableEq I] :
    traceNorm (0 : Matrix I I ℂ) = 0 := by
  rw [traceNorm_of_posSemidef Matrix.PosSemidef.zero]
  simp

theorem one_le_traceNorm_of_trace_one {I : Type} [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hx : X.trace = 1) : 1 ≤ traceNorm X := by
  change 1 ≤ D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm X
  have h := (D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_eq_max_re_tr_U X).2
    (show (1 * X).trace.re ∈ {x : ℝ | ∃ U : Matrix.unitaryGroup I ℂ,
      Complex.re ((U.val * X).trace) = x} from ⟨1, rfl⟩)
  simpa only [one_mul, hx, Complex.one_re] using h

theorem unitVector_of_normSq {I : Type} [Fintype I] {x : I → ℂ}
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) : unitVector x := by
  unfold unitVector
  simpa only [RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using
    (congrArg (fun t : ℝ => (t : ℂ)) hx)

theorem traceNorm_purePartialTranspose {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (f : I ≃ A) (g : I ≃ B) (M : Matrix I I ℂ) (y : A × B → ℂ)
    (hy : ∀ i j, M i j = y (f i, g j)) :
    traceNorm (partialTranspose (outer y y)) = traceNorm M ^ 2 := by
  rw [purePartialTranspose_reindex f g M y hy]
  change D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm (((M ⊗ₖ Mᴴ).submatrix (Equiv.refl (I × I)) (Equiv.prodComm I I)).submatrix
    (f.prodCongr g).symm (f.prodCongr g).symm) = D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm M ^ 2
  rw [E0FD.traceNorm_submatrix_equiv, E0FD.traceNorm_submatrix_equiv, traceNorm_kronecker,
    E0FD.traceNorm_square_adjoint, pow_two]

end CampbellUnitary
