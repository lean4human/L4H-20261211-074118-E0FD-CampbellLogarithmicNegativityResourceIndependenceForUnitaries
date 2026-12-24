import ProductWitness

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

variable {dA dB a b : ℕ}

/-- Triangle inequality and nonnegative scalar homogeneity are exactly what is needed for
the sum in the crossed argument. -/
theorem traceNorm_sum_weighted_le {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I]
    (hadd : ∀ X Y : Matrix I I ℂ, traceNorm (X + Y) ≤ traceNorm X + traceNorm Y)
    (hscale : ∀ (t : ℝ) (X : Matrix I I ℂ), 0 ≤ t →
      traceNorm ((t : ℂ) • X) = t * traceNorm X)
    (hzero : traceNorm (0 : Matrix I I ℂ) = 0)
    (f : J → Matrix I I ℂ) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (C : ℝ)
    (hC : ∀ j, traceNorm (f j) ≤ C) :
    traceNorm (∑ j, (s j : ℂ) • f j) ≤ (∑ j, s j) * C := by
  classical
  have h (t : Finset J) : traceNorm (∑ j ∈ t, (s j : ℂ) • f j) ≤ (∑ j ∈ t, s j) * C := by
    induction t using Finset.induction_on with
    | empty => simp [hzero]
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul]
      exact (hadd _ _).trans (add_le_add ((hscale (s j) (f j) (hs j)).le.trans
        (mul_le_mul_of_nonneg_left (hC j) (hs j))) ih)
  exact h Finset.univ

theorem firstCopy_weighted_sum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (V : Matrix (I × J) (I × J) ℂ) (X : K → Matrix (I × J) (I × J) ℂ)
    (s : K → ℂ) :
    firstCopy V (∑ k, s k • X k) = ∑ k, s k • firstCopy V (X k) := by
  ext i j
  simp only [firstCopy, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end CampbellUnitary
