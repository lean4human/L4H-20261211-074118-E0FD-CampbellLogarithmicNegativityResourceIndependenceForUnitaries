import TargetBridge

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

/-- The gate on the first crossed copy, in the matrix indices of partial transpose. -/
noncomputable def firstCopy {A B : Type} [Fintype A] [Fintype B]
    (V Z : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => ∑ k : A × B, V (i.1, j.2) k * Z (k.1, i.2) (j.1, k.2)

theorem partialTranspose_involutive {A B : Type} :
    Function.Involutive
      (partialTranspose (A := A) (B := B)) := fun _ => rfl

theorem partialTranspose_mul_action {A B : Type} [Fintype A] [Fintype B]
    (V X : Matrix (A × B) (A × B) ℂ) :
    partialTranspose (V * X * Vᴴ) =
      (firstCopy V (firstCopy V (partialTranspose X))ᴴ)ᴴ := by
  ext i j
  simp only [partialTranspose, firstCopy, Matrix.conjTranspose_apply, Matrix.mul_apply,
    star_sum, star_mul, star_star, Finset.sum_mul]

/-- Reading crossed rows as `A × B` and crossed columns as `B × A`. -/
def crossedCoefficient {A B : Type} (Z : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (B × A) ℂ :=
  Matrix.reindex (Equiv.refl _) (Equiv.prodComm A B) Z

theorem crossedCoefficient_firstCopy {A B : Type} [Fintype A] [Fintype B]
    (V Z : Matrix (A × B) (A × B) ℂ) (i : A × B) (j : B × A) :
    crossedCoefficient (firstCopy V Z) i j =
      ∑ k : A × B, V (i.1, j.1) k *
        crossedCoefficient Z (k.1, i.2) (k.2, j.2) := rfl

end CampbellUnitary
