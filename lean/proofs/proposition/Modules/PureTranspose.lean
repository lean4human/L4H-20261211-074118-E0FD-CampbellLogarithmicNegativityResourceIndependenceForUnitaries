import ProductWitness

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

/-- Undoing the column swap in the transpose of a pure projector gives the coefficient
matrix tensored with its adjoint. -/
theorem partialTranspose_outer_kronecker {A B : Type} (y : A × B → ℂ) :
    partialTranspose (outer y y) =
      Matrix.reindex (Equiv.refl (A × B)) (Equiv.prodComm B A)
        ((fun a b => y (a, b)) ⊗ₖ ((fun a b => y (a, b)) : Matrix A B ℂ)ᴴ) := by
  ext ⟨iA, iB⟩ ⟨jA, jB⟩
  rfl

theorem purePartialTranspose_reindex {I A B : Type} (f : I ≃ A) (g : I ≃ B)
    (M : Matrix I I ℂ) (y : A × B → ℂ)
    (hy : ∀ i j, M i j = y (f i, g j)) :
    partialTranspose (outer y y) =
      Matrix.reindex (f.prodCongr g) (f.prodCongr g)
        (Matrix.reindex (Equiv.refl (I × I)) (Equiv.prodComm I I) (M ⊗ₖ Mᴴ)) := by
  ext ⟨iA, iB⟩ ⟨jA, jB⟩
  change y (iA, jB) * star (y (jA, iB)) =
    M (f.symm iA) (g.symm jB) * star (M (f.symm jA) (g.symm iB))
  rw [hy, hy]
  simp

end CampbellUnitary
