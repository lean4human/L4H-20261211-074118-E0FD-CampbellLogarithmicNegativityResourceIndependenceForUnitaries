import CrossedAction

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

noncomputable def outer {I : Type} (x y : I → ℂ) : Matrix I I ℂ :=
  fun i j => x i * star (y j)

def unitVector {I : Type} [Fintype I] (x : I → ℂ) : Prop :=
  ∑ i, star (x i) * x i = 1

theorem outer_self_density {I : Type} [Fintype I] (x : I → ℂ) (hx : unitVector x) :
    IsDensity (outer x x) := by
  let column : Matrix I Unit ℂ := fun i _ => x i
  have hcolumn : column * columnᴴ = outer x x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [column, outer]
  refine ⟨hcolumn ▸ Matrix.posSemidef_self_mul_conjTranspose column, ?_⟩
  simpa only [unitVector, Matrix.trace, Matrix.diag, outer, mul_comm] using hx

noncomputable def productVector {A B : Type} (x : A → ℂ) (y : B → ℂ) : A × B → ℂ :=
  fun i => x i.1 * y i.2

theorem productVector_unit {A B : Type} [Fintype A] [Fintype B]
    {x : A → ℂ} {y : B → ℂ} (hx : unitVector x) (hy : unitVector y) :
    unitVector (productVector x y) := by
  change ∑ (i : A × B), star (x i.1 * y i.2) * (x i.1 * y i.2) = 1
  simp_rw [star_mul, Fintype.sum_prod_type]
  calc
    _ = (∑ i, star (x i) * x i) * (∑ j, star (y j) * y j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 := by rw [hx, hy, one_mul]

theorem outer_product_separable {A B : Type} [Fintype A] [Fintype B]
    {x : A → ℂ} {y : B → ℂ} (hx : unitVector x) (hy : unitVector y) :
    IsSeparable (outer (productVector x y) (productVector x y)) := by
  refine ⟨1, fun _ => 1, fun _ => outer x x, fun _ => outer y y,
    fun _ => zero_le_one, by simp, fun _ => ⟨outer_self_density x hx, outer_self_density y hy⟩, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, outer, productVector,
    Matrix.kronecker_apply, star_mul]
  ring

theorem outer_mulVec {I : Type} [Fintype I] (V : Matrix I I ℂ) (x : I → ℂ) :
    V * outer x x * Vᴴ = outer (V *ᵥ x) (V *ᵥ x) := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem unitVector_star_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {w : A → ℂ} (hw : unitVector w) : unitVector (fun b => star (w (e.symm b))) := by
  unfold unitVector at hw ⊢
  simpa only [star_star, mul_comm] using
    (e.symm.sum_comp (fun a => star (w a) * w a)).trans hw

end CampbellUnitary
