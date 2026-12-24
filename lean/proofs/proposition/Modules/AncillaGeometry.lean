import ProductGeometry

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

variable {dA dB : ℕ}

def extendWith (C D : Type) [DecidableEq C] [DecidableEq D] (U : Gate dA dB) :
    Matrix ((Fin dA × C) × (Fin dB × D)) ((Fin dA × C) × (Fin dB × D)) ℂ :=
  fun i j =>
    if i.1.2 = j.1.2 ∧ i.2.2 = j.2.2 then U (i.1.1, i.2.1) (j.1.1, j.2.1) else 0

theorem extendGate_eq_extendWith (a b : ℕ) (U : Gate dA dB) :
    extendGate a b U = extendWith (Fin (a + 1)) (Fin (b + 1)) U := by
  classical
  ext i j
  simp only [extendGate, extendWith, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq]
  split <;> simp_all

theorem extendWith_mulVec {C D : Type} [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (U : Gate dA dB)
    (x : (Fin dA × C) × (Fin dB × D) → ℂ) (i : (Fin dA × C) × (Fin dB × D)) :
    (extendWith C D U *ᵥ x) i =
      ∑ k : Fin dA × Fin dB, U (i.1.1, i.2.1) k * x ((k.1, i.1.2), (k.2, i.2.2)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, extendWith]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single i.1.2]
  · apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single i.2.2]
    · simp
    · intro r _ h
      simp [Ne.symm h]
    · simp
  · intro l _ h
    simp [Ne.symm h]
  · simp

theorem firstCopy_apply_target {a b : ℕ} (U : Gate dA dB)
    (Z : State dA dB a b) (i j : Alice dA a × Bob dB b) :
    firstCopy (extendGate a b U) Z i j =
      ∑ k : Fin dA × Fin dB, U (i.1.1, j.2.1) k *
        Z ((k.1, i.1.2), i.2) (j.1, (k.2, j.2.2)) := by
  let x : Alice dA a × Bob dB b → ℂ := fun k => Z (k.1, i.2) (j.1, k.2)
  change (extendGate a b U *ᵥ x) (i.1, j.2) = _
  rw [extendGate_eq_extendWith, extendWith_mulVec]

noncomputable def leftProduct {a b : ℕ} (u : Alice dA a × Bob dB b → ℂ) :
    Fin dA × (Fin (a + 1) × Bob dB b) → ℂ :=
  fun i => u ((i.1, i.2.1), i.2.2)

noncomputable def rightProduct {a b : ℕ} (w : Alice dA a × Bob dB b → ℂ) :
    Fin dB × (Fin (b + 1) × Alice dA a) → ℂ :=
  fun j => star (w (j.2.2, (j.1, j.2.1)))

theorem leftProduct_unit {a b : ℕ} {u : Alice dA a × Bob dB b → ℂ}
    (hu : unitVector u) : unitVector (leftProduct u) := by
  unfold unitVector at hu ⊢
  exact ((Equiv.prodAssoc (Fin dA) (Fin (a + 1)) (Bob dB b)).symm.sum_comp
    (fun i => star (u i) * u i)).trans hu

theorem rightProduct_unit {a b : ℕ} {w : Alice dA a × Bob dB b → ℂ}
    (hw : unitVector w) : unitVector (rightProduct w) :=
  unitVector_star_reindex ((Equiv.prodComm (Alice dA a) (Bob dB b)).trans
    (Equiv.prodAssoc (Fin dB) (Fin (b + 1)) (Alice dA a))) hw

def groupedAlice {a b : ℕ} :
    Alice dA a × Bob dB b ≃ Fin dA × (Fin (a + 1) × Bob dB b) :=
  Equiv.prodAssoc _ _ _

def groupedBob {a b : ℕ} :
    Alice dA a × Bob dB b ≃ Fin dB × (Fin (b + 1) × Alice dA a) :=
  (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)

noncomputable def regroupedOutput {a b : ℕ} (U : Gate dA dB)
    (u w : Alice dA a × Bob dB b → ℂ) :
    (Fin dA × (Fin (a + 1) × Bob dB b)) ×
        (Fin dB × (Fin (b + 1) × Alice dA a)) → ℂ :=
  extendWith (Fin (a + 1) × Bob dB b) (Fin (b + 1) × Alice dA a) U *ᵥ
    productVector (leftProduct u) (rightProduct w)

theorem firstCopy_outer_geometry {a b : ℕ} (U : Gate dA dB)
    (u w : Alice dA a × Bob dB b → ℂ) (i j : Alice dA a × Bob dB b) :
    firstCopy (extendGate a b U) (outer u w) i j =
      regroupedOutput U u w (groupedAlice i, groupedBob j) := by
  rw [firstCopy_apply_target]
  unfold regroupedOutput
  rw [extendWith_mulVec]
  rfl

end CampbellUnitary
