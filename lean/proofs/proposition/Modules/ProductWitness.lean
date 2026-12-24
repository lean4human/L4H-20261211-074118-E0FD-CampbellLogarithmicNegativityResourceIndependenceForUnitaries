import AncillaGeometry

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

variable {dA dB a b : ℕ}

noncomputable def regroupedLeftAncillaEquiv (hdB : 0 < dB) :
    Fin (a + 1) × Bob dB b ≃ Fin (Fintype.card (Fin (a + 1) × Bob dB b) - 1 + 1) := by
  letI : Nonempty (Fin dB) := ⟨⟨0, hdB⟩⟩
  exact Fintype.equivFinOfCardEq (by have := Fintype.card_pos (α := Fin (a + 1) × Bob dB b); omega)

noncomputable def regroupedRightAncillaEquiv (hdA : 0 < dA) :
    Fin (b + 1) × Alice dA a ≃ Fin (Fintype.card (Fin (b + 1) × Alice dA a) - 1 + 1) := by
  letI : Nonempty (Fin dA) := ⟨⟨0, hdA⟩⟩
  exact Fintype.equivFinOfCardEq (by have := Fintype.card_pos (α := Fin (b + 1) × Alice dA a); omega)

theorem unitVector_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {w : A → ℂ} (hw : unitVector w) : unitVector (w ∘ e.symm) :=
  (e.symm.sum_comp (fun a => star (w a) * w a)).trans hw

theorem extendWith_transport {C D C' D' : Type} [DecidableEq C] [DecidableEq D]
    [DecidableEq C'] [DecidableEq D'] (U : Gate dA dB)
    (eC : C ≃ C') (eD : D ≃ D') :
    let eq := ((Equiv.refl (Fin dA)).prodCongr eC).prodCongr
      ((Equiv.refl (Fin dB)).prodCongr eD)
    Matrix.reindex eq eq (extendWith C D U) = extendWith C' D' U := by
  ext i j
  simp [extendWith, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem extendWith_mulVec_transport {C D C' D' : Type} [Fintype C] [Fintype D]
    [Fintype C'] [Fintype D'] [DecidableEq C] [DecidableEq D] [DecidableEq C'] [DecidableEq D']
    (U : Gate dA dB) (eC : C ≃ C') (eD : D ≃ D')
    (x : (Fin dA × C) × (Fin dB × D) → ℂ) :
    let e := ((Equiv.refl (Fin dA)).prodCongr eC).prodCongr
      ((Equiv.refl (Fin dB)).prodCongr eD)
    extendWith C' D' U *ᵥ (x ∘ e.symm) = (extendWith C D U *ᵥ x) ∘ e.symm := by
  intro e
  rw [← extendWith_transport U eC eD]
  change (extendWith C D U).submatrix e.symm e.symm *ᵥ (x ∘ e.symm) = _
  rw [Matrix.submatrix_mulVec_equiv]
  congr 2
  funext k
  change x (e.symm (e k)) = x k
  rw [e.symm_apply_apply]

/-- The transported product is a legal unassisted input in the original successor-dimension
quantifiers. Its output coefficient matrix is the reindexed first crossed image. -/
theorem firstCopy_has_physical_product {U : Gate dA dB} (hdA : 0 < dA) (hdB : 0 < dB)
    {u w : Alice dA a × Bob dB b → ℂ} (hu : unitVector u) (hw : unitVector w) :
    ∃ (a' b' : ℕ) (σ : State dA dB a' b') (f : Alice dA a × Bob dB b ≃ Alice dA a')
        (g : Alice dA a × Bob dB b ≃ Bob dB b') (y : Alice dA a' × Bob dB b' → ℂ),
      IsDensity σ ∧ IsSeparable σ ∧ output U σ = outer y y ∧
      ∀ i j, firstCopy (extendGate a b U) (outer u w) i j = y (f i, g j) := by
  classical
  let eC := regroupedLeftAncillaEquiv (a := a) (b := b) hdB
  let eD := regroupedRightAncillaEquiv (a := a) (b := b) hdA
  let fL := (Equiv.refl (Fin dA)).prodCongr eC
  let gR := (Equiv.refl (Fin dB)).prodCongr eD
  let x := productVector (leftProduct u ∘ fL.symm) (rightProduct w ∘ gR.symm)
  let y := extendGate _ _ U *ᵥ x
  have hxL : unitVector (leftProduct u ∘ fL.symm) :=
    unitVector_reindex fL (leftProduct_unit hu)
  have hxR : unitVector (rightProduct w ∘ gR.symm) :=
    unitVector_reindex gR (rightProduct_unit hw)
  refine ⟨_, _, outer x x, groupedAlice.trans fL, groupedBob.trans gR, y,
    outer_self_density x (productVector_unit hxL hxR), outer_product_separable hxL hxR,
    outer_mulVec _ _, ?_⟩
  intro i j
  rw [firstCopy_outer_geometry]
  have h := congrFun
    (extendWith_mulVec_transport U eC eD (productVector (leftProduct u) (rightProduct w)))
    (fL (groupedAlice i), gR (groupedBob j))
  change _ = (extendGate _ _ U *ᵥ x) (fL (groupedAlice i), gR (groupedBob j))
  rw [extendGate_eq_extendWith]
  -- Keep the product equivalence bundled until cancellation.
  let E := fL.prodCongr gR
  change (_ *ᵥ (productVector (leftProduct u) (rightProduct w) ∘ E.symm))
    (E (groupedAlice i, groupedBob j)) = (_ ∘ E.symm) (E (groupedAlice i, groupedBob j)) at h
  rw [Function.comp_apply, E.symm_apply_apply] at h
  exact h.symm

end CampbellUnitary
