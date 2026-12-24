import D5.S3.Quantum.Foundation.FiniteTraceDistance

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_eq_max_re_tr_U exists_svd_sqrt_eigenvalues)

/-- Independent row and column relabeling preserves the rectangular trace norm. -/
theorem E0FD.traceNorm_submatrix_equiv
    {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (X : Matrix m n ℂ) (e : p ≃ m) (f : q ≃ n) :
    traceNorm (X.submatrix e f) = traceNorm X := by
  let S := CFC.sqrt (Xᴴ * X)
  have hX : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hsq : S.submatrix f f * S.submatrix f f = (Xᴴ * X).submatrix f f := by
    rw [Matrix.submatrix_mul_equiv, show S * S = Xᴴ * X from CFC.sqrt_mul_sqrt_self _ hX]
  have hroot : CFC.sqrt ((Xᴴ * X).submatrix f f) = S.submatrix f f :=
    CFC.sqrt_unique hsq (hS.submatrix f).nonneg
  have htr : (S.submatrix f f).trace = S.trace := by
    change (∑ i : q, S (f i) (f i)) = ∑ i : n, S i i
    exact Fintype.sum_equiv f _ _ (fun _ => rfl)
  unfold traceNorm
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hroot, htr]

/-- Square adjoint invariance from the unitary trace pairing. -/
theorem E0FD.traceNorm_square_adjoint
    {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    traceNorm Xᴴ = traceNorm X := by
  have hle (Z : Matrix n n ℂ) : traceNorm Zᴴ ≤ traceNorm Z := by
    obtain ⟨U, hU⟩ := (traceNorm_eq_max_re_tr_U Zᴴ).1
    rw [← hU]
    apply (traceNorm_eq_max_re_tr_U Z).2
    refine ⟨star U, ?_⟩
    change (U.valᴴ * Z).trace.re = (U.val * Zᴴ).trace.re
    calc
      _ = (Z * U.valᴴ).trace.re := congrArg Complex.re (Matrix.trace_mul_comm _ _)
      _ = ((U.val * Zᴴ)ᴴ).trace.re := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = _ := by
        rw [Matrix.trace_conjTranspose]
        rfl
  exact le_antisymm (hle X) (by
    simpa only [Matrix.conjTranspose_conjTranspose] using hle Xᴴ)

/-- SVD in the form consumed by the crossed-cut norm bound.
The factors are unit vectors in the finite sum-of-squares normalization. -/
theorem E0FD.exists_traceNorm_dyad_sum
    {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    ∃ s : n → ℝ, ∃ u w : n → n → ℂ,
      (∀ k, 0 ≤ s k) ∧
      (∀ k, (∑ i, ‖u k i‖ ^ 2) = 1) ∧
      (∀ k, (∑ i, ‖w k i‖ ^ 2) = 1) ∧
      (∑ k, s k) = traceNorm Z ∧
      Z = ∑ k, (s k : ℂ) • (fun i j => u k i * star (w k j) : Matrix n n ℂ) := by
  let hH : (Zᴴ * Z).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self Z).isHermitian
  let s : n → ℝ := fun k => Real.sqrt (hH.eigenvalues k)
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (s i : ℂ))
  obtain ⟨V, W, hZ⟩ : ∃ V W : Matrix.unitaryGroup n ℂ, Z = V.val * D * W.valᴴ := by
    simpa only [D, s, hH] using exists_svd_sqrt_eigenvalues Z
  have hV : V.valᴴ * V.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have hW : W.valᴴ * W.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.property
  have hDH : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose]
  have hs (i : n) : 0 ≤ s i := Real.sqrt_nonneg _
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    exact fun i => Complex.nonneg_iff.mpr ⟨by simpa using hs i, by simp⟩
  have hgram : Zᴴ * Z = W.val * (D * D) * W.valᴴ := by
    calc
      _ = W.val * D * (V.valᴴ * V.val) * D * W.valᴴ := by
        rw [hZ]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, hDH]
      _ = _ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hsq : (W.val * D * W.valᴴ) * (W.val * D * W.valᴴ) = Zᴴ * Z := by
    rw [hgram]
    calc
      _ = W.val * D * (W.valᴴ * W.val) * D * W.valᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hroot : CFC.sqrt (Zᴴ * Z) = W.val * D * W.valᴴ :=
    CFC.sqrt_unique hsq (hD.mul_mul_conjTranspose_same W.val).nonneg
  have htrace : traceNorm Z = ∑ k, s k := by
    change (CFC.sqrt (Zᴴ * Z)).trace.re = _
    rw [hroot, Matrix.trace_mul_cycle, hW, Matrix.one_mul]
    simp [D, Matrix.trace]
  have hcolumn (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (k : n) :
      (∑ i, ‖U i k‖ ^ 2) = 1 := by
    have hk := congrArg (fun M : Matrix n n ℂ => M k k) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.conj_mul', Matrix.one_apply_eq] at hk
    exact_mod_cast hk
  refine ⟨s, fun k i => V.val i k, fun k i => W.val i k, hs,
    hcolumn V.val hV, hcolumn W.val hW, htrace.symm, ?_⟩
  rw [hZ]
  ext i j
  rw [Matrix.mul_apply]
  simp only [D, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hEval := Matrix.sum_apply i j Finset.univ
    (fun k : n => (s k : ℂ) • (show Matrix n n ℂ from
      fun i j => V.val i k * star (W.val j k)))
  refine Eq.trans ?_ hEval.symm
  change _ = ∑ k, (s k : ℂ) * (V.val i k * star (W.val j k))
  exact Finset.sum_congr rfl (fun k _ => by ring)
