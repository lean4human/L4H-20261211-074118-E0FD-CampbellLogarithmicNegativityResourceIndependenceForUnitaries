import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

abbrev Alice (d a : ℕ) := Fin d × Fin (a + 1)
abbrev Bob (d b : ℕ) := Fin d × Fin (b + 1)

abbrev Gate (dA dB : ℕ) := Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
abbrev State (dA dB a b : ℕ) :=
  Matrix (Alice dA a × Bob dB b) (Alice dA a × Bob dB b) ℂ

def IsDensity {I : Type} [Fintype I] (X : Matrix I I ℂ) : Prop :=
  X.PosSemidef ∧ X.trace = 1

def IsSeparable {A B : Type} [Fintype A] [Fintype B]
    (X : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (left : Fin n → Matrix A A ℂ)
      (right : Fin n → Matrix B B ℂ),
    (∀ t, 0 ≤ p t) ∧
    (∑ t, p t = 1) ∧
    (∀ t, IsDensity (left t) ∧ IsDensity (right t)) ∧
    X = ∑ t, (p t : ℂ) • (left t ⊗ₖ right t)

def partialTranspose {A B : Type} (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

noncomputable def traceNorm {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) : ℝ :=
  RCLike.re (CFC.sqrt (Xᴴ * X)).trace

noncomputable def logarithmicNegativity {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  Real.logb 2 (traceNorm (partialTranspose X))

def extendGate {dA dB : ℕ} (a b : ℕ) (U : Gate dA dB) : State dA dB a b :=
  let reorder := Equiv.prodProdProdComm (Fin dA) (Fin dB) (Fin (a + 1)) (Fin (b + 1))
  Matrix.reindex reorder reorder
    (U ⊗ₖ (1 : Matrix (Fin (a + 1) × Fin (b + 1))
      (Fin (a + 1) × Fin (b + 1)) ℂ))

def output {dA dB a b : ℕ} (U : Gate dA dB) (X : State dA dB a b) :
    State dA dB a b :=
  extendGate a b U * X * (extendGate a b U)ᴴ

noncomputable def assisted {dA dB : ℕ} (U : Gate dA dB) : EReal :=
  ⨆ (a : ℕ) (b : ℕ) (ρ : State dA dB a b) (_h : IsDensity ρ),
    ((logarithmicNegativity (output U ρ) - logarithmicNegativity ρ : ℝ) : EReal)

noncomputable def unassisted {dA dB : ℕ} (U : Gate dA dB) : EReal :=
  ⨆ (a : ℕ) (b : ℕ) (σ : State dA dB a b) (_h : IsDensity σ ∧ IsSeparable σ),
    (logarithmicNegativity (output U σ) : EReal)

theorem partialTranspose_trace {A B : Type} [Fintype A] [Fintype B]
    (X : Matrix (A × B) (A × B) ℂ) :
    (partialTranspose X).trace = X.trace := rfl

theorem partialTranspose_separable_posSemidef {A B : Type} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (h : IsSeparable X) :
    (partialTranspose X).PosSemidef := by
  classical
  obtain ⟨n, p, left, right, hpos, _, hdensity, rfl⟩ := h
  have htranspose :
      partialTranspose (∑ t, (p t : ℂ) • (left t ⊗ₖ right t)) =
        ∑ t, p t • (left t ⊗ₖ ((right t)ᵀ)) := by
    ext ⟨iA, iB⟩ ⟨jA, jB⟩
    simp only [partialTranspose, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.kronecker_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    rfl
  rw [htranspose]
  exact Matrix.posSemidef_sum Finset.univ (fun t _ =>
    (((hdensity t).1.1).kronecker ((hdensity t).2.1).transpose).smul (hpos t))

theorem traceNorm_of_posSemidef {I : Type} [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hX : X.PosSemidef) : traceNorm X = RCLike.re X.trace := by
  rw [traceNorm, hX.isHermitian.eq, CFC.sqrt_mul_self X hX.nonneg]

theorem logarithmicNegativity_separable {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {X : Matrix (A × B) (A × B) ℂ}
    (hX : IsDensity X) (hs : IsSeparable X) : logarithmicNegativity X = 0 := by
  rw [logarithmicNegativity, traceNorm_of_posSemidef (partialTranspose_separable_posSemidef hs),
    partialTranspose_trace, hX.2, RCLike.one_re, Real.logb_one]

theorem unassisted_le_assisted {dA dB : ℕ} (U : Gate dA dB) :
    unassisted U ≤ assisted U := by
  unfold unassisted
  refine iSup_le fun a => iSup_le fun b => iSup_le fun σ => iSup_le fun hσ => ?_
  have hzero := logarithmicNegativity_separable hσ.1 hσ.2
  unfold assisted
  apply le_iSup_of_le a
  apply le_iSup_of_le b
  apply le_iSup_of_le σ
  apply le_iSup_of_le hσ.1
  rw [hzero, sub_zero]

theorem assisted_le_unassisted_of_pointwise {dA dB : ℕ} (U : Gate dA dB)
    (compare : ∀ (a b : ℕ) (ρ : State dA dB a b), IsDensity ρ →
      ∃ (a' b' : ℕ) (σ : State dA dB a' b'), IsDensity σ ∧ IsSeparable σ ∧
        logarithmicNegativity (output U ρ) - logarithmicNegativity ρ ≤
          logarithmicNegativity (output U σ)) :
    assisted U ≤ unassisted U := by
  unfold assisted
  refine iSup_le fun a => iSup_le fun b => iSup_le fun ρ => iSup_le fun hρ => ?_
  obtain ⟨a', b', σ, hσ, hsep, hle⟩ := compare a b ρ hρ
  unfold unassisted
  apply le_iSup_of_le a'
  apply le_iSup_of_le b'
  apply le_iSup_of_le σ
  apply le_iSup_of_le (show IsDensity σ ∧ IsSeparable σ from ⟨hσ, hsep⟩)
  exact EReal.coe_le_coe hle

theorem logGain_le_of_traceNorm_le_mul {input out candidate : ℝ}
    (hi : 0 < input) (ho : 0 < out) (h : out ≤ candidate * input) :
    Real.logb 2 out - Real.logb 2 input ≤ Real.logb 2 candidate := by
  rw [← Real.logb_div ho.ne' hi.ne']
  apply Real.logb_le_logb_of_le (by norm_num) (div_pos ho hi)
  exact (div_le_iff₀ hi).2 h

end CampbellUnitary
