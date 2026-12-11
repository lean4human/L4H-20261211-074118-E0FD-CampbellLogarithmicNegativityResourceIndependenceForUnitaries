import Mathlib

open Matrix
open Classical
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

def wishpool_target_prop : Prop :=
  let isDensity (I : Type) [Fintype I] (X : Matrix I I ℂ) : Prop :=
    X.PosSemidef ∧ X.trace = 1
  let isSeparable (A B : Type) [Fintype A] [Fintype B]
      (X : Matrix (A × B) (A × B) ℂ) : Prop :=
    ∃ (n : ℕ) (p : Fin n → ℝ) (left : Fin n → Matrix A A ℂ)
        (right : Fin n → Matrix B B ℂ),
      (∀ t, 0 ≤ p t) ∧
      (∑ t, p t = 1) ∧
      (∀ t, isDensity A (left t) ∧ isDensity B (right t)) ∧
      X = ∑ t, (p t : ℂ) • (left t ⊗ₖ right t)
  let logNegativity (A B : Type) [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B] (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
    let pt : Matrix (A × B) (A × B) ℂ := fun i j => X (i.1, j.2) (j.1, i.2)
    Real.logb 2 (RCLike.re (CFC.sqrt (ptᴴ * pt)).trace)
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB →
    ∀ (U : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
        let capacities (a b : ℕ) : EReal × EReal :=
          let A := Fin dA × Fin (a + 1)
          let B := Fin dB × Fin (b + 1)
          let reorder := Equiv.prodProdProdComm (Fin dA) (Fin dB) (Fin (a + 1)) (Fin (b + 1))
          let V : Matrix (A × B) (A × B) ℂ :=
            Matrix.reindex reorder reorder
              (U ⊗ₖ (1 : Matrix (Fin (a + 1) × Fin (b + 1))
                (Fin (a + 1) × Fin (b + 1)) ℂ))
          let output (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
            V * X * Vᴴ
          let assisted : EReal :=
            ⨆ (ρ : Matrix (A × B) (A × B) ℂ) (_ : isDensity (A × B) ρ),
              ((logNegativity A B (output ρ) - logNegativity A B ρ : ℝ) : EReal)
          let unassisted : EReal :=
            ⨆ (σ : Matrix (A × B) (A × B) ℂ)
                (_ : isDensity (A × B) σ ∧ isSeparable A B σ),
              (logNegativity A B (output σ) : EReal)
          (assisted, unassisted)
        (⨆ (a : ℕ) (b : ℕ), (capacities a b).1) =
          (⨆ (a : ℕ) (b : ℕ), (capacities a b).2)
