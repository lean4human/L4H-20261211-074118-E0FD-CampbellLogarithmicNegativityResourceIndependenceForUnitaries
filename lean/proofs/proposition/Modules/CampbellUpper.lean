import TraceComparison

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

namespace CampbellUnitary

variable {dA dB a b : ℕ}

theorem singleCopy_upper {U : Gate dA dB} (hdA : 0 < dA) (hdB : 0 < dB)
    (Z : State dA dB a b) :
    ∃ (a' b' : ℕ) (σ : State dA dB a' b') (C : ℝ),
      IsDensity σ ∧ IsSeparable σ ∧ 0 ≤ C ∧
      traceNorm (partialTranspose (output U σ)) = C ^ 2 ∧
      traceNorm (firstCopy (extendGate a b U) Z) ≤ traceNorm Z * C := by
  classical
  let : Nonempty (Fin dA) := ⟨⟨0, hdA⟩⟩
  let : Nonempty (Fin dB) := ⟨⟨0, hdB⟩⟩
  obtain ⟨s, u, w, hs, hu, hw, hsum, hZ⟩ := E0FD.exists_traceNorm_dyad_sum Z
  let F := firstCopy (extendGate a b U)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => traceNorm (F (outer (u k) (w k)))) Finset.univ_nonempty
  obtain ⟨a', b', σ, f, g, y, hdensity, hsep, hout, hy⟩ :=
    firstCopy_has_physical_product (U := U) hdA hdB
      (unitVector_of_normSq (hu k)) (unitVector_of_normSq (hw k))
  let C := traceNorm (F (outer (u k) (w k)))
  refine ⟨a', b', σ, C, hdensity, hsep, traceNorm_nonneg _, ?_, ?_⟩
  · rw [hout]
    exact traceNorm_purePartialTranspose f g _ y hy
  · change traceNorm (F Z) ≤ traceNorm Z * C
    have hF : F Z = ∑ i, (s i : ℂ) • F (outer (u i) (w i)) := by
      change firstCopy _ Z = _
      change Z = ∑ k, (s k : ℂ) • outer (u k) (w k) at hZ
      exact (congrArg F hZ).trans (firstCopy_weighted_sum _ _ _)
    rw [hF]
    have hsum' : (∑ i, s i) = traceNorm Z := hsum
    rw [← hsum']
    exact traceNorm_sum_weighted_le traceNorm_add_le traceNorm_smul traceNorm_zero
      (fun i => F (outer (u i) (w i))) s hs C (fun j => hk j (Finset.mem_univ j))

theorem outputTrace_one {U : Gate dA dB} (hU : Uᴴ * U = 1)
    {ρ : State dA dB a b} (hρ : IsDensity ρ) :
    (output U ρ).trace = 1 := by
  classical
  let e := Equiv.prodProdProdComm (Fin dA) (Fin dB) (Fin (a + 1)) (Fin (b + 1))
  have hV : (extendGate a b U)ᴴ * extendGate a b U = 1 := by
    unfold extendGate
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU, Matrix.one_mul, Matrix.one_kronecker_one]
    simp
  unfold output
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

theorem doubledCopy_upper {U : Gate dA dB} (hdA : 0 < dA) (hdB : 0 < dB)
    (ρ : State dA dB a b) :
    ∃ (a' b' : ℕ) (σ : State dA dB a' b'), IsDensity σ ∧ IsSeparable σ ∧
      traceNorm (partialTranspose (output U ρ)) ≤
        traceNorm (partialTranspose (output U σ)) * traceNorm (partialTranspose ρ) := by
  let Z := partialTranspose ρ
  let F := firstCopy (extendGate a b U)
  obtain ⟨a₁, b₁, σ₁, C₁, hd₁, hs₁, hc₁, hm₁, h₁⟩ := singleCopy_upper hdA hdB Z
  obtain ⟨a₂, b₂, σ₂, C₂, hd₂, hs₂, hc₂, hm₂, h₂⟩ := singleCopy_upper hdA hdB (F Z)ᴴ
  have hbound : traceNorm (partialTranspose (output U ρ)) ≤ traceNorm Z * C₁ * C₂ := by
    unfold output
    rw [partialTranspose_mul_action, traceNorm_adjoint]
    change traceNorm (F (F Z)ᴴ) ≤ _
    exact h₂.trans (mul_le_mul_of_nonneg_right (by rwa [traceNorm_adjoint]) hc₂)
  have hZ := traceNorm_nonneg Z
  rcases le_total C₁ C₂ with h | h
  · refine ⟨a₂, b₂, σ₂, hd₂, hs₂, hbound.trans ?_⟩
    rw [hm₂, pow_two]
    calc
      traceNorm Z * C₁ * C₂ ≤ traceNorm Z * C₂ * C₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hZ) hc₂
      _ = C₂ * C₂ * traceNorm Z := by ring
  · refine ⟨a₁, b₁, σ₁, hd₁, hs₁, hbound.trans ?_⟩
    rw [hm₁, pow_two]
    calc
      traceNorm Z * C₁ * C₂ ≤ traceNorm Z * C₁ * C₁ :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hZ hc₁)
      _ = C₁ * C₁ * traceNorm Z := by ring

theorem assisted_le_unassisted {U : Gate dA dB} (hdA : 0 < dA) (hdB : 0 < dB)
    (hU : Uᴴ * U = 1) : assisted U ≤ unassisted U := by
  apply assisted_le_unassisted_of_pointwise
  intro a' b' ρ hρ
  obtain ⟨a'', b'', σ, hd, hs, h⟩ := doubledCopy_upper (U := U) hdA hdB ρ
  have hi : 0 < traceNorm (partialTranspose ρ) :=
    zero_lt_one.trans_le (one_le_traceNorm_of_trace_one (by rw [partialTranspose_trace, hρ.2]))
  have ho : 0 < traceNorm (partialTranspose (output U ρ)) :=
    zero_lt_one.trans_le
      (one_le_traceNorm_of_trace_one (by rw [partialTranspose_trace, outputTrace_one hU hρ]))
  exact ⟨a'', b'', σ, hd, hs, logGain_le_of_traceNorm_le_mul hi ho h⟩

end CampbellUnitary
