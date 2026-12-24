-- trureturing-ref: 89f4dfe5c5103f173d33075f8c95db2f96fb7a3f
import Target
import CampbellUpper

/-!
Campbell's unitary conjecture (arXiv:1007.1445v2, §VII). The mathematical
proof is due to Brambilla and Perinotti (arXiv:2612.17726v1, Theorem 2).
The two crossed copies use finite-square-SVD product witnesses here.
-/

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ (dA dB : ℕ), 0 < dA → 0 < dB →
      ∀ U : CampbellUnitary.Gate dA dB, U.conjTranspose * U = 1 →
        U * U.conjTranspose = 1 →
        CampbellUnitary.assisted U = CampbellUnitary.unassisted U
  intro dA dB hdA hdB U hU _
  exact le_antisymm (CampbellUnitary.assisted_le_unassisted hdA hdB hU)
    (CampbellUnitary.unassisted_le_assisted U)
