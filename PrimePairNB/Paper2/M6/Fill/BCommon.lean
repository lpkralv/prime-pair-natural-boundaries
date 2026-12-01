module

public import PrimePairNB.Paper2.M4b.Rising
public import PrimePairNB.Paper2.M4b.Fill.DCommon
public import PrimePairNB.Paper2.M4b.Fill.kerS_basic
public import PrimePairNB.Paper2.M4b.Fill.hypR_kerG_WG
public import PrimePairNB.Paper2.M4b.Fill.hypR_kerG_WT
public import PrimePairNB.Paper2.M4b.Fill.E1Common
public import PrimePairNB.Paper2.M4b.Fill.hypR_kerSq
public import PrimePairNB.Paper2.M4b.Fill.hypR_kerS
public import PrimePairNB.Paper2.M1.Fill.KernelCommon
public import PrimePairNB.Paper2.M1.Fill.one_add_cpow_neg_eq_verticalIntegral'
public import PrimePairNB.Paper2.M1.Fill.verticalIntegral'_eq_add_sum_of_simplePoles
public import PrimePairNB.Paper2.M1.Fill.BCommon

/-!
# Shared helpers

* `B_exists_primitive_ball`: a function holomorphic on a ball has a primitive there (Mathlib's
  `DifferentiableOn.isExactOn_ball`).
-/

public section

noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory

namespace GoldbachBoundaries.Paper2.M6

open GoldbachBoundaries GoldbachBoundaries.Paper2

/-- A function holomorphic on a ball has a primitive on it (Morera, `DifferentiableOn.isExactOn_ball`). -/
theorem B_exists_primitive_ball {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (ball c r)) :
    ∃ Φ : ℂ → ℂ, ∀ z ∈ ball c r, HasDerivAt Φ (g z) z :=
  hg.isExactOn_ball

end GoldbachBoundaries.Paper2.M6
