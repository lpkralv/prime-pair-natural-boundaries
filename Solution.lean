module

public import Mathlib

public import PrimePairNB

public section

noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory

/-!
# Proofs of the prime-pair statements

The definitions come from the library. Each theorem applies the library's
corresponding result with the same signature as in Challenge.
-/

namespace PrimePairNBPalomar

open GoldbachBoundaries GoldbachBoundaries.Paper2 GoldbachBoundaries.HInf

/-- Theorem 1.1, continuation and pole accumulation for T.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). There is a single-valued meromorphic F
on Re s > 1 equal to T pointwise on Re s > 2. Every meromorphic F on Re s > 1 agreeing
codiscretely with T on Re s > 2 has infinitely many poles in Re s > 1 in every disc
of radius ε > 0 centred at 1 + iy, y real. For each such F, each real y and each r > 0,
no function meromorphic on the disc of radius r about 1 + iy agrees with F codiscretely
on the intersection of that disc with Re s > 1. -/
theorem thm_boundary (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F T (halfPlane 2)) ∧
    ∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] T →
      (∀ y ε : ℝ, 0 < ε →
        {s | s ∈ ball (1 + (y : ℂ) * I) ε ∧ s ∈ HH ∧ meromorphicOrderAt F s < 0}.Infinite) ∧
      IsNaturalBoundary F HH lineOne := by
  exact @GoldbachBoundaries.Paper2.thm_boundary hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6

/-- Theorem 1.2, admissible-germ obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). For an admissible germ of G at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 1 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmG g s₁) (y r : ℝ) (hr : 0 < r) (hs₁ : s₁ ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g s₁ (ball (1 + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.boundary_G hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 g s₁ hg y r hr hs₁

/-- Theorem 1.2, admissible-germ obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). For an admissible germ of S at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 0 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmS g s₁) (y r : ℝ) (hr : 0 < r) (hs₁ : s₁ ∈ ball ((y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g s₁ (ball ((y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.boundary_S hH hZ1 hZ2 hZ3 hZ4 hZ5 g s₁ hg y r hr hs₁

/-- Theorem 1.2, joint admissible-germ obstruction.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Given an admissible germ of G at s₁
inside a disc of radius r > 0 centred at 1 + iy, y real, no meromorphic function
on that disc extends it. The same holds for an admissible germ of S at s₁ inside
the disc centred at iy. The conjunction carries the inputs for G in both clauses. -/
theorem boundary_GS (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    (∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmG g s₁ → ∀ y r : ℝ, 0 < r → s₁ ∈ ball (1 + (y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball (1 + (y : ℂ) * I) r)) ∧
    (∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmS g s₁ → ∀ y r : ℝ, 0 < r → s₁ ∈ ball ((y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball ((y : ℂ) * I) r)) := by
  exact @GoldbachBoundaries.HInf.boundary_GS hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6

/-- Formalization support for the definition of admissibility for G before Theorem 1.2.
With no hypotheses, G itself represents an admissible germ at 3. -/
theorem exists_admG : AdmG G 3 := by
  exact @GoldbachBoundaries.HInf.exists_admG

/-- Formalization support for the definition of admissibility for S before Theorem 1.2.
With no hypotheses, S itself represents an admissible germ at 2. -/
theorem exists_admS : AdmS Sser 2 := by
  exact @GoldbachBoundaries.HInf.exists_admS

/-- Admissible-germ existence for S, from the discussion following Theorem 1.2 and in §8.
Assume H∞ and (Z1), (Z2), (Z3). A point s₁ carries an admissible
germ of S exactly when Re s₁ > 0 and s₁ lies outside 𝒞_S. -/
theorem exists_admS_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) {s₁ : ℂ} :
    (∃ g : ℂ → ℂ, AdmS g s₁) ↔ s₁ ∈ halfPlane 0 \ catS := by
  exact @GoldbachBoundaries.HInf.exists_admS_iff hH hZ1 hZ2 hZ3 s₁

/-- Near-line admissible-germ existence for S, from the discussion following Theorem 1.2 and in §8.
Assume H∞ and (Z1), (Z2), (Z3). For every real y and r > 0, the disc of radius r
about 0 + iy contains a point carrying an admissible germ of S. -/
theorem exists_admS_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ), s₁ ∈ ball ((y : ℂ) * I) r ∧ AdmS g s₁ := by
  exact @GoldbachBoundaries.HInf.exists_admS_near hH hZ1 hZ2 hZ3

/-- Theorem 7.4(a), concrete G path-existence clause.
Assume (Z1), (Z2), (Z3), (Z6). The series G continues analytically along every
continuous path starting in Re s > 2 that stays in Re s > max(1, 2B∞) and avoids Π.
The usual H∞ region is obtained when B∞ = 1/2. -/
theorem continuesAlong_G (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (hγ : ∀ t, γ t ∈ VInf ⊤ \ Pinch) (h0 : 2 < (γ 0).re) : ContinuesAlong G γ := by
  exact @GoldbachBoundaries.HInf.continuesAlong_G hZ1 hZ2 hZ3 hZ6 γ hγ h0

/-- Theorem 1.3(a), path continuation for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). The series G₂ continues analytically
along every continuous path starting in Re s > 1 that stays in Re s > 1/2 and avoids 𝒞₂. -/
theorem continuesAlong_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ∈ Aff.twoL.HL \ catSq)
    (h0 : 1 < (γ 0).re) : ContinuesAlong SqSer γ := by
  exact @GoldbachBoundaries.HInf.continuesAlong_Sq hH hZ1 hZ2 hZ3 hZ6 γ hγ h0

/-- Theorem 1.3(a), path continuation for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). The series G_log continues analytically
along every continuous path starting in Re s > 2 that stays in Re s > 1 and avoids 𝒞_G. -/
theorem continuesAlong_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)}
    (hγ : ∀ t, γ t ∈ Aff.idL.HL \ catalogueL Aff.idL)
    (h0 : 2 < (γ 0).re) : ContinuesAlong MixSer γ := by
  exact @GoldbachBoundaries.HInf.continuesAlong_mix hH hZ1 hZ2 hZ3 hZ6 γ hγ h0

/-- Theorem 1.3(a), admissible-germ existence for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). A point s₁ carries an admissible
germ of G₂ exactly when Re s₁ > 1/2 and s₁ lies outside 𝒞₂. -/
theorem exists_admSq_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {s₁ : ℂ} : (∃ g : ℂ → ℂ, AdmSq g s₁) ↔ s₁ ∈ Aff.twoL.HL \ catSq := by
  exact @GoldbachBoundaries.HInf.exists_admSq_iff hH hZ1 hZ2 hZ3 hZ6 s₁

/-- Theorem 1.3(a), admissible-germ existence for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). A point s₁ carries an admissible
germ of G_log exactly when Re s₁ > 1 and s₁ lies outside 𝒞_G. -/
theorem exists_admMix_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {s₁ : ℂ} : (∃ g : ℂ → ℂ, AdmMix g s₁) ↔
      s₁ ∈ Aff.idL.HL \ catalogueL Aff.idL := by
  exact @GoldbachBoundaries.HInf.exists_admMix_iff hH hZ1 hZ2 hZ3 hZ6 s₁

/-- Theorem 1.3, discussion following the theorem, near-line existence for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). For every real y and r > 0, the disc of radius r
about 1/2 + iy contains a point carrying an admissible germ of G₂. -/
theorem exists_admSq_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ),
      s₁ ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r ∧ AdmSq g s₁ := by
  exact @GoldbachBoundaries.HInf.exists_admSq_near hH hZ1 hZ2 hZ3 hZ6

/-- Theorem 1.3, discussion following the theorem, near-line existence for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). For every real y and r > 0, the disc of radius r
about 1 + iy contains a point carrying an admissible germ of G_log. -/
theorem exists_admMix_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ),
      s₁ ∈ ball (1 + (y : ℂ) * I) r ∧ AdmMix g s₁ := by
  exact @GoldbachBoundaries.HInf.exists_admMix_near hH hZ1 hZ2 hZ3 hZ6

/-- Theorem 1.3(b), admissible-germ obstruction for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). For an admissible germ of G₂ at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 1/2 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    ∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmSq g s₁ → ∀ y r : ℝ, 0 < r →
      s₁ ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball ((1/2 : ℂ) + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.boundary_Sq hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6

/-- Theorem 1.3(b), admissible-germ obstruction for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). For an admissible germ of G_log at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 1 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    ∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmMix g s₁ →
      ∀ y r : ℝ, 0 < r →
        s₁ ∈ ball (1 + (y : ℂ) * I) r →
        ¬ GermExtendsMeromorphically g s₁
          (ball (1 + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.boundary_mix hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6

/-- Theorem 1.3(c), endpoint admissibility for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 1
and has terminal G₂ germ g at an endpoint outside 𝒞₂, then g is admissible. -/
theorem every_path_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm SqSer γ g)
    (h1 : γ 1 ∉ catSq) : AdmSq g (γ 1) := by
  exact @GoldbachBoundaries.HInf.every_path_Sq hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg h1

/-- Theorem 1.3(c), endpoint admissibility for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G_log germ g at an endpoint outside 𝒞_G, then g is admissible. -/
theorem every_path_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm MixSer γ g)
    (h1 : γ 1 ∉ catalogueL Aff.idL) : AdmMix g (γ 1) := by
  exact @GoldbachBoundaries.HInf.every_path_mix hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg h1

/-- Remark closing the proof of Theorem 1.3(c), terminal-germ obstruction for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 1
and have terminal G₂ germ g. If its endpoint lies in the disc of radius r > 0 about
1/2 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞₂. -/
theorem no_extension_any_path_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm SqSer γ g)
    (y r : ℝ) (hr : 0 < r) (h1 : γ 1 ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball ((1/2 : ℂ) + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.no_extension_any_path_Sq hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg y r hr h1

/-- Remark closing the proof of Theorem 1.3(c), terminal-germ obstruction for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 2
and have terminal G_log germ g. If its endpoint lies in the disc of radius r > 0 about
1 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_G. -/
theorem no_extension_any_path_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm MixSer γ g)
    (y r : ℝ) (hr : 0 < r) (h1 : γ 1 ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball (1 + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.no_extension_any_path_mix hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg y r hr h1

/-- Theorem 8.2(a), path confinement for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). A continuous path starting in Re s > 2
along which G continues analytically stays in Re s > 1 at every parameter t ∈ [0,1]. -/
theorem every_path_stays_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) (hc : ContinuesAlong G γ) (t : unitInterval) : 1 < (γ t).re := by
  exact @GoldbachBoundaries.HInf.every_path_stays_G hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 hc t

/-- Theorem 8.2(a), path confinement for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). A continuous path starting in Re s > 1
along which S continues analytically stays in Re s > 0 at every parameter t ∈ [0,1]. -/
theorem every_path_stays_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) (hc : ContinuesAlong Sser γ) (t : unitInterval) : 0 < (γ t).re := by
  exact @GoldbachBoundaries.HInf.every_path_stays_S hH hZ1 hZ2 hZ3 hZ4 hZ5 γ h0 hc t

/-- Theorem 8.2(a), terminal-germ obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 2
and have terminal G germ g. If its endpoint lies in the disc of radius r > 0 about
1 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_G. -/
theorem no_extension_any_path_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm G γ g) (y r : ℝ) (hr : 0 < r)
    (h1 : γ 1 ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball (1 + (y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.no_extension_any_path_G hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg y r hr h1

/-- Theorem 8.2(a), terminal-germ obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). Let a continuous path start in Re s > 1
and have terminal S germ g. If its endpoint lies in the disc of radius r > 0 about
0 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_S. -/
theorem no_extension_any_path_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm Sser γ g) (y r : ℝ) (hr : 0 < r)
    (h1 : γ 1 ∈ ball ((y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball ((y : ℂ) * I) r) := by
  exact @GoldbachBoundaries.HInf.no_extension_any_path_S hH hZ1 hZ2 hZ3 hZ4 hZ5 γ h0 g hg y r hr h1

/-- Theorem 8.2(b), connected-domain obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If g is an admissible germ of G
at s₁ and W is open, connected, contains s₁ and meets Re s = 1, then g
has no meromorphic extension to W. -/
theorem cor_domain_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {g : ℂ → ℂ}
    {s₁ : ℂ} (hg : AdmG g s₁) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W) (hWL : (W ∩ lineOne).Nonempty)
    (hs₁ : s₁ ∈ W) : ¬ GermExtendsMeromorphically g s₁ W := by
  exact @GoldbachBoundaries.HInf.cor_domain_G hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 g s₁ hg W hWo hWc hWL hs₁

/-- Theorem 8.2(b), connected-domain obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). If g is an admissible germ of S
at s₁ and W is open, connected, contains s₁ and meets Re s = 0, then g
has no meromorphic extension to W. -/
theorem cor_domain_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmS g s₁) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W) (hWL : (W ∩ {s : ℂ | s.re = 0}).Nonempty)
    (hs₁ : s₁ ∈ W) : ¬ GermExtendsMeromorphically g s₁ W := by
  exact @GoldbachBoundaries.HInf.cor_domain_S hH hZ1 hZ2 hZ3 hZ4 hZ5 g s₁ hg W hWo hWc hWL hs₁

/-- Corollary 8.3, endpoint admissibility for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G germ g at an endpoint outside 𝒞_G, then g is admissible. -/
theorem every_path_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm G γ g) (h1 : γ 1 ∉ catG) :
    AdmG g (γ 1) := by
  exact @GoldbachBoundaries.HInf.every_path_G hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 γ h0 g hg h1

/-- Corollary 8.3, endpoint admissibility for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). If a continuous path starts in Re s > 1
and has terminal S germ g at an endpoint outside 𝒞_S, then g is admissible. -/
theorem every_path_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm Sser γ g) (h1 : γ 1 ∉ catS) :
    AdmS g (γ 1) := by
  exact @GoldbachBoundaries.HInf.every_path_S hH hZ1 hZ2 hZ3 hZ4 hZ5 γ h0 g hg h1

/-- Corollary 8.3, joint endpoint admissibility.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G germ g at an endpoint outside 𝒞_G, then g is admissible. The same holds
for a terminal S germ of a path starting in Re s > 1 and ending outside 𝒞_S.
The conjunction carries the inputs for G in both clauses. -/
theorem every_path_GS (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    (∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ∀ g : ℂ → ℂ, IsTerminalGerm G γ g → γ 1 ∉ catG → AdmG g (γ 1)) ∧
    (∀ γ : C(unitInterval, ℂ), 1 < (γ 0).re → ∀ g : ℂ → ℂ, IsTerminalGerm Sser γ g → γ 1 ∉ catS → AdmS g (γ 1)) := by
  exact @GoldbachBoundaries.HInf.every_path_GS hH hZ1 hZ2 hZ3 hZ4 hZ5 hZ6

/-- Theorem 10.1(a), continuation, local form and confinement for G.
Assume RH. Every continuous path in Re s > 1 avoiding 𝒞 and starting in Re s > 2
admits continuation of G. There is a family X_α holomorphic on Re s > 1 for α ∈ 𝒞,
with X_α(α) = 0 and nonzero derivatives X′_α(α) prescribed by `HasCatalogueValues`.
For each good slope κ and α ∈ 𝒞 there is a radius r > 0. Every admissible G germ
based in the resulting slit disc agrees locally with X_α times the specified branch
of the logarithm plus a remainder holomorphic on the whole disc, chosen for that germ.
An additional conclusion in the form of Theorem 8.2(a), invoked in the proof of 10.1(a),
is that if an admissible G germ at s₁ continues along a continuous path starting at s₁
and ending in a disc of positive radius centred at 1 + iy, y real, its terminal germ
has no meromorphic extension to that disc. The final conjunct says that every continuous
path starting in Re s > 2 along which G continues stays in Re s > 1 and avoids 𝒞. -/
theorem thm_A (hRH : RiemannHypothesis) :
    (∀ γ : C(unitInterval, ℂ), (∀ t, γ t ∈ HH \ catalogue) → 2 < (γ 0).re →
      ContinuesAlong G γ) ∧
    (∃ X : ℂ → ℂ → ℂ,
      (∀ α ∈ catalogue, DifferentiableOn ℂ (X α) HH ∧ X α α = 0) ∧
      HasCatalogueValues (fun α => deriv (X α) α) ∧
      (∀ α ∈ catalogue, deriv (X α) α ≠ 0) ∧
      ∀ κ : ℝ, IsGoodSlant κ → ∀ α ∈ catalogue, ∃ r : ℝ, 0 < r ∧
        ∀ s₁ ∈ slitDisc (slantDir κ) α r, ∀ g : ℂ → ℂ, IsAdmissibleGerm g s₁ →
          ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball α r) ∧
            g =ᶠ[𝓝 s₁] fun s => X α s * logAt (slantDir κ) α s + h s) ∧
    (∀ (g : ℂ → ℂ) (s₁ : ℂ), IsAdmissibleGerm g s₁ →
      ∀ (γ : C(unitInterval, ℂ)) (g' : ℂ → ℂ), γ 0 = s₁ → IsTerminalGerm g γ g' →
        ∀ y r : ℝ, 0 < r → γ 1 ∈ ball (1 + (y : ℂ) * I) r →
          ¬ GermExtendsMeromorphically g' (γ 1) (ball (1 + (y : ℂ) * I) r)) ∧
    (∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ContinuesAlong G γ → ∀ t, γ t ∈ HH \ catalogue) := by
  exact @GoldbachBoundaries.thm_A hRH

/-- Theorem 10.1(a), path confinement for G, the separately exported final conjunct of `thm_A`.
Assume RH. Every continuous path starting in Re s > 2 along which G continues
analytically stays in Re s > 1 and avoids the RH catalogue 𝒞. -/
theorem rem_every_path (hRH : RiemannHypothesis) :
    ∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ContinuesAlong G γ → ∀ t, γ t ∈ HH \ catalogue := by
  exact @GoldbachBoundaries.rem_every_path hRH

/-- Theorem 10.1(b), exact pole set and residues of T.
Assume RH. Some F meromorphic on Re s > 1 equals T pointwise on Re s > 2,
is holomorphic off 𝒞 in Re s > 1, and has order −1 at every point of 𝒞, with
the nonzero residues prescribed by `HasCatalogueValues`. -/
theorem cor_T_poles (hRH : RiemannHypothesis) :
    ∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F T (halfPlane 2) ∧
      AnalyticOnNhd ℂ F (HH \ catalogue) ∧
      (∀ α ∈ catalogue, meromorphicOrderAt F α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ catalogue, HasResidue F α (res α)) ∧ HasCatalogueValues res ∧
        ∀ α ∈ catalogue, res α ≠ 0 := by
  exact @GoldbachBoundaries.cor_T_poles hRH

end PrimePairNBPalomar
