module

public import Mathlib

public section

noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory

/-!
# Natural boundaries of prime-pair Dirichlet series

Louis P. Slothouber, *Natural boundaries of prime-pair Dirichlet series*
(hexagon:2611.00971v1). The five series sum over ordered pairs of primes.
Lean sums and cardinalities are totalized. Codiscrete agreement on an open
set allows an exceptional set with no accumulation point in that set.
The declarations labelled (Z1)–(Z6) are the hypotheses used from §2.
-/

namespace GoldbachBoundaries

/-- The open half-plane Re s > a, used in Theorems 1.1–1.3, 8.2 and 10.1. -/
@[expose] def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}

/-- The open continuation half-plane Re s > 1 for T in Theorems 1.1 and 10.1. -/
abbrev HH : Set ℂ := halfPlane 1

/-- The line Re s = 1, the boundary in Theorem 1.1. -/
@[expose] def lineOne : Set ℂ := {s | s.re = 1}

/-- The unweighted series G(s) = Σ_{p,q} (p+q)^{-s} over ordered prime pairs,
used on Re s > 2 in Theorems 1.2, 8.2 and 10.1 and Corollary 8.3. -/
@[expose] def G (s : ℂ) : ℂ :=
  ∑' pq : Nat.Primes × Nat.Primes, (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℂ) ^ (-s)

/-- The series T(s) = Σ_{p,q} log(p) log(q) (p+q)^{-s} over ordered prime pairs,
used on Re s > 2 in Theorems 1.1 and 10.1. -/
@[expose] def T (s : ℂ) : ℂ :=
  ∑' pq : Nat.Primes × Nat.Primes,
    (Real.log (pq.1 : ℕ) : ℂ) * (Real.log (pq.2 : ℕ) : ℂ) *
      (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℂ) ^ (-s)

/-- The zeta zeros in the open strip 0 < Re ρ < 1, as in §2. -/
@[expose] def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- The multiplicity m(ρ) in §2, given by the meromorphic order of ζ
converted to a natural number with infinite and negative orders sent to zero. -/
@[expose] def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat

/-- The Möbius function with values cast to ℂ, used in Theorem 10.1. -/
abbrev mu (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- The candidate set Σ of §2 for the poles of Q = −P′: 1, the reciprocals of
squarefree k ≥ 2, and ρ/n for nontrivial zeros ρ and squarefree n ≥ 1. -/
@[expose] def PoleSetQ : Set ℂ :=
  {1} ∪ {z | ∃ k : ℕ, 2 ≤ k ∧ Squarefree k ∧ z = 1 / (k : ℂ)} ∪
    {z | ∃ n : ℕ, 1 ≤ n ∧ Squarefree n ∧ ∃ ρ ∈ NontrivialZeros, z = ρ / (n : ℂ)}

/-- The catalogue 𝒞 in Theorem 10.1: 2, 1 + 1/k for squarefree k ≥ 2, and
1 + ρ/n for nontrivial zeros ρ and squarefree n ≥ 1. Under RH, `thm_A` gives a
local logarithmic germ model at these points and excludes them from every analytic
continuation path starting in Re s > 2. `cor_T_poles` gives exactly these simple
poles of T in Re s > 1. -/
@[expose] def catalogue : Set ℂ :=
  {2} ∪ {s | ∃ k : ℕ, 2 ≤ k ∧ Squarefree k ∧ s = 1 + 1 / (k : ℂ)} ∪
    {s | ∃ n : ℕ, 1 ≤ n ∧ Squarefree n ∧ ∃ ρ ∈ NontrivialZeros, s = 1 + ρ / (n : ℂ)}

/-- The assignments of Theorem 10.1: v(2) = 1, v(1 + 1/k) = 2μ(k)
for squarefree k ≥ 2, and v(1 + ρ/n) = −2μ(n)m(ρ)/ρ for nontrivial zeros ρ and
squarefree n ≥ 1. Under RH these are the coefficient derivatives for G and residues for T. -/
@[expose] def HasCatalogueValues (v : ℂ → ℂ) : Prop :=
  v 2 = 1 ∧
  (∀ k : ℕ, 2 ≤ k → Squarefree k → v (1 + 1 / (k : ℂ)) = 2 * mu k) ∧
  (∀ n : ℕ, 1 ≤ n → Squarefree n → ∀ ρ ∈ NontrivialZeros,
    v (1 + ρ / (n : ℂ)) = -(2 * mu n * (zetaMult ρ : ℂ)) / ρ)

/-- The punctured product limit (s − a) f(s) → c as s → a with s ≠ a.
For a meromorphic germ of order −1 this gives its Laurent residue, as in Theorem 10.1(b).
The predicate asserts the limit alone. The simple-pole hypothesis comes from the application. -/
@[expose] def HasResidue (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  Tendsto (fun s => (s - a) * f s) (𝓝[≠] a) (𝓝 c)

/-- The direction 1 + iκ for the slit in the local model of Theorem 10.1(a). -/
@[expose] def slantDir (κ : ℝ) : ℂ := 1 + (κ : ℂ) * I

/-- The truncated cut α − tv for 0 ≤ t < Re α − 1, used in Theorem 10.1(a). -/
@[expose] def cut (v α : ℂ) : Set ℂ := {s | ∃ t : ℝ, 0 ≤ t ∧ t < α.re - 1 ∧ s = α - (t : ℂ) * v}

/-- The disc of radius r about α with `cut v α` removed, used in Theorem 10.1(a). -/
@[expose] def slitDisc (v α : ℂ) (r : ℝ) : Set ℂ := ball α r \ cut v α

/-- The principal complex logarithm of (s − α)/v for the model in Theorem 10.1(a).
For v = 1 + iκ and Re s > 1 the associated cut is `cut v α`. -/
@[expose] def logAt (v α s : ℂ) : ℂ := Complex.log ((s - α) / v)

/-- A chain of germs along a continuous path γ on [0,1], as defined before Theorem 1.2.
Each representative f(t) is holomorphic at γ(t), and for t′ sufficiently near t,
f(t′) and f(t) agree on a neighbourhood of γ(t′). -/
structure IsContinuationAlong (γ : C(unitInterval, ℂ)) (f : unitInterval → ℂ → ℂ) : Prop where
  analyticAt : ∀ t, AnalyticAt ℂ (f t) (γ t)
  locallyEq : ∀ t, ∀ᶠ t' in 𝓝 t, f t' =ᶠ[𝓝 (γ t')] f t

/-- Analytic continuation along γ as in Theorem 1.3(a). Some germ chain along γ
starts with the germ of F at γ(0). -/
@[expose] def ContinuesAlong (F : ℂ → ℂ) (γ : C(unitInterval, ℂ)) : Prop :=
  ∃ f : unitInterval → ℂ → ℂ, IsContinuationAlong γ f ∧ f 0 =ᶠ[𝓝 (γ 0)] F

/-- A representative g of a terminal germ as in Theorem 1.3(c). Some germ chain along γ
starts with F near γ(0) and ends with g near γ(1). -/
@[expose] def IsTerminalGerm (F : ℂ → ℂ) (γ : C(unitInterval, ℂ)) (g : ℂ → ℂ) : Prop :=
  ∃ f : unitInterval → ℂ → ℂ, IsContinuationAlong γ f ∧ f 0 =ᶠ[𝓝 (γ 0)] F ∧
    g =ᶠ[𝓝 (γ 1)] f 1

/-- Admissibility for G in Theorem 10.1(a). The germ at s₁ is reached
from G on Re s > 2 along a path in Re s > 1 that avoids the RH catalogue 𝒞. -/
@[expose] def IsAdmissibleGerm (g : ℂ → ℂ) (s₁ : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ℂ), (∀ t, γ t ∈ HH \ catalogue) ∧ 2 < (γ 0).re ∧ γ 1 = s₁ ∧
    IsTerminalGerm G γ g

/-- The local obstruction in Theorem 1.1. For every r > 0, no
meromorphic function on the disc of radius r about z₀ agrees codiscretely with F
on the overlap with U. -/
@[expose] def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F

/-- Tests the local obstruction of Theorem 1.1 at each supplied point of L.
The caller supplies any relation between L and U and any meromorphy of F on U.
In Theorem 1.1, F is meromorphic on U and L is its boundary line. -/
@[expose] def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀

/-- Germ extension as in Theorems 1.2, 1.3, 8.2 and 10.1. The
base point s₁ must belong to W. Agreement with a function meromorphic on W is
tested in the ambient punctured-neighbourhood filter of s₁. W is open in the
paper's applications. -/
@[expose] def GermExtendsMeromorphically (g : ℂ → ℂ) (s₁ : ℂ) (W : Set ℂ) : Prop :=
  s₁ ∈ W ∧ ∃ f : ℂ → ℂ, MeromorphicOn f W ∧ f =ᶠ[𝓝[≠] s₁] g

/-- A slope κ for the RH local model in Theorem 10.1(a). It satisfies
0 < |κ| < 1, and no difference of distinct catalogue points is a real multiple of 1 + iκ. -/
@[expose] def IsGoodSlant (κ : ℝ) : Prop :=
  κ ≠ 0 ∧ |κ| < 1 ∧
    ∀ α ∈ catalogue, ∀ α' ∈ catalogue, α ≠ α' → ∀ t : ℝ, α - α' ≠ (t : ℂ) * slantDir κ

end GoldbachBoundaries

namespace GoldbachBoundaries.Paper2

open GoldbachBoundaries

/-- The set Π of sums a + b with a and b in the candidate set Σ (§2). -/
@[expose] def Pinch : Set ℂ := {s | ∃ a ∈ PoleSetQ, ∃ b ∈ PoleSetQ, s = a + b}

/-- The tail bound B∞ in §2. It is the infimum over heights t of the supremum
of Re ρ over nontrivial zeros with |Im ρ| ≥ t. -/
@[expose] def Binf : ℝ := ⨅ t : ℝ, sSup (re '' {ρ | ρ ∈ NontrivialZeros ∧ t ≤ |ρ.im|})

/-- The zero hypothesis H∞ of Theorems 1.1–1.3 and 8.2 and Corollary 8.3.
For every δ > 0, only finitely many nontrivial zeta zeros satisfy Re ρ > 1/2 + δ. -/
@[expose] def Hinf : Prop := ∀ δ : ℝ, 0 < δ → {ρ | ρ ∈ NontrivialZeros ∧ 1 / 2 + δ < ρ.re}.Finite

/-- The zero-symmetry clause of §2, (Z1). For each nontrivial zero ρ,
its conjugate and 1 minus its conjugate are nontrivial zeros of the same multiplicity. -/
@[expose] def Z1 : Prop :=
  ∀ ρ ∈ NontrivialZeros,
    (conj ρ ∈ NontrivialZeros ∧ zetaMult (conj ρ) = zetaMult ρ) ∧
      (1 - conj ρ ∈ NontrivialZeros ∧ zetaMult (1 - conj ρ) = zetaMult ρ)

/-- The count N(t) in §2, (Z2), of nontrivial zeros ρ with 0 < Im ρ ≤ t,
weighted by m(ρ). The finite sum uses Lean's totalized `finsum`. -/
@[expose] def Nzero (t : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ 0 < ρ.im ∧ ρ.im ≤ t}, (zetaMult ρ : ℝ)

/-- Both estimates in §2, (Z2). N(t) = (t/2π) log(t/2π) − t/2π + O(log t)
as t → ∞, and one constant C₁ bounds N(t+1) − N(t) by C₁ log(t+3) for all t ≥ 0. -/
@[expose] def Z2 : Prop :=
  (∃ C : ℝ, ∀ᶠ t in atTop,
      |Nzero t - (t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi))| ≤
        C * Real.log t) ∧
    ∃ C₁ : ℝ, ∀ t : ℝ, 0 ≤ t → Nzero (t + 1) - Nzero t ≤ C₁ * Real.log (t + 3)

/-- The premise (Z3) in §2. There is one constant C such that the norm of the
difference between ζ′(z)/ζ(z) and the sum of m(ρ)/(z−ρ) over nontrivial zeros ρ
with |Im ρ − Im z| ≤ 1 is at most C log |Im z| at every z satisfying
−1 ≤ Re z ≤ 2, |Im z| ≥ 2 and ζ(z) ≠ 0. -/
@[expose] def Z3 : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|

/-- The count N₀(t) in §2, (Z4), of distinct zeros 1/2 + iγ with 0 < γ ≤ t. -/
@[expose] def N0 (t : ℝ) : ℕ :=
  Set.ncard {ρ : ℂ | ρ ∈ NontrivialZeros ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ t}

/-- The Hardy–Littlewood premise (Z4) in §2. Some A₀ > 0 and t₀ satisfy
N₀(t) ≥ A₀ t for all t ≥ t₀. -/
@[expose] def Z4 : Prop := ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ t₀ : ℝ, ∀ t ≥ t₀, A₀ * t ≤ (N0 t : ℝ)

/-- The prime-count premise (Z5) in §2. For each θ > 0 and all sufficiently
large x, the open interval (x, (1+θ)x) contains at least θx/(2 log x) primes. -/
@[expose] def Z5 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ x₀ : ℝ, ∀ x ≥ x₀,
    θ * x / (2 * Real.log x) ≤ ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) < (1 + θ) * x}.ncard : ℝ)

/-- The strip Stirling premise (Z6) in §2. For 0 < x₁ ≤ x₂, a constant C
bounds |Γ(x+iy)| by C(1+|y|)^x₂ exp(−π|y|/2) for every x ∈ [x₁,x₂] and y ∈ ℝ. -/
@[expose] def Z6 : Prop :=
  ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ ≤ x₂ → ∃ C : ℝ, ∀ x ∈ Icc x₁ x₂, ∀ y : ℝ,
    ‖Gamma (x + y * I)‖ ≤ C * (1 + |y|) ^ x₂ * Real.exp (-(Real.pi * |y| / 2))

/-- Admissibility as in Theorems 1.2 and 1.3. The germ g at s₁
is reached by continuation of F along a path in Ω starting in S and ending at s₁. -/
@[expose] def IsAdmissibleGermOn (F : ℂ → ℂ) (Ω S : Set ℂ) (g : ℂ → ℂ) (s₁ : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ℂ), (∀ t, γ t ∈ Ω) ∧ γ 0 ∈ S ∧ γ 1 = s₁ ∧ IsTerminalGerm F γ g

/-- An affine map L(s) = ℓs + ℓ₀ with real coefficients and ℓ > 0,
used for the catalogues of Theorems 1.2 and 1.3. -/
structure Aff where
  ell : ℝ
  ell0 : ℝ
  ell_pos : 0 < ell

namespace Aff

/-- Evaluation of the affine map L(s) = ℓs + ℓ₀ in the catalogue formulas. -/
@[expose] def app (A : Aff) (s : ℂ) : ℂ := (A.ell : ℂ) * s + A.ell0

/-- The region Re L(s) > 1 for the catalogues in Theorems 1.2 and 1.3. -/
@[expose] def HL (A : Aff) : Set ℂ := {s | 1 < (A.app s).re}

/-- The region Re L(s) > 2, used to start paths in Theorem 1.3. -/
@[expose] def RL (A : Aff) : Set ℂ := {s | 2 < (A.app s).re}

/-- The affine map s ↦ s, used for G and G_log in Theorems 1.2 and 1.3. -/
@[expose] def idL : Aff := ⟨1, 0, one_pos⟩

/-- The affine map s ↦ 2s for the G₂ catalogue in Theorem 1.3. -/
@[expose] def twoL : Aff := ⟨2, 0, two_pos⟩

/-- The affine map s ↦ 2s + 1 for the S catalogue in Theorem 1.2. -/
@[expose] def twoOneL : Aff := ⟨2, 1, two_pos⟩

end Aff

/-- The catalogue for L, the points with Re L(s) > 1 and L(s) in Π.
Theorems 1.2 and 1.3 use its instances for G, S, G₂ and G_log. -/
@[expose] def catalogueL (A : Aff) : Set ℂ := {s | s ∈ A.HL ∧ A.app s ∈ Pinch}

/-- The ordered prime-pair sum of W(s,p,q), used for S, G₂ and G_log. -/
@[expose] def Dser (W : ℂ → ℕ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' pq : Nat.Primes × Nat.Primes, W s (pq.1 : ℕ) (pq.2 : ℕ)

/-- The weight (p+q)^{-s} in G, used to define G_log in Theorem 1.3. -/
@[expose] def WG (s : ℂ) (p q : ℕ) : ℂ := (((p + q : ℕ) : ℂ)) ^ (-s)

/-- The weight (p²+q²)^{-s} in G₂ of Theorem 1.3. -/
@[expose] def WSq (s : ℂ) (p q : ℕ) : ℂ := (((p ^ 2 + q ^ 2 : ℕ) : ℂ)) ^ (-s)

/-- The weight p^(1−s) q^(2−s) (p²+q²)^{-2} in S of Theorem 1.2. -/
@[expose] def WS (s : ℂ) (p q : ℕ) : ℂ :=
  (p : ℂ) ^ (1 - s) * (q : ℂ) ^ (2 - s) * ((((p ^ 2 + q ^ 2 : ℕ) : ℂ)) ^ 2)⁻¹

end GoldbachBoundaries.Paper2

namespace GoldbachBoundaries.HInf

open GoldbachBoundaries GoldbachBoundaries.Paper2

/-- The region 1 < Re v < top of the sheet construction in §5. The upper
bound top may be +∞. -/
@[expose] def Vt (top : EReal) : Set ℂ := {v | 1 < v.re ∧ (v.re : EReal) < top}

/-- The intersection of `Vt top` with Re v > 2B∞, the sheet domain in §5. -/
@[expose] def VInf (top : EReal) : Set ℂ := {v | v ∈ Vt top ∧ 2 * Binf < v.re}

/-- The series S of Theorem 1.2. The admissible paths start in Re s > 1,
inside its half-plane of absolute convergence Re s > 1/2. -/
abbrev Sser : ℂ → ℂ := Dser WS

/-- The catalogue 𝒞_G of Theorem 1.2, the intersection of Π with Re s > 1. -/
abbrev catG : Set ℂ := catalogueL Aff.idL

/-- The catalogue 𝒞_S of Theorem 1.2, the points with Re s > 0 and 2s+1 ∈ Π. -/
abbrev catS : Set ℂ := catalogueL Aff.twoOneL

/-- An admissible germ of G at s₁ in Theorem 1.2. Its path starts in
Re s > 2, stays in Re s > 1, and avoids 𝒞_G. -/
@[expose] def AdmG (g : ℂ → ℂ) (s₁ : ℂ) : Prop := IsAdmissibleGermOn G (HH \ catG) (halfPlane 2) g s₁

/-- An admissible germ of S at s₁ in Theorem 1.2. Its path starts in
Re s > 1, stays in Re s > 0, and avoids 𝒞_S. -/
@[expose] def AdmS (g : ℂ → ℂ) (s₁ : ℂ) : Prop := IsAdmissibleGermOn Sser (halfPlane 0 \ catS) (halfPlane 1) g s₁

/-- The series G₂(s) = Σ_{p,q} (p²+q²)^{-s} of Theorem 1.3, used on Re s > 1. -/
abbrev SqSer : ℂ → ℂ := Dser WSq

/-- The catalogue 𝒞₂ of Theorem 1.3, the points with Re s > 1/2 and 2s ∈ Π. -/
abbrev catSq : Set ℂ := catalogueL Aff.twoL

/-- An admissible germ of G₂ at s₁ in Theorem 1.3. Its path starts in
Re s > 1, stays in Re s > 1/2, and avoids 𝒞₂. -/
@[expose] def AdmSq (g : ℂ → ℂ) (s₁ : ℂ) : Prop :=
  IsAdmissibleGermOn SqSer (Aff.twoL.HL \ catSq) Aff.twoL.RL g s₁

/-- The weight log(q) (p+q)^{-s} in G_log of Theorem 1.3. -/
@[expose] def Wlogq (s : ℂ) (p q : ℕ) : ℂ := (Real.log q : ℂ) * WG s p q

/-- The series G_log(s) = Σ_{p,q} log(q) (p+q)^{-s} of Theorem 1.3, used on Re s > 2. -/
abbrev MixSer : ℂ → ℂ := Dser Wlogq

/-- An admissible germ of G_log at s₁ in Theorem 1.3. Its path starts in
Re s > 2, stays in Re s > 1, and avoids 𝒞_G. -/
@[expose] def AdmMix (g : ℂ → ℂ) (s₁ : ℂ) : Prop :=
  IsAdmissibleGermOn MixSer
    (Aff.idL.HL \ catalogueL Aff.idL) Aff.idL.RL g s₁

end GoldbachBoundaries.HInf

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
      IsNaturalBoundary F HH lineOne := by sorry

/-- Theorem 1.2, admissible-germ obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). For an admissible germ of G at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 1 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmG g s₁) (y r : ℝ) (hr : 0 < r) (hs₁ : s₁ ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g s₁ (ball (1 + (y : ℂ) * I) r) := by sorry

/-- Theorem 1.2, admissible-germ obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). For an admissible germ of S at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 0 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmS g s₁) (y r : ℝ) (hr : 0 < r) (hs₁ : s₁ ∈ ball ((y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g s₁ (ball ((y : ℂ) * I) r) := by sorry

/-- Theorem 1.2, joint admissible-germ obstruction.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Given an admissible germ of G at s₁
inside a disc of radius r > 0 centred at 1 + iy, y real, no meromorphic function
on that disc extends it. The same holds for an admissible germ of S at s₁ inside
the disc centred at iy. The conjunction carries the inputs for G in both clauses. -/
theorem boundary_GS (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    (∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmG g s₁ → ∀ y r : ℝ, 0 < r → s₁ ∈ ball (1 + (y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball (1 + (y : ℂ) * I) r)) ∧
    (∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmS g s₁ → ∀ y r : ℝ, 0 < r → s₁ ∈ ball ((y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball ((y : ℂ) * I) r)) := by sorry

/-- Formalization support for the definition of admissibility for G before Theorem 1.2.
With no hypotheses, G itself represents an admissible germ at 3. -/
theorem exists_admG : AdmG G 3 := by sorry

/-- Formalization support for the definition of admissibility for S before Theorem 1.2.
With no hypotheses, S itself represents an admissible germ at 2. -/
theorem exists_admS : AdmS Sser 2 := by sorry

/-- Admissible-germ existence for S, from the discussion following Theorem 1.2 and in §8.
Assume H∞ and (Z1), (Z2), (Z3). A point s₁ carries an admissible
germ of S exactly when Re s₁ > 0 and s₁ lies outside 𝒞_S. -/
theorem exists_admS_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) {s₁ : ℂ} :
    (∃ g : ℂ → ℂ, AdmS g s₁) ↔ s₁ ∈ halfPlane 0 \ catS := by sorry

/-- Near-line admissible-germ existence for S, from the discussion following Theorem 1.2 and in §8.
Assume H∞ and (Z1), (Z2), (Z3). For every real y and r > 0, the disc of radius r
about 0 + iy contains a point carrying an admissible germ of S. -/
theorem exists_admS_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ), s₁ ∈ ball ((y : ℂ) * I) r ∧ AdmS g s₁ := by sorry

/-- Theorem 7.4(a), concrete G path-existence clause.
Assume (Z1), (Z2), (Z3), (Z6). The series G continues analytically along every
continuous path starting in Re s > 2 that stays in Re s > max(1, 2B∞) and avoids Π.
The usual H∞ region is obtained when B∞ = 1/2. -/
theorem continuesAlong_G (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (hγ : ∀ t, γ t ∈ VInf ⊤ \ Pinch) (h0 : 2 < (γ 0).re) : ContinuesAlong G γ := by sorry

/-- Theorem 1.3(a), path continuation for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). The series G₂ continues analytically
along every continuous path starting in Re s > 1 that stays in Re s > 1/2 and avoids 𝒞₂. -/
theorem continuesAlong_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ∈ Aff.twoL.HL \ catSq)
    (h0 : 1 < (γ 0).re) : ContinuesAlong SqSer γ := by sorry

/-- Theorem 1.3(a), path continuation for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). The series G_log continues analytically
along every continuous path starting in Re s > 2 that stays in Re s > 1 and avoids 𝒞_G. -/
theorem continuesAlong_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)}
    (hγ : ∀ t, γ t ∈ Aff.idL.HL \ catalogueL Aff.idL)
    (h0 : 2 < (γ 0).re) : ContinuesAlong MixSer γ := by sorry

/-- Theorem 1.3(a), admissible-germ existence for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). A point s₁ carries an admissible
germ of G₂ exactly when Re s₁ > 1/2 and s₁ lies outside 𝒞₂. -/
theorem exists_admSq_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {s₁ : ℂ} : (∃ g : ℂ → ℂ, AdmSq g s₁) ↔ s₁ ∈ Aff.twoL.HL \ catSq := by sorry

/-- Theorem 1.3(a), admissible-germ existence for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). A point s₁ carries an admissible
germ of G_log exactly when Re s₁ > 1 and s₁ lies outside 𝒞_G. -/
theorem exists_admMix_iff (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6)
    {s₁ : ℂ} : (∃ g : ℂ → ℂ, AdmMix g s₁) ↔
      s₁ ∈ Aff.idL.HL \ catalogueL Aff.idL := by sorry

/-- Theorem 1.3, discussion following the theorem, near-line existence for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). For every real y and r > 0, the disc of radius r
about 1/2 + iy contains a point carrying an admissible germ of G₂. -/
theorem exists_admSq_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ),
      s₁ ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r ∧ AdmSq g s₁ := by sorry

/-- Theorem 1.3, discussion following the theorem, near-line existence for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z6). For every real y and r > 0, the disc of radius r
about 1 + iy contains a point carrying an admissible germ of G_log. -/
theorem exists_admMix_near (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ6 : Z6) :
    ∀ y : ℝ, ∀ r : ℝ, 0 < r → ∃ (s₁ : ℂ) (g : ℂ → ℂ),
      s₁ ∈ ball (1 + (y : ℂ) * I) r ∧ AdmMix g s₁ := by sorry

/-- Theorem 1.3(b), admissible-germ obstruction for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). For an admissible germ of G₂ at s₁, real y
and r > 0, if s₁ lies in the disc of radius r about 1/2 + iy, the germ has no
meromorphic extension to that disc. -/
theorem boundary_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    ∀ (g : ℂ → ℂ) (s₁ : ℂ), AdmSq g s₁ → ∀ y r : ℝ, 0 < r →
      s₁ ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r →
      ¬ GermExtendsMeromorphically g s₁ (ball ((1/2 : ℂ) + (y : ℂ) * I) r) := by sorry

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
          (ball (1 + (y : ℂ) * I) r) := by sorry

/-- Theorem 1.3(c), endpoint admissibility for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 1
and has terminal G₂ germ g at an endpoint outside 𝒞₂, then g is admissible. -/
theorem every_path_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm SqSer γ g)
    (h1 : γ 1 ∉ catSq) : AdmSq g (γ 1) := by sorry

/-- Theorem 1.3(c), endpoint admissibility for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G_log germ g at an endpoint outside 𝒞_G, then g is admissible. -/
theorem every_path_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {γ : C(unitInterval, ℂ)}
    (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm MixSer γ g)
    (h1 : γ 1 ∉ catalogueL Aff.idL) : AdmMix g (γ 1) := by sorry

/-- Remark closing the proof of Theorem 1.3(c), terminal-germ obstruction for G₂.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 1
and have terminal G₂ germ g. If its endpoint lies in the disc of radius r > 0 about
1/2 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞₂. -/
theorem no_extension_any_path_Sq (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm SqSer γ g)
    (y r : ℝ) (hr : 0 < r) (h1 : γ 1 ∈ ball ((1/2 : ℂ) + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball ((1/2 : ℂ) + (y : ℂ) * I) r) := by sorry

/-- Remark closing the proof of Theorem 1.3(c), terminal-germ obstruction for G_log.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 2
and have terminal G_log germ g. If its endpoint lies in the disc of radius r > 0 about
1 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_G. -/
theorem no_extension_any_path_mix (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3)
    (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm MixSer γ g)
    (y r : ℝ) (hr : 0 < r) (h1 : γ 1 ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball (1 + (y : ℂ) * I) r) := by sorry

/-- Theorem 8.2(a), path confinement for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). A continuous path starting in Re s > 2
along which G continues analytically stays in Re s > 1 at every parameter t ∈ [0,1]. -/
theorem every_path_stays_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) (hc : ContinuesAlong G γ) (t : unitInterval) : 1 < (γ t).re := by sorry

/-- Theorem 8.2(a), path confinement for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). A continuous path starting in Re s > 1
along which S continues analytically stays in Re s > 0 at every parameter t ∈ [0,1]. -/
theorem every_path_stays_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) (hc : ContinuesAlong Sser γ) (t : unitInterval) : 0 < (γ t).re := by sorry

/-- Theorem 8.2(a), terminal-germ obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). Let a continuous path start in Re s > 2
and have terminal G germ g. If its endpoint lies in the disc of radius r > 0 about
1 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_G. -/
theorem no_extension_any_path_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm G γ g) (y r : ℝ) (hr : 0 < r)
    (h1 : γ 1 ∈ ball (1 + (y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball (1 + (y : ℂ) * I) r) := by sorry

/-- Theorem 8.2(a), terminal-germ obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). Let a continuous path start in Re s > 1
and have terminal S germ g. If its endpoint lies in the disc of radius r > 0 about
0 + iy, y real, then g has no meromorphic extension to that disc, including at endpoints in 𝒞_S. -/
theorem no_extension_any_path_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm Sser γ g) (y r : ℝ) (hr : 0 < r)
    (h1 : γ 1 ∈ ball ((y : ℂ) * I) r) :
    ¬ GermExtendsMeromorphically g (γ 1) (ball ((y : ℂ) * I) r) := by sorry

/-- Theorem 8.2(b), connected-domain obstruction for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If g is an admissible germ of G
at s₁ and W is open, connected, contains s₁ and meets Re s = 1, then g
has no meromorphic extension to W. -/
theorem cor_domain_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) {g : ℂ → ℂ}
    {s₁ : ℂ} (hg : AdmG g s₁) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W) (hWL : (W ∩ lineOne).Nonempty)
    (hs₁ : s₁ ∈ W) : ¬ GermExtendsMeromorphically g s₁ W := by sorry

/-- Theorem 8.2(b), connected-domain obstruction for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). If g is an admissible germ of S
at s₁ and W is open, connected, contains s₁ and meets Re s = 0, then g
has no meromorphic extension to W. -/
theorem cor_domain_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) {g : ℂ → ℂ} {s₁ : ℂ}
    (hg : AdmS g s₁) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsConnected W) (hWL : (W ∩ {s : ℂ | s.re = 0}).Nonempty)
    (hs₁ : s₁ ∈ W) : ¬ GermExtendsMeromorphically g s₁ W := by sorry

/-- Corollary 8.3, endpoint admissibility for G.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G germ g at an endpoint outside 𝒞_G, then g is admissible. -/
theorem every_path_G (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6)
    {γ : C(unitInterval, ℂ)} (h0 : 2 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm G γ g) (h1 : γ 1 ∉ catG) :
    AdmG g (γ 1) := by sorry

/-- Corollary 8.3, endpoint admissibility for S.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5). If a continuous path starts in Re s > 1
and has terminal S germ g at an endpoint outside 𝒞_S, then g is admissible. -/
theorem every_path_S (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5)
    {γ : C(unitInterval, ℂ)} (h0 : 1 < (γ 0).re) {g : ℂ → ℂ} (hg : IsTerminalGerm Sser γ g) (h1 : γ 1 ∉ catS) :
    AdmS g (γ 1) := by sorry

/-- Corollary 8.3, joint endpoint admissibility.
Assume H∞ and (Z1), (Z2), (Z3), (Z4), (Z5), (Z6). If a continuous path starts in Re s > 2
and has terminal G germ g at an endpoint outside 𝒞_G, then g is admissible. The same holds
for a terminal S germ of a path starting in Re s > 1 and ending outside 𝒞_S.
The conjunction carries the inputs for G in both clauses. -/
theorem every_path_GS (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hZ4 : Z4) (hZ5 : Z5) (hZ6 : Z6) :
    (∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ∀ g : ℂ → ℂ, IsTerminalGerm G γ g → γ 1 ∉ catG → AdmG g (γ 1)) ∧
    (∀ γ : C(unitInterval, ℂ), 1 < (γ 0).re → ∀ g : ℂ → ℂ, IsTerminalGerm Sser γ g → γ 1 ∉ catS → AdmS g (γ 1)) := by sorry

/-- Theorem 10.1(a), continuation, local form and confinement for G.
Assume RH. Every continuous path in Re s > 1 avoiding 𝒞 and starting in Re s > 2
admits continuation of G. There is a family X_α holomorphic on Re s > 1 for α ∈ 𝒞,
with X_α(α) = 0 and nonzero derivatives X′_α(α) prescribed by `HasCatalogueValues`.
For each `IsGoodSlant` slope κ and α ∈ 𝒞, there is an r > 0. At each admissible base
point in B(α,r) ∖ cut(1 + iκ, α), the identity with X_α times the specified logarithm
holds as an equality of germs, with a remainder holomorphic on B(α,r) chosen for that germ.
The extra terminal-germ clause is the boundary obstruction in the form of Theorem 8.2(a),
applied after an admissible start. If the path ends in a disc of positive radius centred
at 1 + iy, y real, its terminal germ has no meromorphic extension to that disc.
The paper's proof of 10.1(a) invokes the confinement conclusion of 8.2(a).
The final conjunct says that every continuous path starting in Re s > 2 along which G
continues stays in Re s > 1 and avoids 𝒞. -/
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
    (∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ContinuesAlong G γ → ∀ t, γ t ∈ HH \ catalogue) := by sorry

/-- Theorem 10.1(a), path confinement for G, the separately exported final conjunct of `thm_A`.
Assume RH. Every continuous path starting in Re s > 2 along which G continues
analytically stays in Re s > 1 and avoids the RH catalogue 𝒞. -/
theorem rem_every_path (hRH : RiemannHypothesis) :
    ∀ γ : C(unitInterval, ℂ), 2 < (γ 0).re → ContinuesAlong G γ → ∀ t, γ t ∈ HH \ catalogue := by sorry

/-- Theorem 10.1(b), exact pole set and residues of T.
Assume RH. Some F meromorphic on Re s > 1 equals T pointwise on Re s > 2,
is holomorphic off 𝒞 in Re s > 1, and has order −1 at every point of 𝒞, with
the nonzero residues prescribed by `HasCatalogueValues`. -/
theorem cor_T_poles (hRH : RiemannHypothesis) :
    ∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F T (halfPlane 2) ∧
      AnalyticOnNhd ℂ F (HH \ catalogue) ∧
      (∀ α ∈ catalogue, meromorphicOrderAt F α = -1) ∧
      ∃ res : ℂ → ℂ, (∀ α ∈ catalogue, HasResidue F α (res α)) ∧ HasCatalogueValues res ∧
        ∀ α ∈ catalogue, res α ≠ 0 := by sorry

end PrimePairNBPalomar
