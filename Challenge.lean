module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Std
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-!
# Integer weights for multipoint root finding

One sequence works at all depths and over both fields. The first step is Newton's
step. Each further step reuses the initial derivative and stores the next residual
ratio. Variable j has weight 2^j. Low m means weighted degree strictly below m.
Division at zero follows Lean's convention. A point at a root stays there.
The complex limit can vanish, so the estimate gives a lower bound on order.
-/
open Filter Topology
noncomputable section
namespace Varona
open MvPolynomial
abbrev P := MvPolynomial ℕ ℤ
variable {R : Type} [CommRing R]
abbrev ev (t : ℕ → R) : P →+* R := eval₂Hom (Int.castRingHom R) t
inductive Low : ℕ → P → Prop
 | zero (m) : Low m 0
 | const {m} (z : ℤ) (h : 0 < m) : Low m (C z)
 | plus {m p q} : Low m p → Low m q → Low m (p+q)
 | times {m p} (j : ℕ) (h : 2^j < m) : Low (m-2^j) p → Low m (p*X j)

namespace Test
/-- Two concrete polynomials in the indexing convention X 0 = t, X 1 = s. -/
def first : P := 1 + 2 * MvPolynomial.X 0
def second : P := 1 + 2 * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2 +
  MvPolynomial.X 1 - 4 * MvPolynomial.X 0 ^ 3 +
  4 * MvPolynomial.X 0 * MvPolynomial.X 1
end Test
namespace Cx
variable (f : ℂ → ℂ) (W : ℕ → P)
abbrev State := ℂ × (ℕ → ℂ)

def stepPoint (a : ℂ) (i : ℕ) (s : State) :=
  s.1 - f s.1 * (deriv f a)⁻¹ * ev s.2 (W i)

/-- Literal algorithm. The initial slope is reused in every step. -/
def runAt (a : ℂ) : ℕ → State
  | 0 => (a, fun _ => 0)
  | i+1 =>
    let s := runAt a i
    let y := stepPoint f W a i s
    (y, Function.update s.2 i (f y / f s.1))
end Cx
variable (f : ℝ → ℝ) (W : ℕ → P)
abbrev State := ℝ × (ℕ → ℝ)

def stepPoint (a : ℝ) (i : ℕ) (s : State) :=
  s.1 - f s.1 * (deriv f a)⁻¹ * ev s.2 (W i)

/-- Literal algorithm. The initial slope is reused in every step. -/
def runAt (a : ℝ) : ℕ → State
  | 0 => (a, fun _ => 0)
  | i+1 =>
    let s := runAt a i
    let y := stepPoint f W a i s
    (y, Function.update s.2 i (f y / f s.1))

/-- After d+1 steps, the local error is of order at least 2^(d+1). -/
theorem integer_weights : ∃ W : ℕ → P,
    W 0 = 1 ∧ W 1 = Test.first ∧ W 2 = Test.second ∧
    (∀ i, Low (2^i) (W i)) ∧ ∀ d : ℕ,
    (∀ (f : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ (↑(d+2 : ℕ)) f a →
      f a = 0 → deriv f a ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
      |(runAt f W z (d+1)).1 - a| ≤ K * |z - a|^(2^(d+1) : ℕ)) ∧
    (∀ (f : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ f a → f a = 0 → deriv f a ≠ 0 →
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        ‖(Cx.runAt f W z (d+1)).1 - a‖ ≤ K * ‖z - a‖^(2^(d+1) : ℕ)) ∧
      ∃ c : ℂ, Tendsto (fun z => ((Cx.runAt f W z (d+1)).1 - a) /
          (z - a)^(2^(d+1) : ℕ)) (𝓝[≠] a) (𝓝 c)) := by
  sorry
end Varona
end
