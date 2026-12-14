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

end Varona
end

/-! ## Varona.Weights -/
section
/- Integer polynomials in residual ratios. X j is the paper's t_(j+1).
   Low n p is a derivation that p has weighted degree strictly below n. -/
namespace Varona
open MvPolynomial

variable {R : Type} [CommRing R]


@[simp] theorem evalX (t : ℕ → R) (j : ℕ) : ev t (X j) = t j :=
  eval₂Hom_X' _ _ _







theorem Low.congr {m : ℕ} {p : P} (d : Low m p) {t s : ℕ → R}
    (h : ∀ j, 2^j < m → t j = s j) : ev t p = ev s p := by
  induction d with
  | zero => simp
  | const => simp [ev]
  | plus _ _ ia ib => rw [map_add, map_add, ia h, ib h]
  | times j hj _ ih =>
    rw [map_mul, map_mul, evalX, evalX, h j hj, ih (fun k hk => h k (lt_of_lt_of_le hk (Nat.sub_le _ _)))]

def Truncates (p : P) (m : ℕ) (q : P) : Prop :=
  Low m q ∧ ∀ {A : Type} [CommRing A] (h : A) (t : ℕ → A),
    (∀ j, h^(2^j : ℕ) ∣ t j) → h^m ∣ ev t p - ev t q

theorem truncation (p : P) : ∀ m, ∃ q, Truncates p m q := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    intro m
    by_cases h : 0 < m
    · exact ⟨_, .const z h, by intros; simp⟩
    · exact ⟨_, .zero m, by intros; simp [show m=0 by omega]⟩
  | add p q a b =>
    intro m
    obtain ⟨v,hv,va⟩ := a m
    obtain ⟨w,hw,wb⟩ := b m
    refine ⟨_, .plus hv hw, ?_⟩
    intro A inst h t ht
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add (va h t ht) (wb h t ht)
  | mul_X p j a =>
    intro m
    by_cases hj : 2^j < m
    · obtain ⟨v,hv,va⟩ := a (m-2^j)
      refine ⟨_, .times j hj hv, ?_⟩
      intro A inst h t ht
      rw [map_mul, map_mul, evalX, ← sub_mul]
      have hd := mul_dvd_mul (va h t ht) (ht j)
      rwa [← pow_add, Nat.sub_add_cancel hj.le] at hd
    · refine ⟨_, .zero m, ?_⟩
      intro A inst h t ht
      rw [map_zero, sub_zero, map_mul, evalX]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow h (by omega : m ≤ 2^j)).trans (ht j)) _

noncomputable def cut (p : P) (m : ℕ) := (truncation p m).choose
theorem cut_spec (p : P) (m : ℕ) : Truncates p m (cut p m) :=
  (truncation p m).choose_spec

/- Polynomial division by 1 - r to finite precision. -/
noncomputable def solve (m : ℕ) (r p : P) : P :=
  (∑ k ∈ Finset.range m, r^k) * p

theorem solve_spec (m : ℕ) (h : R) (t : ℕ → R) (r p : P) (b : R)
    (hr : h ∣ ev t r) (ha : h^m ∣ ev t p - (1-ev t r)*b) :
    h^m ∣ ev t (solve m r p) - b := by
  let g := ∑ k ∈ Finset.range m, ev t r ^ k
  have he : g * (ev t r - 1) = ev t r ^ m - 1 := geom_sum_mul _ _
  have aux : ev t (solve m r p) - b =
      g * (ev t p - (1-ev t r)*b) - ev t r ^ m*b := by
    simp only [solve, map_mul, map_sum, map_pow]
    change g * ev t p - b = _
    rw [show ev t r ^ m = g*(ev t r-1)+1 by rw [he]; ring]
    ring
  rw [aux]
  exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr _) _)

end Varona
end

/-! ## Varona.Neville -/
section
namespace Varona
variable {R : Type} [CommRing R]

/-- Normalized inverse divided differences on multisets. The normalization is
    D times the differences of g. Only orders through d+2 are used. -/
structure Table (R : Type) [CommRing R] (d : ℕ) where
  dd : Multiset R → R
  diff : ∀ (x y : R) (s : Multiset R), s.card ≤ d+1 →
    dd (x ::ₘ s) - dd (y ::ₘ s) = (x-y) * dd (x ::ₘ y ::ₘ s)

variable {d : ℕ} (G : Table R d)
def slope (x y : R) := G.dd (x ::ₘ y ::ₘ 0)
def target (x : R) := slope G 0 x
def val (x : R) := G.dd (x ::ₘ 0)
theorem sec (x y : R) : val G x - val G y = (x-y)*slope G x y :=
  G.diff x y 0 (by simp)

theorem atRoot (x : R) : val G x - val G 0 = x*target G x := by
  rw [sec, sub_zero, target, slope, slope, Multiset.cons_swap x 0]

/-- Nodes are h, h, u1, u2, ... . -/
def node (u : ℕ → R) (a : ℕ) := u (a-1)
def seg (u : ℕ → R) (a : ℕ) : ℕ → Multiset R
 | 0 => 0
 | n+1 => node u a ::ₘ seg u (a+1) n
def fac (u : ℕ → R) (a : ℕ) : ℕ → R
 | 0 => 1
 | n+1 => -node u a * fac u (a+1) n

variable (u : ℕ → R)
omit [CommRing R] in
@[simp] theorem seg_card (a n : ℕ) : (seg u a n).card = n := by
  induction n generalizing a with
  | zero => simp [seg]
  | succ n ih => simp [seg, ih]

omit [CommRing R] in
theorem seg_end (a n : ℕ) :
    seg u a (n+1) = node u (a+n) ::ₘ seg u a n := by
  induction n generalizing a with
  | zero => simp [seg]
  | succ n ih =>
    rw [seg, ih, seg, Multiset.cons_swap, show a+1+n=a+(n+1) by omega]

theorem fac_end (a n : ℕ) :
    fac u a (n+1) = -node u (a+n) * fac u a n := by
  induction n generalizing a with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac, ih, fac, show a+1+n=a+(n+1) by omega]; ring

/-- Value of the interpolant of v ↦ D*g[v,u_i] at zero, specified
    by its exact error. n counts nodes minus one. -/
def cell (i a n : ℕ) : R :=
  target G (u i) - fac u a (n+1) *
    G.dd (0 ::ₘ u i ::ₘ seg u a (n+1))

theorem single (i a : ℕ) : cell G u i a 0 = slope G (node u a) (u i) := by
  have hh := G.diff (node u a) 0 (u i ::ₘ 0) (by simp)
  simp only [cell, fac, seg, mul_one, target, slope]
  rw [Multiset.cons_swap (u i) (node u a), Multiset.cons_swap 0 (node u a)]
  linear_combination -hh

theorem repeated (hd : 1 ≤ d) (i : ℕ) (r : R) (hr : u i = u 0*r) (hn : slope G (u 0) (u 0) = 1) :
    (1-r)*cell G u i 0 1 =
    (1-r)*cell G u i 0 0 + (cell G u i 0 0 - 1) := by
  have ha := G.diff (u i) (u 0) (u 0 ::ₘ 0) (by simp)
  have hb := G.diff (u 0) 0 (u 0 ::ₘ u i ::ₘ 0) (by simp; omega)
  have hc := G.diff (u 0) 0 (u i ::ₘ 0) (by simp)
  simp only [cell, fac, seg, node, Nat.sub_self, Nat.zero_sub, target, slope,
    sub_zero, mul_one, Multiset.cons_swap, hr] at ha hb hc hn ⊢
  linear_combination -ha - hn + (u 0-u 0*r)*hb + hc

theorem combine (i a n : ℕ) (r : R) (h : n+1 ≤ d)
    (hr : node u (a+1+n) = node u a * r) :
    (1-r)*cell G u i a (n+1) =
      cell G u i (a+1) n - r*cell G u i a n := by
  have hh := G.diff (node u (a+1+n)) (node u a)
      (0 ::ₘ u i ::ₘ seg u (a+1) n) (by simp; omega)
  unfold cell
  rw [fac, seg, fac_end u (a+1) n, seg_end u (a+1) n, fac, seg]
  simp only [hr, Multiset.cons_swap] at hh ⊢
  linear_combination -(node u a*r*fac u (a+1) n)*hh

end Varona
end

/-! ## Varona.Construction -/
section
namespace Varona
open MvPolynomial
noncomputable section
variable {R : Type} [CommRing R] {d : ℕ}

def ratios (j : ℕ) : ℕ → P
 | 0 => 1
 | n+1 => X j * ratios (j+1) n

def steps (W : ℕ → P) (j : ℕ) : ℕ → P
 | 0 => 0
 | n+1 => W j + X j * steps W (j+1) n

def ratio (j k : ℕ) := ratios j (k-j)

/-- Fraction-free extrapolation, using geometric inverses at precision m.
    The input W contains only the steps preceding i. -/
def raw (W : ℕ → P) (i m : ℕ) : ℕ → ℕ → P
 | 0, a => solve m (ratio (a-1) i) (steps W (a-1) (i-(a-1)))
 | n+1, a =>
    if a=0 ∧ n=0 then
      let s := raw W i m n a
      let r := ratio 0 i
      solve m r ((1-r)*s + (s-1))
    else
      let r := ratio (a-1) (a+n)
      solve m r (raw W i m n (a+1) - r*raw W i m n a)

structure Prefix (G : Table R d) (u t : ℕ → R) (W : ℕ → P) (i : ℕ) : Prop where
  chain : ∀ j, j < i → u (j+1) = u j * t j
  move : ∀ j, j < i → val G (u j) - val G (u (j+1)) = u j * ev t (W j)
  reg : ∀ j, j < i → IsLeftRegular (u j)

variable {G : Table R d} {u t : ℕ → R} {W : ℕ → P} {i : ℕ}

theorem telescope (H : Prefix G u t W i) (j n : ℕ) (hj : j+n ≤ i) :
    u (j+n) = u j * ev t (ratios j n) ∧
    val G (u j) - val G (u (j+n)) = u j * ev t (steps W j n) := by
  induction n generalizing j with
  | zero => simp [ratios, steps]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (j+1) (by omega)
    rw [show j+(n+1)=j+1+n by omega, ratios, steps, map_add, map_mul, map_mul, evalX]
    rw [H.chain j (by omega)] at a b
    constructor
    · rw [a, mul_assoc]
    · have hm := H.move j (by omega)
      rw [H.chain j (by omega)] at hm
      linear_combination hm + b

theorem ratio_spec (H : Prefix G u t W i) (small : ∀ j, u 0 ∣ t j)
    (j k : ℕ) (hj : j < k) (hk : k ≤ i) :
    u k = u j * ev t (ratio j k) ∧ u 0 ∣ ev t (ratio j k) := by
  constructor
  · have a := (telescope H j (k-j) (by omega)).1
    rwa [Nat.add_sub_of_le hj.le] at a
  · unfold ratio
    rw [show k-j=(k-j-1)+1 by omega, ratios, map_mul, evalX]
    exact dvd_mul_of_dvd_left (small j) _

theorem raw_spec (H : Prefix G u t W i) (small : ∀ j, u 0 ∣ t j)
    (hn : slope G (u 0) (u 0) = 1) (hi : 0 < i) (hd : i ≤ d)
    (m n a : ℕ) (ha : a+n ≤ i) :
    u 0 ^ m ∣ ev t (raw W i m n a) - cell G u i a n := by
  induction n generalizing a with
  | zero =>
    have hj : a-1 < i := by omega
    obtain ⟨hr,hs⟩ := ratio_spec H small (a-1) i hj le_rfl
    rw [raw, single, node]
    apply solve_spec _ _ _ _ _ _ hs
    have hh := (telescope H (a-1) (i-(a-1)) (by omega)).2
    rw [Nat.add_sub_of_le hj.le, sec] at hh
    have he : ev t (steps W (a-1) (i-(a-1))) =
        (1 - ev t (ratio (a-1) i)) * slope G (u (a-1)) (u i) := by
      apply H.reg _ hj
      change u (a-1) * _ = u (a-1) * _
      rw [← hh]
      linear_combination -slope G (u (a-1)) (u i) * hr
    rw [he, sub_self]; exact dvd_zero _
  | succ n ih =>
    rw [raw]
    split
    · next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨hr,hs⟩ := ratio_spec H small 0 i hi le_rfl
      apply solve_spec _ _ _ _ _ _ hs
      rw [repeated G u (by omega) i _ hr hn, map_add, map_mul, map_sub, map_one, map_sub, map_one]
      have h := ih 0 (by omega)
      convert dvd_mul_of_dvd_right h (2 - ev t (ratio 0 i)) using 1
      ring
    · next ne =>
      obtain ⟨hr,hs⟩ := ratio_spec H small (a-1) (a+n) (by omega) (by omega)
      apply solve_spec _ _ _ _ _ _ hs
      have hh : node u (a+1+n) = node u a * ev t (ratio (a-1) (a+n)) := by
        unfold node
        rwa [show a+1+n-1=a+n by omega]
      rw [combine G u i a n _ (by omega) hh, map_sub, map_mul]
      convert dvd_sub (ih (a+1) (by omega))
        (dvd_mul_of_dvd_right (ih a (by omega)) (ev t (ratio (a-1) (a+n)))) using 1
      ring

end
end Varona
end

/-! ## Varona.Existence -/
section
namespace Varona
noncomputable section

/-- Sufficient local data for choosing the ith correction, independent of the next residual. -/
def GoodAt (W : ℕ → P) (i : ℕ) : Prop :=
  Low (2^i) (W i) ∧ ∀ {R : Type} [CommRing R] {d : ℕ} (G : Table R d)
    (u t : ℕ → R), i ≤ d → Prefix G u t W i → slope G (u 0) (u 0) = 1 →
    (∀ j, j < i → u 0 ^ (2^j : ℕ) ∣ t j) →
    u 0 ^ (2^i : ℕ) ∣ ev t (W i) - target G (u i)

variable {R : Type} [CommRing R] {d i : ℕ} {G : Table R d}
  {W : ℕ → P} {u t : ℕ → R}

theorem size_data (H : Prefix G u t W i)
    (ht : ∀ j, j < i → u 0 ^ (2^j : ℕ) ∣ t j) :
    u 0 ^ (2^i : ℕ) ∣ u i ∧ u 0 ^ (2^i : ℕ) ∣ fac u 0 (i+1) := by
  induction i with
  | zero => simp [fac,node]
  | succ i ih =>
    obtain ⟨hu,hf⟩ := ih ⟨fun j hj => H.chain j (by omega),fun j hj => H.move j (by omega),
      fun j hj => H.reg j (by omega)⟩ (fun j hj => ht j (by omega))
    rw [H.chain i (by omega), fac_end, pow_succ, mul_two, pow_add]
    simp only [node, zero_add, Nat.add_sub_cancel]
    exact ⟨mul_dvd_mul hu (ht i (by omega)), mul_dvd_mul (dvd_neg.mpr hu) hf⟩

theorem upgrade (W : ℕ → P) (i : ℕ) (hi : 0 < i)
    (prev : ∀ j, j < i → Low (2^j) (W j)) :
    let V := Function.update W i (cut (raw W i (2^i) i 0) (2^i))
    GoodAt V i := by
  intro V
  have he : V i = cut (raw W i (2^i) i 0) (2^i) := Function.update_self ..
  refine ⟨by rw [he]; exact (cut_spec ..).1, ?_⟩
  intro A inst d G u t hd H hn ht
  let s := fun j => if j < i then t j else 0
  have eq : ∀ j, j < i → s j = t j := fun j hj => if_pos hj
  have same : ∀ j, j ≤ i → ∀ k, 2^k < (2:ℕ)^j → s k = t k := by
    intro j hj k hk
    apply eq
    by_contra hb
    exact (not_le_of_gt hk) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : ∀ j, u 0 ^ (2^j : ℕ) ∣ s j := by
    intro j
    by_cases hj : j < i
    · rw [eq j hj]; exact ht j hj
    · simp [s,hj]
  have HW : Prefix G u s W i := by
    refine ⟨fun j hj => by rw [eq j hj]; exact H.chain _ hj, ?_, H.reg⟩
    intro j hj
    rw [H.move j hj, (prev j hj).congr (same j hj.le)]
    simp [V, Function.update_of_ne hj.ne]
  have sm : ∀ j, u 0 ∣ s j :=
    fun j => dvd_trans (dvd_pow_self _ (by positivity : (2:ℕ)^j ≠ 0)) (hs j)
  have a := raw_spec HW sm hn hi hd (2^i) i 0 (by omega)
  have b := (cut_spec (raw W i (2^i) i 0) (2^i)).2 (u 0) s hs
  have c := dvd_mul_of_dvd_left (size_data H ht).2
    (G.dd (0 ::ₘ u i ::ₘ seg u 0 (i+1)))
  rw [he, ← (cut_spec _ _).1.congr (same i le_rfl)]
  convert dvd_sub (dvd_sub a b) c using 1
  unfold cell
  ring

theorem weights (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ ∀ i, i ≤ d → GoodAt W i := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, rfl, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    refine ⟨by simpa using (Low.const (m:=1) 1 (by decide)), ?_⟩
    intro R inst d G u t hd H hn ht
    rw [map_one, ← hn, pow_zero, pow_one, slope, target, slope,
      G.diff _ _ _ (by simp), sub_zero]
    exact dvd_mul_right _ _
  | succ d ih =>
    obtain ⟨W,h0,hw⟩ := ih
    let V := Function.update W (d+1) (cut (raw W (d+1) (2^(d+1)) (d+1) 0) (2^(d+1)))
    have eq (j : ℕ) (hj : j ≤ d) : V j = W j :=
      Function.update_of_ne (by omega) _ _
    refine ⟨V,(eq 0 (by omega)).trans h0, ?_⟩
    intro i hi
    by_cases hz : i = d+1
    · subst i; exact upgrade W (d+1) (by omega) (fun j hj => (hw j (by omega)).1)
    have h := hw i (by omega)
    refine ⟨by rw [eq i (by omega)]; exact h.1, ?_⟩
    intro A inst D G u t hd H hn ht
    rw [eq i (by omega)]
    exact h.2 G u t hd ⟨H.chain, fun j hj => by rw [← eq j (by omega)]; exact H.move j hj,
      H.reg⟩ hn ht

/-- A nonterminated run. Units allow conversion between value and residual.
    No hypothesis here asserts any convergence order. -/
structure Run (G : Table R d) (u t : ℕ → R) (W : ℕ → P) : Prop
    extends Prefix G u t W (d+1) where
  start : slope G (u 0) (u 0) = 1
  invertible : ∀ j, j ≤ d+1 → IsUnit (target G (u j))

theorem ratios_order (H : Run G u t W) (hw : ∀ j, j ≤ d → GoodAt W j)
    (i : ℕ) (hi : i ≤ d) : u 0 ^ (2^i : ℕ) ∣ t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have H' : Prefix G u t W i := ⟨fun j hj => H.chain j (by omega),
      fun j hj => H.move j (by omega), fun j hj => H.reg j (by omega)⟩
    have h := (hw i hi).2 G u t hi H' H.start (fun j hj => ih j hj (by omega))
    have step : ev t (W i) - target G (u i) = -(t i * target G (u (i+1))) := by
      apply H.reg i (by omega)
      change u i * _ = u i * _
      have hnext := atRoot G (u (i+1))
      rw [H.chain i (by omega)] at hnext
      have move := H.move i (by omega)
      rw [H.chain i (by omega)] at move
      rw [H.chain i (by omega)]
      linear_combination -move + atRoot G (u i) - hnext
    rw [step, dvd_neg, (H.invertible _ (by omega)).dvd_mul_right] at h
    exact h

theorem integer_order (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → GoodAt W j) ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧
      ∀ {A : Type} [CommRing A] (T : Table A d) (v s : ℕ → A), Run T v s W →
      (∀ j, j ≤ d → v 0 ^ (2^j : ℕ) ∣ s j) ∧
      v 0 ^ (2^(d+1) : ℕ) ∣ v (d+1) ∧
      v 0 ^ (2^(d+1) : ℕ) ∣ val T (v (d+1)) - val T 0 := by
  obtain ⟨V,h0,hV⟩ := weights d
  refine ⟨V,h0,hV,fun j hj => (hV j hj).1, ?_⟩
  intro A inst T v s H
  have h := ratios_order H hV
  have hb := (size_data H.toPrefix (fun j hj => h j (by omega))).1
  rw [atRoot]
  exact ⟨h,hb,dvd_mul_of_dvd_left hb _⟩

end
end Varona
end

/-! ## Varona.Jet -/
section
/- Divided differences of actual polynomials, built directly in Newton form.
   J.dd 0 is fixed to 0. No degree or smoothness oracle is needed. -/
namespace Varona
noncomputable section
structure Jet (R : Type) [CommRing R] where
  dd : Multiset R → R
  nil : dd 0 = 0
  diff : ∀ (x y : R) (s : Multiset R),
    dd (x ::ₘ s) - dd (y ::ₘ s) = (x-y)*dd (x ::ₘ y ::ₘ s)
namespace Jet
variable {R : Type} [CommRing R] (J : Jet R)
def table (d : ℕ) : Table R d := ⟨J.dd,fun x y s _ => J.diff x y s⟩
def atPt (x : R) := J.dd (x ::ₘ 0)
def diag (x : R) := J.dd (x ::ₘ x ::ₘ 0)

def oneJ (R : Type) [CommRing R] : Jet R where
  dd s := if s.card = 1 then 1 else 0
  nil := by simp
  diff := by intro x y s; simp only [Multiset.card_cons]; simp

def mix (K : Jet R) (c : R) : Jet R where
  dd s := J.dd s + c * K.dd s
  nil := by simp [J.nil,K.nil]
  diff := by
    intro x y s
    linear_combination J.diff x y s + c*K.diff x y s

def shiftDD (a : R) (s : Multiset R) : R :=
  Multiset.recOn (C:=fun _ => R) s 0
    (fun x l _ => (x-a)*J.dd (x ::ₘ l) + J.dd l) (by
      intro x y l _
      apply heq_of_eq
      
      rw [Multiset.cons_swap y x]
      linear_combination -J.diff x y l)

@[simp] theorem shift_cons (a x : R) (s : Multiset R) :
    J.shiftDD a (x ::ₘ s) = (x-a)*J.dd (x ::ₘ s) + J.dd s := by
  unfold shiftDD
  rw [Multiset.recOn_cons]

def shift (a : R) : Jet R where
  dd := J.shiftDD a
  nil := by simp [shiftDD]
  diff := by
    intro x y s
    simp only [shift_cons]
    linear_combination (x-a)*J.diff x y s

@[simp] theorem shift_pt (a x : R) : (J.shift a).atPt x = (x-a)*J.atPt x := by
  simp only [shift,atPt,shift_cons,J.nil,add_zero]
@[simp] theorem shift_diag (a x : R) :
    (J.shift a).diag x = (x-a)*J.diag x + J.atPt x := by
  simp [shift,diag,atPt]
@[simp] theorem mix_pt (K : Jet R) (a x : R) :
    (J.mix K a).atPt x = J.atPt x + a*K.atPt x := rfl
@[simp] theorem mix_diag (K : Jet R) (a x : R) :
    (J.mix K a).diag x = J.diag x + a*K.diag x := rfl
@[simp] theorem one_pt (x : R) : (oneJ R).atPt x = 1 := by simp [atPt,oneJ]
@[simp] theorem one_diag (x : R) : (oneJ R).diag x = 0 := by simp [diag,oneJ]

def vanish (u : ℕ → R) : ℕ → Jet R
 | 0 => ((oneJ R).shift (u 0)).shift (u 0)
 | n+1 => (vanish u n).shift (u (n+1))

theorem vanish_pt (u : ℕ → R) (i j : ℕ) (h : j ≤ i) :
    (vanish u i).atPt (u j) = 0 := by
  induction i with
  | zero => have : j = 0 := by omega
            simp [this,vanish]
  | succ i ih =>
    by_cases hj : j = i+1
    · simp [hj,vanish]
    · rw [vanish,shift_pt,ih (by omega),mul_zero]

theorem vanish_diag (u : ℕ → R) (i : ℕ) :
    (vanish u i).diag (u 0) = 0 := by
  induction i with
  | zero => simp [vanish]
  | succ i ih => rw [vanish,shift_diag,ih,vanish_pt _ _ _ (by omega),mul_zero,add_zero]
end Jet
end
end Varona
end

/-! ## Family -/
section
namespace Varona.Cx
noncomputable section
open MvPolynomial
variable {I : Type} {d : ℕ}

def bounded (I : Type) : Subring (I → ℂ) where
  carrier := {f | ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M}
  one_mem' := ⟨1,by intro i; simp⟩
  zero_mem' := ⟨0,by intro i; simp⟩
  add_mem' := by
    rintro a b ⟨M,h⟩ ⟨N,k⟩
    exact ⟨M+N,fun i => (norm_add_le _ _).trans (add_le_add (h i) (k i))⟩
  neg_mem' := by
    rintro a ⟨M,h⟩
    exact ⟨M,fun i => by simpa using h i⟩
  mul_mem' := by
    rintro a b ⟨M,h⟩ ⟨N,k⟩
    refine ⟨M*N,fun i => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (h i) (k i) (norm_nonneg _) ((norm_nonneg _).trans (h i))

abbrev B (I : Type) := ↥(bounded I)
def pt (x : I) : B I →+* ℂ :=
  (Pi.evalRingHom (fun _ : I => ℂ) x).comp (bounded I).subtype

theorem point_ext {a b : B I} (h : ∀ x, pt x a = pt x b) : a = b :=
  Subtype.ext (funext h)

theorem point_bound (a : B I) : ∃ M : ℝ, ∀ x, ‖pt x a‖ ≤ M := a.property

theorem point_eval (x : I) (t : ℕ → B I) (p : P) :
    pt x (ev t p) = ev (fun k => pt x (t k)) p := by
  rw [ev, map_eval₂Hom]
  exact eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem common_bound (s : Multiset (B I)) :
    ∃ M : ℝ, ∀ x, ∀ z ∈ s.map (pt x), ‖z‖ ≤ M := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨M,h⟩ := ih
    obtain ⟨N,k⟩ := point_bound a
    refine ⟨max M N, ?_⟩
    intro x z hz
    rw [Multiset.map_cons, Multiset.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_max_of_le_right (k x)
    · exact le_max_of_le_left (h x z hz)

theorem point_order (a b : B I) (n : ℕ) (h : a^n ∣ b) :
    ∃ K : ℝ, ∀ x, ‖pt x b‖ ≤ K * ‖pt x a‖^n := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨K,k⟩ := point_bound q
  refine ⟨K,fun x => ?_⟩
  rw [map_mul,map_pow,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (k x) (by positivity)
end
end Varona.Cx
namespace Varona.Cx
noncomputable section
variable {I : Type} {d : ℕ} {W : ℕ → P}

def Supports (p : P) (i : ℕ) := ∀ t s : ℕ → ℂ, (∀ j, j < i → t j = s j) → ev t p = ev s p

theorem support_of_low {i : ℕ} {p : P} (h : Low (2^i) p) : Supports p i := by
  intro t s he
  refine h.congr (fun j hj => he j ?_)
  by_contra hb
  exact (not_le_of_gt hj) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The family index may be the starting point. The complex ratios themselves
    have no boundedness hypothesis. The code constructs bounded lifts. -/
structure Samples (T : Table (B I) d) (u : ℕ → B I) (t : I → ℕ → ℂ)
    (W : ℕ → P) : Prop where
  nz : ∀ j, j ≤ d → ∀ x, pt x (u j) ≠ 0
  next : ∀ j, j ≤ d → ∀ x, pt x (u (j+1)) = pt x (u j)*t x j
  move : ∀ j, j ≤ d → ∀ x, pt x (val T (u j) - val T (u (j+1))) =
    pt x (u j)*ev (t x) (W j)
  start : slope T (u 0) (u 0) = 1
  inv : ∀ j, j ≤ d+1 → IsUnit (target T (u j))

variable {T : Table (B I) d} {u : ℕ → B I} {t : I → ℕ → ℂ}

theorem lift_ratios (S : Samples T u t W) (low : ∀ j, j ≤ d → Low (2^j) (W j))
    (i : ℕ) (hi : i ≤ d+1) : ∃ r : ℕ → B I, ∀ j, j < i → ∀ x, pt x (r j) = t x j := by
  induction i with
  | zero => exact ⟨0,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := (S.inv (i+1) hi).exists_right_inv
    let a := (target T (u i) - ev r (W i)) * b
    refine ⟨Function.update r i a, ?_⟩
    intro j hj x
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      have hv : u i * a = u (i+1) := by
        have hm : val T (u i) - val T (u (i+1)) = u i * ev r (W i) := by
          apply point_ext
          intro y
          rw [S.move _ (by omega), map_mul, point_eval]
          rw [support_of_low (low i (by omega)) _ (t y) (fun k hk => hr k hk y)]
        have he : u i * (target T (u i) - ev r (W i)) =
            u (i+1) * target T (u (i+1)) := by
          linear_combination hm - atRoot T (u i) + atRoot T (u (i+1))
        rw [show a = _ from rfl, ← mul_assoc, he, mul_assoc, hb, mul_one]
      apply mul_left_cancel₀ (S.nz i (by omega) x)
      rw [← map_mul, hv, S.next _ (by omega)]
    · rw [Function.update_of_ne h]
      exact hr _ (by omega) x

theorem makeRun (S : Samples T u t W) (low : ∀ j, j ≤ d → Low (2^j) (W j)) :
    ∃ r : ℕ → B I, Run T u r W := by
  obtain ⟨r,hr⟩ := lift_ratios S low (d+1) le_rfl
  refine ⟨r, ⟨⟨?_,?_,?_⟩,S.start,S.inv⟩⟩
  · intro j hj
    apply point_ext
    intro x
    rw [map_mul, hr _ hj, S.next _ (by omega)]
  · intro j hj
    apply point_ext
    intro x
    rw [S.move _ (by omega),map_mul,point_eval]
    rw [support_of_low (low j (by omega)) _ (t x) (fun k hk => hr k (by omega) x)]
  · intro j hj a b hab
    apply point_ext
    intro x
    exact mul_left_cancel₀ (S.nz j (by omega) x) (by rw [← map_mul, ← map_mul]; exact congrArg (pt x) hab)


end
end Varona.Cx
end

/-! ## Disk -/
section
noncomputable section
namespace Varona.Cx
open Metric Filter Topology
variable {I : Type} {r : ℝ} {a : B I} {F : I → ℂ → ℂ}

/-- Each member of a family is holomorphic on the same closed disk and
the entire family has one bound there. -/
structure Disk (F : I → ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  hol : ∀ i, DifferentiableOn ℂ (F i) (closedBall 0 r)
  bd : ∃ K : ℝ, ∀ i, ∀ z ∈ closedBall (0:ℂ) r, ‖F i z‖ ≤ K

def innerNode (a : B I) (r : ℝ) := ∀ i, ‖pt i a‖ ≤ r/2

theorem interior (hr : 0 < r) (ha : innerNode a r) (i : I) :
    closedBall (0:ℂ) r ∈ 𝓝 (pt i a) := by
  apply closedBall_mem_nhds_of_mem
  rw [mem_ball,dist_zero_right]
  exact lt_of_le_of_lt (ha i) (half_lt_self hr)

def dropNode (F : I → ℂ → ℂ) (a : B I) (i : I) := dslope (F i) (pt i a)

theorem dropDisk (h : Disk F r) (ha : innerNode a r) : Disk (dropNode F a) r := by
  have hd : ∀ i, DifferentiableOn ℂ (dropNode F a i) (closedBall 0 r) :=
    fun i => (Complex.differentiableOn_dslope (interior h.pos ha i)).mpr (h.hol i)
  obtain ⟨K,hK⟩ := h.bd
  refine ⟨h.pos,hd,(2*K)/(r/2),?_⟩
  intro i x hx
  have hc : DiffContOnCl ℂ (dropNode F a i) (ball 0 r) :=
    DifferentiableOn.diffContOnCl (by rw [closure_ball _ h.pos.ne']; exact hd i)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_
    (by rw [closure_ball _ h.pos.ne']; exact hx)
  rw [frontier_ball _ h.pos.ne']
  intro z hz
  have ez : ‖z‖ = r := by simpa [mem_sphere] using hz
  have gap : r/2 ≤ ‖z - pt i a‖ := by
    linarith [norm_sub_norm_le z (pt i a), ha i]
  have ne : z ≠ pt i a := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos h.pos).trans_le gap))
  unfold dropNode
  rw [dslope_of_ne _ ne,slope_def_field,norm_div]
  have hi := hK i _ (mem_of_mem_nhds (interior h.pos ha i))
  have hj := hK i z (by simpa [mem_closedBall] using ez.le)
  exact div_le_div₀ (by linarith [norm_nonneg (F i z)]) (by linarith [norm_sub_le (F i z) (F i (pt i a))])
    (half_pos h.pos) gap

def value (h : Disk F r) (ha : innerNode a r) : B I :=
  ⟨fun i => F i (pt i a), by
    obtain ⟨K,hK⟩ := h.bd
    exact ⟨K,fun i => hK i _ (mem_of_mem_nhds (interior h.pos ha i))⟩⟩

def step (h : Disk F r) (ha : innerNode a r) (J : Jet (B I)) :=
  (J.shift a).mix (Jet.oneJ _) (value h ha)

def Fits (F : I → ℂ → ℂ) (J : Jet (B I)) (x : B I) :=
  ∀ i, pt i (J.atPt x) = F i (pt i x) ∧ pt i (J.diag x) = deriv (F i) (pt i x)

theorem step_val (h : Disk F r) (ha : innerNode a r) (J : Jet (B I)) (i : I) :
    pt i ((step h ha J).atPt a) = F i (pt i a) := by
  simp [step]
  rfl

theorem step_self (h : Disk F r) (ha : innerNode a r) (J : Jet (B I)) :
    Fits F (step h ha (step (dropDisk h ha) ha J)) a := by
  intro i
  refine ⟨step_val ..,?_⟩
  simp only [step, Jet.mix_diag,Jet.shift_diag,sub_self,zero_mul,zero_add,Jet.one_diag,
    mul_zero,add_zero]
  change pt i ((step (dropDisk h ha) ha J).atPt a) = _
  rw [step_val,dropNode,dslope_same]

theorem step_old (h : Disk F r) (ha : innerNode a r) {J : Jet (B I)} {x : B I}
    (hx : innerNode x r) (hj : Fits (dropNode F a) J x) : Fits F (step h ha J) x := by
  intro i
  have idn : (fun z => (z-pt i a)*dropNode F a i z + F i (pt i a)) = F i := by
    funext z
    unfold dropNode
    rw [← smul_eq_mul,sub_smul_dslope,sub_add_cancel]
  have hd := ((dropDisk h ha).hol i).differentiableAt (interior h.pos hx i)
  have he := (((hasDerivAt_id' (pt i x)).sub_const (pt i a)).mul hd.hasDerivAt).add_const (F i (pt i a))
  simp only [Pi.mul_apply, idn] at he
  simp only [step, Jet.mix_pt,Jet.mix_diag,Jet.one_pt,Jet.one_diag,Jet.shift_pt,
    Jet.shift_diag,map_add,map_mul,map_sub,map_one,map_zero,mul_one,mul_zero,
    add_zero,(hj i).1,(hj i).2]
  refine ⟨congrFun idn _,?_⟩
  rw [he.deriv,one_mul,add_comm]
  
theorem interpolate (l : List (B I)) (h : Disk F r) (hl : ∀ x ∈ l, innerNode x r) :
    ∃ J : Jet (B I), ∀ x ∈ l, Fits F J x := by
  induction l generalizing F with
  | nil => exact ⟨Jet.oneJ _,by simp⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨ha,ht⟩ := hl
    have h' := dropDisk h ha
    obtain ⟨J,hJ⟩ := ih (dropDisk h' ha) ht
    refine ⟨step h ha (step h' ha J),?_⟩
    rw [List.forall_mem_cons]
    exact ⟨step_self h ha J,fun x hx => step_old h ha (ht _ hx)
      (step_old h' ha (ht _ hx) (hJ x hx))⟩
end Varona.Cx
end
end

/-! ## Cycle -/
section
namespace Varona.Cx
noncomputable section
open Filter Topology MvPolynomial
open Metric
structure Branch (d : ℕ) where
  fn : ℂ → ℂ
  rad : ℝ
  pos : 0 < rad
  holo : DifferentiableOn ℂ fn (closedBall 0 rad)

def val {d : ℕ} (G : Branch d) := G.fn
def slope {d : ℕ} (G : Branch d) (x y : ℂ) := dslope G.fn x y
def target {d : ℕ} (G : Branch d) (x : ℂ) := slope G 0 x
theorem atRoot {d : ℕ} (G : Branch d) (x : ℂ) :
    val G x - val G 0 = x * target G x := by
  simpa only [val, target, slope, sub_zero,smul_eq_mul] using (sub_smul_dslope G.fn 0 x).symm

variable {d : ℕ} (f : ℂ → ℂ) (G : Branch d) (W : ℕ → P)

/-- Local inverse data, with derivatives understood in mathlib's ordinary sense. -/
structure Chart : Prop where
  root : f (val G 0) = 0
  derivable : DifferentiableAt ℂ f (val G 0)
  simple : deriv f (val G 0) ≠ 0
  dc : ContinuousAt (deriv f) (val G 0)
  left : ∀ᶠ z in 𝓝 (val G 0), val G (f z) = z
  normalization : ∀ᶠ z in 𝓝 (val G 0), deriv f z * slope G (f z) (f z) = 1
  sc : ContinuousAt (target G) 0















/-- Continuous extension of the ratios used only in the proof. -/
def auxAt (a : ℂ) : ℕ → State
  | 0 => (a, fun _ => 0)
  | i+1 =>
    let s := auxAt a i
    let y := stepPoint f W a i s
    let r := (target G (f s.1) - (deriv f a)⁻¹ * ev s.2 (W i)) / target G (f y)
    (y, Function.update s.2 i r)

theorem ceval {a : ℂ} (t : ℂ → ℕ → ℂ) (p : P)
    (ht : ∀ j, ContinuousAt (fun z => t z j) a) :
    ContinuousAt (fun z => ev (t z) p) a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂Hom_C]; exact continuousAt_const
  | add p q x y => simp only [map_add]; exact x.add y
  | mul_X p j x => simp only [map_mul,evalX]; exact x.mul (ht j)

variable {G f} (C : Chart f G)
include C
theorem slope_zero : target G 0 ≠ 0 := by
  have h := C.normalization.self_of_nhds
  rw [C.root] at h
  exact right_ne_zero_of_mul_eq_one h

theorem aux_properties (i : ℕ) :
    let a := val G 0
    (auxAt f G W a i).1 = a ∧
    ContinuousAt (fun z => (auxAt f G W z i).1) a ∧
    ∀ j, ContinuousAt (fun z => (auxAt f G W z i).2 j) a := by
  induction i with
  | zero => exact ⟨rfl,continuousAt_id,fun _ => continuousAt_const⟩
  | succ i ih =>
    let a := val G 0
    let s := fun z => auxAt f G W z i
    let y := fun z => stepPoint f W z i (s z)
    obtain ⟨h0,h1,h2⟩ := ih
    have hh : y a = a := by
      simp only [y,stepPoint,s,a,h0,C.root,zero_mul,sub_zero]
    have cf := C.derivable.continuousAt
    have fs : ContinuousAt (fun z => f (s z).1) a :=
      ContinuousAt.comp (f:=fun z => (s z).1) (g:=f) (by change ContinuousAt f (s a).1; simpa [s,a,h0]) h1
    have ce := ceval (fun z => (s z).2) (W i) h2
    have ci := C.dc.inv₀ C.simple
    have cy : ContinuousAt y a := h1.sub ((fs.mul ci).mul ce)
    have fy : ContinuousAt (fun z => f (y z)) a := ContinuousAt.comp (by rw [hh]; exact cf) cy
    have hy : f (y a) = 0 := by rw [hh]; exact C.root
    have hs : f (s a).1 = 0 := by simp [a,s,h0,C.root]
    have ct := ContinuousAt.comp (g:=target G) (by rw [hs]; exact C.sc) fs
    have cu := ContinuousAt.comp (g:=target G) (by rw [hy]; exact C.sc) fy
    refine ⟨hh,cy,?_⟩
    intro j
    simp only [auxAt]
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      exact (ct.sub (ci.mul ce)).div cu (by change target G (f (y a)) ≠ 0; rw [hy]; exact slope_zero C)
    · simp only [Function.update_of_ne hj]
      exact h2 j

end
end Varona.Cx

namespace Varona.Cx
noncomputable section
open Filter Topology
variable {d : ℕ} (f : ℂ → ℂ) (G : Branch d) (W : ℕ → P)

abbrev U (z : ℂ) (j : ℕ) := f (auxAt f G W z j).1
abbrev Q (z : ℂ) := (auxAt f G W z (d+1)).2

structure Safe (z : ℂ) : Prop where
  normal : deriv f z * slope G (f z) (f z) = 1
  din : ‖deriv f z‖ ≤ ‖deriv f (val G 0)‖ + 1
  dinv : ‖(deriv f z)⁻¹‖ ≤ ‖(deriv f (val G 0))⁻¹‖ + 1
  coord : ∀ j, j ≤ d+1 → val G (U f G W z j) = (auxAt f G W z j).1
  small : ∀ j, j ≤ d+1 → ‖U f G W z j‖ ≤ G.rad / 2
  nz : ∀ j, j ≤ d+1 → target G (U f G W z j) ≠ 0
  bnd : ∀ j, j ≤ d+1 → ‖(target G (U f G W z j))⁻¹‖ ≤ ‖(target G 0)⁻¹‖ + 1

variable {f G}

theorem close_bound {g : ℂ → ℂ} {a : ℂ} (h : ContinuousAt g a) :
    ∀ᶠ z in 𝓝 a, ‖g z‖ ≤ ‖g a‖ + 1 :=
  (h.norm.eventually_lt continuousAt_const (by linarith : ‖g a‖ < ‖g a‖+1)).mono
    (fun _ hx => hx.le)

theorem eventually_safe (C : Chart f G) : ∀ᶠ z in 𝓝 (val G 0), Safe f G W z := by
  let a := val G 0
  have prop : ∀ᶠ z in 𝓝 a, ∀ j ∈ Set.Iic (d+1),
      val G (U f G W z j) = (auxAt f G W z j).1 ∧ ‖U f G W z j‖ ≤ G.rad / 2 ∧
      target G (U f G W z j) ≠ 0 ∧
      ‖(target G (U f G W z j))⁻¹‖ ≤ ‖(target G 0)⁻¹‖ + 1 := by
    apply (eventually_all_finite (Set.finite_Iic _)).mpr
    intro j _
    obtain ⟨ha,hc,_⟩ := aux_properties W C j
    have hu : ContinuousAt (fun z => U f G W z j) a :=
      ContinuousAt.comp (f:=fun z => (auxAt f G W z j).1) (g:=f)
        (by dsimp [a]; rw [ha]; exact C.derivable.continuousAt) hc
    have hz : U f G W a j = 0 := by unfold U a; rw [ha,C.root]
    have ht := ContinuousAt.comp (g:=target G) (by rw [hz]; exact C.sc) hu
    have hs : target G (U f G W a j) ≠ 0 := hz.symm ▸ slope_zero C
    have he := hc.tendsto.eventually (show ∀ᶠ y in 𝓝 (auxAt f G W (val G 0) j).1,
        val G (f y) = y by rw [ha]; exact C.left)
    have tiny : ∀ᶠ z in 𝓝 a, ‖U f G W z j‖ < G.rad / 2 :=
      hu.norm.eventually_lt continuousAt_const (by rw [hz,norm_zero]; exact half_pos G.pos)
    filter_upwards [he,tiny,ht.eventually_ne hs,close_bound (ht.inv₀ hs)] with z hz1 hz2 hz3 hz4
    exact ⟨hz1,hz2.le,hz3,by simpa [hz] using hz4⟩
  filter_upwards [C.normalization, close_bound C.dc, close_bound (C.dc.inv₀ C.simple), prop]
    with z hn hb hi hp
  exact ⟨hn,hb,hi,fun j h => (hp j h).1,fun j h => (hp j h).2.1,
    fun j h => (hp j h).2.2.1,fun j h => (hp j h).2.2.2⟩

variable {W} {z : ℂ}

theorem stable (j m n : ℕ) (h : j < m) (hm : m ≤ n) :
    (auxAt f G W z n).2 j = (auxAt f G W z m).2 j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : m=n+1
    · rw [hn]
    · simp only [auxAt,Function.update_of_ne (by omega : j ≠ n)]
      exact ih (by omega)

theorem update_actual (S : Safe f G W z) (i : ℕ) (hi : i ≤ d) :
    U f G W z (i+1) = U f G W z i * (auxAt f G W z (i+1)).2 i := by
  let v := U f G W z (i+1)
  let u := U f G W z i
  let w := ev (auxAt f G W z i).2 (W i)
  have he : val G v = val G u - u * (deriv f z)⁻¹ * w := by
    unfold v u
    rw [S.coord _ (by omega), S.coord _ (by omega)]
    rfl
  change v = u * (Function.update (auxAt f G W z i).2 i ((target G u - (deriv f z)⁻¹*w) / target G v) i)
  rw [Function.update_self, ← mul_div_assoc]
  apply (eq_div_iff (S.nz _ (by omega) : target G v ≠ 0)).2
  linear_combination he - atRoot G v + atRoot G u

theorem literal (S : Safe f G W z) (n : ℕ) (hn : n ≤ d+1) :
    runAt f W z n = auxAt f G W z n ∨
    ((runAt f W z n).1 = (auxAt f G W z n).1 ∧ U f G W z n = 0) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have hu := update_actual S n (by omega)
    by_cases hz : U f G W z n = 0
    · have he := (ih (by omega)).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
      refine Or.inr ⟨?_,by rw [hu,hz,zero_mul]⟩
      unfold U at hz
      simp only [runAt,auxAt,stepPoint,he,hz,zero_mul,sub_zero]
    · have he := (ih (by omega)).resolve_right (fun k => hz k.2)
      left
      apply Prod.ext
      · rw [runAt,auxAt,he]
      · have ht := (div_eq_iff hz).mpr (hu.trans (mul_comm ..))
        simp only [U,auxAt,Function.update_self] at ht
        simp only [runAt,auxAt,he,ht]

end
end Varona.Cx
end

/-! ## Assembly -/
section
namespace Varona.Cx
noncomputable section
open Filter Topology
variable {d : ℕ} (f : ℂ → ℂ) (G : Branch d) (W : ℕ → P)

/-- Keep nonterminal starts. Roots reached earlier are dealt with separately. -/
def Live := {z : ℂ // Safe f G W z ∧ ∀ j, j ≤ d → U f G W z j ≠ 0}

def scale : B (Live f G W) :=
  ⟨fun z => deriv f z.val, _, fun z => z.property.1.din⟩

def res (j : ℕ) : B (Live f G W) :=
  ⟨fun z => if j ≤ d+1 then U f G W z.val j else 0, G.rad/2, fun z => by
    split
    · exact z.property.1.small _ (by assumption)
    · simp [le_of_lt (half_pos G.pos)]⟩

variable {f G W}

theorem pres (z : Live f G W) (j : ℕ) (h : j ≤ d+1) :
    pt z (res f G W j) = U f G W z.val j :=
  if_pos h

def scaled {I : Type} (J : Jet (B I)) (D : B I) (d : ℕ) : Table (B I) d where
  dd s := D * J.dd s
  diff := by
    intro x y s _
    rw [← mul_sub,J.diff]
    ring

structure Matched (J : Jet (B (Live f G W))) : Prop where
  zero : Fits (fun _ => G.fn) J 0
  nodes : ∀ j, j ≤ d+1 → Fits (fun _ => G.fn) J (res f G W j)

theorem build (f : ℂ → ℂ) (G : Branch d) (W : ℕ → P) :
    ∃ J : Jet (B (Live f G W)), Matched J := by
  let l := (0 : B (Live f G W)) :: (List.range (d+2)).map (res f G W)
  have bd : Disk (fun _ : Live f G W => G.fn) G.rad := by
    obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn G.holo.continuousOn
    exact ⟨G.pos,fun _ => G.holo,K,fun _ => hK⟩
  have sm : ∀ x ∈ l, innerNode x G.rad := by
    intro x hx z
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [le_of_lt (half_pos G.pos)]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have e := List.mem_range.mp hj
    rw [pres z _ (by omega)]
    exact z.property.1.small _ (by omega)
  obtain ⟨J,hJ⟩ := interpolate l bd sm
  refine ⟨J,hJ _ (by simp [l]),fun j hj => hJ _ ?_⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

variable {J : Jet (B (Live f G W))}
theorem jval (H : Matched J) (z : Live f G W) (j : ℕ) (hj : j ≤ d+1) :
    pt z (J.atPt (res f G W j)) = (auxAt f G W z.val j).1 := by
  rw [((H.nodes j hj) z).1,pres z j hj]
  exact z.property.1.coord _ hj

theorem jzero (H : Matched J) (z : Live f G W) :
    pt z (J.atPt 0) = val G 0 := by
  rw [(H.zero z).1,map_zero]
  rfl

theorem jtarget (H : Matched J) (z : Live f G W) (j : ℕ) (hj : j ≤ d+1) :
    pt z (Varona.target (J.table d) (res f G W j)) = target G (U f G W z.val j) := by
  by_cases hn : U f G W z.val j = 0
  · have h := J.diff (res f G W j) 0 (0 ::ₘ 0)
    apply_fun pt z at h
    rw [map_sub,map_mul,map_sub,map_zero,pres z _ hj,hn,sub_zero,zero_mul,sub_eq_zero,
      Multiset.cons_swap] at h
    rw [hn]
    change pt z (J.dd _) = dslope G.fn 0 0
    rw [h,dslope_same]
    simpa only [map_zero, Jet.diag] using (H.zero z).2
  · apply mul_left_cancel₀ hn
    rw [← atRoot G,← pres z j hj,← map_mul,← Varona.atRoot,map_sub]
    change pt z (J.atPt _) - pt z (J.atPt _) = _
    rw [jzero H z, ((H.nodes j hj) z).1]
    rfl

theorem data (low : ∀ i, i ≤ d → Low (2^i) (W i)) (H : Matched J) :
    Samples (scaled J (scale f G W) d) (res f G W) (fun z => Q f G W z.val) W := by
  constructor
  · intro j hj z
    rw [pres z j (by omega)]
    exact z.property.2 j hj
  · intro j hj z
    rw [pres z _ (by omega), pres z _ (by omega)]
    unfold Q
    rw [stable j (j+1) (d+1) (by omega) (by omega)]
    exact update_actual z.property.1 j hj
  · intro j hj z
    have S := z.property.1
    change pt z (scale f G W * J.atPt _ - scale f G W * J.atPt _) = _
    rw [map_sub,map_mul,map_mul,jval H z _ (by omega),jval H z _ (by omega),pres z _ (by omega)]
    rw [support_of_low (low j hj) (Q f G W z.val) (auxAt f G W z.val j).2
      (fun k hk => stable k j (d+1) hk (by omega))]
    change deriv f z.val * (auxAt f G W z.val j).1 -
      deriv f z.val * stepPoint f W z.val j (auxAt f G W z.val j) = _
    have hn := left_ne_zero_of_mul_eq_one S.normal
    unfold stepPoint U
    field_simp
    ring
  · apply point_ext
    intro z
    change pt z (scale f G W * J.diag (res f G W 0)) = _
    rw [map_mul,map_one,((H.nodes 0 (by omega)) z).2,pres z 0 (by omega)]
    have h := z.property.1.normal
    rw [slope,dslope_same] at h
    exact h
  · intro j hj
    let a : B (Live f G W) := ⟨fun z => (deriv f z.val)⁻¹,
      ‖(deriv f (val G 0))⁻¹‖+1, fun z => z.property.1.dinv⟩
    let b : B (Live f G W) := ⟨fun z => (target G (U f G W z.val j))⁻¹,
      ‖(target G 0)⁻¹‖+1, fun z => z.property.1.bnd j hj⟩
    apply IsUnit.of_mul_eq_one (a*b)
    apply point_ext
    intro z
    change pt z (scale f G W * Varona.target (J.table d) (res f G W j) * (a*b)) = _
    rw [map_mul,map_mul,jtarget H z j hj,map_mul,map_one]
    change deriv f z.val * target G (U f G W z.val j) *
      ((deriv f z.val)⁻¹ * (target G (U f G W z.val j))⁻¹) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one z.property.1.normal),
      mul_inv_cancel₀ (z.property.1.nz j hj),one_mul]

theorem estimate (C : Chart f G) (good : ∀ i, i ≤ d → GoodAt W i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (val G 0),
      ‖(runAt f W z (d+1)).1 - val G 0‖ ≤ K * ‖z - val G 0‖^(2^(d+1) : ℕ) := by
  obtain ⟨J,H⟩ := build f G W
  let D := scale f G W
  let T := scaled J D d
  let u := res f G W
  have low := fun i hi => (good i hi).1
  have S := data low H
  obtain ⟨r,R⟩ := makeRun S low
  have hm := (size_data R.toPrefix (fun j hj => ratios_order R good j (by omega))).1
  have hb : u 0 ^ (2^(d+1) : ℕ) ∣ Varona.val T (u (d+1)) - Varona.val T 0 := by
    rw [Varona.atRoot]
    exact dvd_mul_of_dvd_left hm _
  have hD : IsUnit D := IsUnit.of_mul_eq_one _ S.start
  let X := fun j => J.atPt (u j) - J.atPt 0
  have he (j : ℕ) : Varona.val T (u j) - Varona.val T 0 = D * X j := by
    unfold X
    rw [mul_sub]
    rfl
  rw [he, hD.dvd_mul_left] at hb
  have hinit : X 0 ∣ u 0 := by
    rw [← (S.inv 0 (by omega)).dvd_mul_right, ← Varona.atRoot, he]
    exact dvd_mul_left _ _
  obtain ⟨K,hK⟩ := point_order (X 0) (X (d+1)) _
    ((pow_dvd_pow_of_dvd hinit _).trans hb)
  refine ⟨max 1 K,by positivity,?_⟩
  filter_upwards [eventually_safe W C] with z S
  have e := (literal S (d+1) le_rfl).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
  rw [e]
  by_cases hn : ∀ j, j ≤ d → U f G W z j ≠ 0
  · let a : Live f G W := ⟨z,S,hn⟩
    have hh := hK a
    unfold X u at hh
    rw [map_sub,map_sub,jval H a _ le_rfl,jval H a _ (by omega),jzero H a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push_neg at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : ∀ n : ℕ, j ≤ n → n ≤ d+1 → U f G W z n = 0 := by
      intro n h h'
      induction n with
      | zero => have : j = 0 := by omega
                exact this ▸ hz
      | succ n ih =>
        by_cases k : j = n+1
        · exact k ▸ hz
        rw [update_actual S n (by omega), ih (by omega) (by omega), zero_mul]
    rw [← S.coord _ le_rfl,hz' _ (by omega) le_rfl,sub_self,norm_zero]
    positivity

end
end Varona.Cx
end

/-! ## Rules -/
section
namespace Rules
open Set
abbrev Fn := ℝ → ℝ
abbrev S (n : ℕ) (f : Fn) := ContDiff ℝ n f
def Bound (f : Fn) := ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ Icc (-M) M, |f x| ≤ K
def Near (f : Fn) (a : ℝ) := ∃ K : ℝ, ∀ᶠ x in nhds a, |f x| ≤ K
variable {f g : Fn} {m n : ℕ}
theorem lower (n : ℕ) (h : S m f) (le : n ≤ m) : S n f :=
  h.of_le (by exact_mod_cast le)
theorem down (n : ℕ) (h : S (n+1) f) : S n (deriv f) :=
  ContDiff.iterate_deriv' n 1 h
theorem compose (a : S n f) (b : S n g) : S n (f ∘ g) := a.comp b
theorem plus (a : S n f) (b : S n g) : S n (f+g) := a.add b
theorem times (a : S n f) (b : S n g) : S n (f*g) := a.mul b
theorem toC (a : S n f) : Continuous f := a.continuous
theorem toD (a : S n f) (e : 1 ≤ n) : Differentiable ℝ f :=
  a.differentiable (by exact_mod_cast (show n ≠ 0 by omega))
theorem c_comp (a : Continuous f) (b : Continuous g) : Continuous (f ∘ g) := a.comp b
theorem d_comp (a : Differentiable ℝ f) (b : Differentiable ℝ g) :
    Differentiable ℝ (f ∘ g) := a.comp b
theorem compact (h : Continuous f) : Bound f := by
  intro M
  simpa only [Real.norm_eq_abs] using
    (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn h.continuousOn
theorem localBound (a : ℝ) (h : ContinuousAt f a) : Near f a :=
  ⟨|f a|+1,(h.abs.eventually_lt continuousAt_const (by linarith : |f a| < |f a|+1)).mono
    (fun _ hx => hx.le)⟩
theorem fixedSlope (a : ℝ) (h : Differentiable ℝ f) : ContinuousAt (dslope f a) a :=
  continuousAt_dslope_same.mpr (h a)
theorem atPoint (a : ℝ) (h : Continuous f) : ContinuousAt f a := h.continuousAt
end Rules
namespace Rules
variable {f g : Fn}
theorem c_add (a : Continuous f) (b : Continuous g) : Continuous (f+g) := a.add b
theorem c_mul (a : Continuous f) (b : Continuous g) : Continuous (f*g) := a.mul b
theorem d_add (a : Differentiable ℝ f) (b : Differentiable ℝ g) : Differentiable ℝ (f+g) := a.add b
theorem d_mul (a : Differentiable ℝ f) (b : Differentiable ℝ g) : Differentiable ℝ (f*g) := a.mul b
end Rules
end

/-! ## Moments -/
section
noncomputable section
namespace Rules
open Set Filter Topology MeasureTheory
variable {f : ℝ → ℝ} {n : ℕ}
def J (k : ℕ) (f : ℝ → ℝ) (a x : ℝ) :=
  ∫ t in Icc (0:ℝ) 1, t^k * f (a + t*(x-a))

theorem jc (k : ℕ) (a : ℝ) (h : Continuous f) : Continuous (J k f a) := by
  apply continuous_parametric_integral_of_continuous (f := fun x t : ℝ => t^k * f (a + t*(x-a))) _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

theorem jd (k : ℕ) (a x : ℝ) (h : S 1 f) :
    HasDerivAt (J k f a) (J (k+1) (deriv f) a x) x := by
  let F := fun y t : ℝ => t^k * f (a+t*(y-a))
  let G := fun y t : ℝ => t^(k+1) * deriv f (a+t*(y-a))
  have cf := h.continuous
  have cg := (down 0 h).continuous
  have c1 : ∀ y, Continuous (F y) := by intro y; unfold F; fun_prop
  have c2 : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  obtain ⟨K,hK⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn c2.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (0:ℝ) 1)) (F := F) (F' := G) (bound := fun _ => K)
    (x₀ := x) (Metric.ball_mem_nhds x zero_lt_one) (.of_forall fun y => (c1 y).aestronglyMeasurable)
    ((c1 x).continuousOn.integrableOn_compact isCompact_Icc)
    (Continuous.aestronglyMeasurable (by unfold G; fun_prop))
    ?_ (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hK (y,t) ⟨Metric.ball_subset_closedBall hy, ht⟩
  · apply Eventually.of_forall
    intro t y _
    have e : HasDerivAt (fun z : ℝ => a+t*(z-a)) t y := by
      simpa using (((hasDerivAt_id' y).sub_const a).const_mul t).const_add a
    have d := (((toD h le_rfl) _).hasDerivAt.comp y e).const_mul (t^k)
    unfold G F
    rw [pow_succ, mul_assoc, mul_comm t (deriv f _)]
    exact d

theorem js (k : ℕ) (a : ℝ) (h : S n f) : S n (J k f a) := by
  induction n generalizing k f with
  | zero => simpa [S] using jc k a h.continuous
  | succ n ih =>
    have hd := fun x => jd k a x (lower 1 h (by omega))
    unfold S
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (J k f a) = J (k+1) (deriv f) a from funext fun x => (hd x).deriv]
    exact ih _ (down n h)

theorem slopeJ (a : ℝ) (h : S 1 f) : dslope f a = J 0 (deriv f) a := by
  funext x
  unfold J
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [pow_zero, one_mul]
  by_cases hx : x = a
  · simp [hx, dslope_same]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [← smul_eq_mul, sub_smul_dslope, mul_comm, ← intervalIntegral.integral_mul_const]
  have cg := (down 0 h).continuous
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t => f (a+t*(x-a))) (f' := fun t => deriv f (a+t*(x-a))*(x-a))
    (fun t _ => by
      have et : HasDerivAt (fun t : ℝ => a+t*(x-a)) (x-a) t := by
        simpa using ((hasDerivAt_id' t).mul_const (x-a)).const_add a
      exact ((toD h le_rfl) _).hasDerivAt.comp t et)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [add_comm a (x-a)] using e.symm

theorem delta (a : ℝ) (n : ℕ) (h : S (n+1) f) : S n (dslope f a) := by
  rw [slopeJ a (lower 1 h (by omega))]
  exact js _ _ (down n h)
end Rules
end
end

/-! ## Transfer -/
section
namespace Transfer
open Rules
theorem derivativeBound {k m : ℕ} {f : ℝ → ℝ} (hf : S m f) (hle : k ≤ m) : Bound (deriv^[k] f) :=
  (compact (toC (ContDiff.iterate_deriv' 0 k (lower (0+k) hf (by omega)))))
theorem diagonal {m : ℕ} {f : ℝ → ℝ} (a : ℝ) (hf : S m f) (hle : 1 ≤ m) : ContinuousAt (dslope f a) a :=
  (fixedSlope a (toD (lower (1+0) hf (by omega)) (by decide)))
end Transfer
end

/-! ## Varona.Uniform -/
section
namespace Varona
noncomputable section
open MvPolynomial
variable {I : Type} {d : ℕ}

def bounded (I : Type) : Subring (I → ℝ) where
  carrier := {f | ∃ M : ℝ, ∀ x, |f x| ≤ M}
  one_mem' := ⟨1,by intro i; simp⟩
  zero_mem' := ⟨0,by intro i; simp⟩
  add_mem' := by
    rintro a b ⟨M,h⟩ ⟨N,k⟩
    exact ⟨M+N,fun i => (abs_add_le _ _).trans (add_le_add (h i) (k i))⟩
  neg_mem' := by
    rintro a ⟨M,h⟩
    exact ⟨M,fun i => by simpa using h i⟩
  mul_mem' := by
    rintro a b ⟨M,h⟩ ⟨N,k⟩
    refine ⟨M*N,fun i => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (h i) (k i) (abs_nonneg _) ((abs_nonneg _).trans (h i))

abbrev B (I : Type) := ↥(bounded I)
def pt (x : I) : B I →+* ℝ :=
  (Pi.evalRingHom (fun _ : I => ℝ) x).comp (bounded I).subtype

theorem point_ext {a b : B I} (h : ∀ x, pt x a = pt x b) : a = b :=
  Subtype.ext (funext h)

theorem point_bound (a : B I) : ∃ M : ℝ, ∀ x, |pt x a| ≤ M := a.property

theorem point_eval (x : I) (t : ℕ → B I) (p : P) :
    pt x (ev t p) = ev (fun k => pt x (t k)) p := by
  rw [ev, map_eval₂Hom]
  exact eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem common_bound (s : Multiset (B I)) :
    ∃ M : ℝ, ∀ x, ∀ z ∈ s.map (pt x), |z| ≤ M := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨M,h⟩ := ih
    obtain ⟨N,k⟩ := point_bound a
    refine ⟨max M N, ?_⟩
    intro x z hz
    rw [Multiset.map_cons, Multiset.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_max_of_le_right (k x)
    · exact le_max_of_le_left (h x z hz)

/-- Uniform boundedness on bounded node sets, at each divided-difference order.
    Unused entries above d+2 may be set to zero. -/
def Controlled (G : Table ℝ d) := ∀ n : ℕ, ∀ M : ℝ, ∃ K : ℝ, ∀ s : Multiset ℝ,
  s.card = n → (∀ z ∈ s, |z| ≤ M) → |G.dd s| ≤ K

variable (G : Table ℝ d) (hc : Controlled G)

def liftDD (c : Controlled G) (s : Multiset (B I)) : B I :=
  ⟨fun x => G.dd (s.map (pt x)), by
    obtain ⟨M,h⟩ := common_bound s
    obtain ⟨K,k⟩ := c s.card M
    exact ⟨K,fun x => k _ (Multiset.card_map ..) (h x)⟩⟩

@[simp] theorem evalDD (s : Multiset (B I)) (x : I) :
    pt x (liftDD G hc s) = G.dd (s.map (pt x)) := rfl

def liftTable (c : Controlled G) (D : B I) : Table (B I) d where
  dd s := D * liftDD G c s
  diff := by
    intro a b s h
    apply point_ext
    intro x
    simp only [map_sub,map_mul,evalDD,Multiset.map_cons]
    rw [← mul_sub, G.diff _ _ _ (by simpa using h)]
    ring

@[simp] theorem point_val (D a : B I) (x : I) :
    pt x (val (liftTable G hc D) a) = pt x D * val G (pt x a) := by
  simp [val, liftTable]

@[simp] theorem point_slope (D a b : B I) (x : I) :
    pt x (slope (liftTable G hc D) a b) = pt x D * slope G (pt x a) (pt x b) := by
  simp [slope, liftTable]

theorem point_order (a b : B I) (n : ℕ) (h : a^n ∣ b) :
    ∃ K : ℝ, ∀ x, |pt x b| ≤ K * |pt x a|^n := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨K,k⟩ := point_bound q
  refine ⟨K,fun x => ?_⟩
  rw [map_mul,map_pow,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (k x) (by positivity)
end
end Varona
end

/-! ## Varona.RealOrder -/
section
namespace Varona
noncomputable section
variable {I : Type} {d : ℕ} {W : ℕ → P}

def Supports (p : P) (i : ℕ) := ∀ t s : ℕ → ℝ, (∀ j, j < i → t j = s j) → ev t p = ev s p

theorem support_of_low {i : ℕ} {p : P} (h : Low (2^i) p) : Supports p i := by
  intro t s he
  refine h.congr (fun j hj => he j ?_)
  by_contra hb
  exact (not_le_of_gt hj) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The family index may be the starting point. The real ratios themselves
    have no boundedness hypothesis. The code constructs bounded lifts. -/
structure Samples (T : Table (B I) d) (u : ℕ → B I) (t : I → ℕ → ℝ)
    (W : ℕ → P) : Prop where
  nz : ∀ j, j ≤ d → ∀ x, pt x (u j) ≠ 0
  next : ∀ j, j ≤ d → ∀ x, pt x (u (j+1)) = pt x (u j)*t x j
  move : ∀ j, j ≤ d → ∀ x, pt x (val T (u j) - val T (u (j+1))) =
    pt x (u j)*ev (t x) (W j)
  start : slope T (u 0) (u 0) = 1
  inv : ∀ j, j ≤ d+1 → IsUnit (target T (u j))

variable {T : Table (B I) d} {u : ℕ → B I} {t : I → ℕ → ℝ}

theorem lift_ratios (S : Samples T u t W) (low : ∀ j, j ≤ d → Low (2^j) (W j))
    (i : ℕ) (hi : i ≤ d+1) : ∃ r : ℕ → B I, ∀ j, j < i → ∀ x, pt x (r j) = t x j := by
  induction i with
  | zero => exact ⟨0,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := (S.inv (i+1) hi).exists_right_inv
    let a := (target T (u i) - ev r (W i)) * b
    refine ⟨Function.update r i a, ?_⟩
    intro j hj x
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      have hv : u i * a = u (i+1) := by
        have hm : val T (u i) - val T (u (i+1)) = u i * ev r (W i) := by
          apply point_ext
          intro y
          rw [S.move _ (by omega), map_mul, point_eval]
          rw [support_of_low (low i (by omega)) _ (t y) (fun k hk => hr k hk y)]
        have he : u i * (target T (u i) - ev r (W i)) =
            u (i+1) * target T (u (i+1)) := by
          linear_combination hm - atRoot T (u i) + atRoot T (u (i+1))
        rw [show a = _ from rfl, ← mul_assoc, he, mul_assoc, hb, mul_one]
      apply mul_left_cancel₀ (S.nz i (by omega) x)
      rw [← map_mul, hv, S.next _ (by omega)]
    · rw [Function.update_of_ne h]
      exact hr _ (by omega) x

theorem makeRun (S : Samples T u t W) (low : ∀ j, j ≤ d → Low (2^j) (W j)) :
    ∃ r : ℕ → B I, Run T u r W := by
  obtain ⟨r,hr⟩ := lift_ratios S low (d+1) le_rfl
  refine ⟨r, ⟨⟨?_,?_,?_⟩,S.start,S.inv⟩⟩
  · intro j hj
    apply point_ext
    intro x
    rw [map_mul, hr _ hj, S.next _ (by omega)]
  · intro j hj
    apply point_ext
    intro x
    rw [S.move _ (by omega),map_mul,point_eval]
    rw [support_of_low (low j (by omega)) _ (t x) (fun k hk => hr k (by omega) x)]
  · intro j hj a b hab
    apply point_ext
    intro x
    exact mul_left_cancel₀ (S.nz j (by omega) x) (by rw [← map_mul, ← map_mul]; exact congrArg (pt x) hab)

/-- Absolute real error in the original coordinates, with a single constant
    for the entire family. Both scale factors cancel algebraically. -/
theorem real_order (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → GoodAt W j) ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧
    ∀ {I : Type} (G : Table ℝ d) (hc : Controlled G) (D : B I)
    (u : ℕ → B I) (t : I → ℕ → ℝ), Samples (liftTable G hc D) u t W →
    ∃ K : ℝ, ∀ x : I, |val G (pt x (u (d+1))) - val G 0| ≤
        K * |val G (pt x (u 0)) - val G 0|^(2^(d+1) : ℕ) := by
  obtain ⟨V,h0,good,low,order⟩ := integer_order d
  refine ⟨V,h0,good,low,?_⟩
  intro I G hc D u t S
  let T := liftTable G hc D
  obtain ⟨r,H⟩ := makeRun S low
  have hb := (order T u r H).2.2
  have hD : IsUnit D := IsUnit.of_mul_eq_one _ S.start
  let X := fun j => liftDD G hc (u j ::ₘ 0) - liftDD G hc (0 ::ₘ 0)
  have he (j : ℕ) : val T (u j) - val T 0 = D * X j := by
    unfold X
    rw [mul_sub]
    rfl
  rw [he, hD.dvd_mul_left] at hb
  have hinit : X 0 ∣ u 0 := by
    rw [← (S.inv 0 (by omega)).dvd_mul_right, ← atRoot, he]
    exact dvd_mul_left _ _
  obtain ⟨K,hK⟩ := point_order (X 0) (X (d+1)) _
    ((pow_dvd_pow_of_dvd hinit _).trans hb)
  refine ⟨K,fun x => ?_⟩
  simpa only [X,map_sub,evalDD,Multiset.map_cons,Multiset.map_zero,map_zero,val] using hK x

end
end Varona
end

/-! ## Varona.Iteration -/
section
namespace Varona
noncomputable section
open Filter Topology MvPolynomial
variable {d : ℕ} (f : ℝ → ℝ) (G : Table ℝ d) (W : ℕ → P)

/-- Local inverse data, with derivatives understood in mathlib's ordinary sense. -/
structure Chart : Prop where
  root : f (val G 0) = 0
  derivable : DifferentiableAt ℝ f (val G 0)
  simple : deriv f (val G 0) ≠ 0
  dc : ContinuousAt (deriv f) (val G 0)
  left : ∀ᶠ z in 𝓝 (val G 0), val G (f z) = z
  normalization : ∀ᶠ z in 𝓝 (val G 0), deriv f z * slope G (f z) (f z) = 1
  sc : ContinuousAt (target G) 0
  controlled : Controlled G














/-- Continuous extension of the ratios used only in the proof. -/
def auxAt (a : ℝ) : ℕ → State
  | 0 => (a, fun _ => 0)
  | i+1 =>
    let s := auxAt a i
    let y := stepPoint f W a i s
    let r := (target G (f s.1) - (deriv f a)⁻¹ * ev s.2 (W i)) / target G (f y)
    (y, Function.update s.2 i r)

theorem ceval {a : ℝ} (t : ℝ → ℕ → ℝ) (p : P)
    (ht : ∀ j, ContinuousAt (fun z => t z j) a) :
    ContinuousAt (fun z => ev (t z) p) a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂Hom_C]; exact continuousAt_const
  | add p q x y => simp only [map_add]; exact x.add y
  | mul_X p j x => simp only [map_mul,evalX]; exact x.mul (ht j)

variable {G f} (C : Chart f G)
include C
theorem slope_zero : target G 0 ≠ 0 := by
  have h := C.normalization.self_of_nhds
  rw [C.root] at h
  exact right_ne_zero_of_mul_eq_one h

theorem aux_properties (i : ℕ) :
    let a := val G 0
    (auxAt f G W a i).1 = a ∧
    ContinuousAt (fun z => (auxAt f G W z i).1) a ∧
    ∀ j, ContinuousAt (fun z => (auxAt f G W z i).2 j) a := by
  induction i with
  | zero => exact ⟨rfl,continuousAt_id,fun _ => continuousAt_const⟩
  | succ i ih =>
    let a := val G 0
    let s := fun z => auxAt f G W z i
    let y := fun z => stepPoint f W z i (s z)
    obtain ⟨h0,h1,h2⟩ := ih
    have hh : y a = a := by
      simp only [y,stepPoint,s,a,h0,C.root,zero_mul,sub_zero]
    have cf := C.derivable.continuousAt
    have fs : ContinuousAt (fun z => f (s z).1) a :=
      ContinuousAt.comp (f:=fun z => (s z).1) (g:=f) (by change ContinuousAt f (s a).1; simpa [s,a,h0]) h1
    have ce := ceval (fun z => (s z).2) (W i) h2
    have ci := C.dc.inv₀ C.simple
    have cy : ContinuousAt y a := h1.sub ((fs.mul ci).mul ce)
    have fy : ContinuousAt (fun z => f (y z)) a := ContinuousAt.comp (by rw [hh]; exact cf) cy
    have hy : f (y a) = 0 := by rw [hh]; exact C.root
    have hs : f (s a).1 = 0 := by simp [a,s,h0,C.root]
    have ct := ContinuousAt.comp (g:=target G) (by rw [hs]; exact C.sc) fs
    have cu := ContinuousAt.comp (g:=target G) (by rw [hy]; exact C.sc) fy
    refine ⟨hh,cy,?_⟩
    intro j
    simp only [auxAt]
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      exact (ct.sub (ci.mul ce)).div cu (by change target G (f (y a)) ≠ 0; rw [hy]; exact slope_zero C)
    · simp only [Function.update_of_ne hj]
      exact h2 j

end
end Varona
end

/-! ## Varona.Local -/
section
namespace Varona
noncomputable section
open Filter Topology
variable {d : ℕ} (f : ℝ → ℝ) (G : Table ℝ d) (W : ℕ → P)

abbrev U (z : ℝ) (j : ℕ) := f (auxAt f G W z j).1
abbrev Q (z : ℝ) := (auxAt f G W z (d+1)).2

structure Safe (z : ℝ) : Prop where
  normal : deriv f z * slope G (f z) (f z) = 1
  din : |deriv f z| ≤ |deriv f (val G 0)| + 1
  dinv : |(deriv f z)⁻¹| ≤ |(deriv f (val G 0))⁻¹| + 1
  coord : ∀ j, j ≤ d+1 → val G (U f G W z j) = (auxAt f G W z j).1
  small : ∀ j, j ≤ d+1 → |U f G W z j| ≤ 1
  nz : ∀ j, j ≤ d+1 → target G (U f G W z j) ≠ 0
  bnd : ∀ j, j ≤ d+1 → |(target G (U f G W z j))⁻¹| ≤ |(target G 0)⁻¹| + 1

variable {f G}

theorem close_bound {g : ℝ → ℝ} {a : ℝ} (h : ContinuousAt g a) :
    ∀ᶠ z in 𝓝 a, |g z| ≤ |g a| + 1 :=
  (h.abs.eventually_lt continuousAt_const (by linarith : |g a| < |g a|+1)).mono
    (fun _ hx => hx.le)

theorem eventually_safe (C : Chart f G) : ∀ᶠ z in 𝓝 (val G 0), Safe f G W z := by
  let a := val G 0
  have prop : ∀ᶠ z in 𝓝 a, ∀ j ∈ Set.Iic (d+1),
      val G (U f G W z j) = (auxAt f G W z j).1 ∧ |U f G W z j| ≤ 1 ∧
      target G (U f G W z j) ≠ 0 ∧
      |(target G (U f G W z j))⁻¹| ≤ |(target G 0)⁻¹| + 1 := by
    apply (eventually_all_finite (Set.finite_Iic _)).mpr
    intro j _
    obtain ⟨ha,hc,_⟩ := aux_properties W C j
    have hu : ContinuousAt (fun z => U f G W z j) a :=
      ContinuousAt.comp (f:=fun z => (auxAt f G W z j).1) (g:=f)
        (by dsimp [a]; rw [ha]; exact C.derivable.continuousAt) hc
    have hz : U f G W a j = 0 := by unfold U a; rw [ha,C.root]
    have ht := ContinuousAt.comp (g:=target G) (by rw [hz]; exact C.sc) hu
    have hs : target G (U f G W a j) ≠ 0 := hz.symm ▸ slope_zero C
    have he := hc.tendsto.eventually (show ∀ᶠ y in 𝓝 (auxAt f G W (val G 0) j).1,
        val G (f y) = y by rw [ha]; exact C.left)
    filter_upwards [he,close_bound hu,ht.eventually_ne hs,close_bound (ht.inv₀ hs)] with z hz1 hz2 hz3 hz4
    exact ⟨hz1,by simpa only [hz,abs_zero,zero_add] using hz2,hz3,by simpa [hz] using hz4⟩
  filter_upwards [C.normalization, close_bound C.dc, close_bound (C.dc.inv₀ C.simple), prop]
    with z hn hb hi hp
  exact ⟨hn,hb,hi,fun j h => (hp j h).1,fun j h => (hp j h).2.1,
    fun j h => (hp j h).2.2.1,fun j h => (hp j h).2.2.2⟩

variable {W} {z : ℝ}

theorem stable (j m n : ℕ) (h : j < m) (hm : m ≤ n) :
    (auxAt f G W z n).2 j = (auxAt f G W z m).2 j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : m=n+1
    · rw [hn]
    · simp only [auxAt,Function.update_of_ne (by omega : j ≠ n)]
      exact ih (by omega)

theorem update_actual (S : Safe f G W z) (i : ℕ) (hi : i ≤ d) :
    U f G W z (i+1) = U f G W z i * (auxAt f G W z (i+1)).2 i := by
  let v := U f G W z (i+1)
  let u := U f G W z i
  let w := ev (auxAt f G W z i).2 (W i)
  have he : val G v = val G u - u * (deriv f z)⁻¹ * w := by
    unfold v u
    rw [S.coord _ (by omega), S.coord _ (by omega)]
    rfl
  change v = u * (Function.update (auxAt f G W z i).2 i ((target G u - (deriv f z)⁻¹*w) / target G v) i)
  rw [Function.update_self, ← mul_div_assoc]
  apply (eq_div_iff (S.nz _ (by omega) : target G v ≠ 0)).2
  linear_combination he - atRoot G v + atRoot G u

theorem literal (S : Safe f G W z) (n : ℕ) (hn : n ≤ d+1) :
    runAt f W z n = auxAt f G W z n ∨
    ((runAt f W z n).1 = (auxAt f G W z n).1 ∧ U f G W z n = 0) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have hu := update_actual S n (by omega)
    by_cases hz : U f G W z n = 0
    · have he := (ih (by omega)).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
      refine Or.inr ⟨?_,by rw [hu,hz,zero_mul]⟩
      unfold U at hz
      simp only [runAt,auxAt,stepPoint,he,hz,zero_mul,sub_zero]
    · have he := (ih (by omega)).resolve_right (fun k => hz k.2)
      left
      apply Prod.ext
      · rw [runAt,auxAt,he]
      · have ht := (div_eq_iff hz).mpr (hu.trans (mul_comm ..))
        simp only [U,auxAt,Function.update_self] at ht
        simp only [runAt,auxAt,he,ht]

end
end Varona
end

/-! ## Varona.Theorem -/
section
namespace Varona
noncomputable section
open Filter Topology
variable {d : ℕ} (f : ℝ → ℝ) (G : Table ℝ d) (W : ℕ → P)

/-- Keep nonterminal starts. Roots reached earlier are dealt with separately. -/
def Live := {z : ℝ // Safe f G W z ∧ ∀ j, j ≤ d → U f G W z j ≠ 0}

def scale : B (Live f G W) :=
  ⟨fun z => deriv f z.val, _, fun z => z.property.1.din⟩

def res (j : ℕ) : B (Live f G W) :=
  ⟨fun z => if j ≤ d+1 then U f G W z.val j else 0, 1, fun z => by
    split
    · exact z.property.1.small _ (by assumption)
    · simp⟩

variable {f G W}

theorem pres (z : Live f G W) (j : ℕ) (h : j ≤ d+1) :
    pt z (res f G W j) = U f G W z.val j :=
  if_pos h

theorem data (C : Chart f G) (low : ∀ i, i ≤ d → Low (2^i) (W i)) :
    Samples (liftTable G C.controlled (scale f G W)) (res f G W) (fun z => Q f G W z.val) W := by
  constructor
  · intro j hj z
    rw [pres z j (by omega)]
    exact z.property.2 j hj
  · intro j hj z
    rw [pres z _ (by omega), pres z _ (by omega)]
    unfold Q
    rw [stable j (j+1) (d+1) (by omega) (by omega)]
    exact update_actual z.property.1 j hj
  · intro j hj z
    have H := z.property.1
    rw [map_sub,point_val,point_val,pres z _ (by omega),pres z _ (by omega),
      H.coord _ (by omega),H.coord _ (by omega)]
    rw [support_of_low (low j hj) (Q f G W z.val) (auxAt f G W z.val j).2
      (fun k hk => stable k j (d+1) hk (by omega))]
    change deriv f z.val * (auxAt f G W z.val j).1 -
      deriv f z.val * stepPoint f W z.val j (auxAt f G W z.val j) = _
    have hn := left_ne_zero_of_mul_eq_one H.normal
    unfold stepPoint U
    field_simp
    ring
  · apply point_ext
    intro z
    rw [point_slope, pres z _ (by omega), map_one]
    exact z.property.1.normal
  · intro j hj
    let a : B (Live f G W) := ⟨fun z => (deriv f z.val)⁻¹,
      |(deriv f (val G 0))⁻¹|+1, fun z => z.property.1.dinv⟩
    let b : B (Live f G W) := ⟨fun z => (target G (U f G W z.val j))⁻¹,
      |(target G 0)⁻¹|+1, fun z => z.property.1.bnd j hj⟩
    apply IsUnit.of_mul_eq_one (a*b)
    apply point_ext
    intro z
    rw [map_mul,target,point_slope,map_zero,pres z _ hj,map_mul,map_one]
    change deriv f z.val * target G (U f G W z.val j) *
      ((deriv f z.val)⁻¹ * (target G (U f G W z.val j))⁻¹) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one z.property.1.normal),
      mul_inv_cancel₀ (z.property.1.nz j hj),one_mul]

/-- All stage counts, actual Newton start and actual successive residual ratios.
    At a zero the point stays fixed. The real inverse data are the Chart hypotheses. -/
theorem local_convergence_order (d : ℕ) :
    ∃ V : ℕ → P, V 0 = 1 ∧ (∀ j, j ≤ d → GoodAt V j) ∧ (∀ j, j ≤ d → Low (2^j) (V j)) ∧
    ∀ (F : ℝ → ℝ) (T : Table ℝ d), Chart F T →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (val T 0),
        |(runAt F V z (d+1)).1 - val T 0| ≤ K * |z - val T 0|^(2^(d+1) : ℕ) := by
  obtain ⟨V,h0,good,low,order⟩ := real_order d
  refine ⟨V,h0,good,low,?_⟩
  intro F T C
  obtain ⟨K,hK⟩ := order T C.controlled (scale F T V) _ _ (data C low)
  refine ⟨max 1 K,by positivity,?_⟩
  filter_upwards [eventually_safe V C] with z S
  have he := (literal S (d+1) le_rfl).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
  rw [he]
  by_cases hn : ∀ j, j ≤ d → U F T V z j ≠ 0
  · let a : Live F T V := ⟨z,S,hn⟩
    have hh := hK a
    rw [pres a _ le_rfl,pres a _ (by omega),S.coord _ le_rfl,S.coord _ (by omega)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push_neg at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : ∀ n : ℕ, j ≤ n → n ≤ d+1 → U F T V z n = 0 := by
      intro n h h'
      induction n with
      | zero => have : j = 0 := by omega
                exact this ▸ hz
      | succ n ih =>
        by_cases k : j = n+1
        · exact k ▸ hz
        rw [update_actual S n (by omega), ih (by omega) (by omega), zero_mul]
    rw [← S.coord _ le_rfl,hz' _ (by omega) le_rfl,sub_self,abs_zero]
    positivity

end
end Varona
end

/-! ## Varona.Example -/
section
namespace Varona
noncomputable section
open Filter Topology
def sqrtResidual (x : ℝ) := Real.sqrt x - 1
/-- Inverse g(y) = (1+y)^2 at the nontrivial simple root x=1. -/
def quadratic (d : ℕ) : Table ℝ d where
  dd s := if s.card = 1 then (1+s.sum)^2 else if s.card = 2 then 2+s.sum else
          if s.card = 3 then 1 else 0
  diff := by
    intro x y s _
    by_cases h : s.card = 0
    · simp [Multiset.card_eq_zero.mp h]; ring
    by_cases h1 : s.card = 1
    · simp only [Multiset.card_cons,Multiset.sum_cons,h1]; norm_num
    by_cases h2 : s.card = 2
    · simp only [Multiset.card_cons,Multiset.sum_cons,h2]; norm_num
    have hh : 3 ≤ s.card := by omega
    simp only [Multiset.card_cons,Multiset.sum_cons]
    split_ifs <;> first | omega | ring

variable {d : ℕ}
@[simp] theorem quad_val (x : ℝ) : val (quadratic d) x = (1+x)^2 := by
  simp [val,quadratic]
@[simp] theorem quad_slope (x y : ℝ) : slope (quadratic d) x y = 2 + (x+y) := by
  simp [slope,quadratic]

theorem quad_controlled (d : ℕ) : Controlled (quadratic d) := by
  intro n M
  refine ⟨(1+n*|M|)^2 + (2+n*|M|) + 1,?_⟩
  intro s hs hm
  have B : |s.sum| ≤ n * |M| := by
    subst n
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have h := ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz))
      have e := (hm x (by simp)).trans (le_abs_self M)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le ..).trans (by linarith)
  unfold quadratic
  dsimp only
  split_ifs
  · rw [abs_pow]
    have h : |1+s.sum| ≤ 1+n*|M| := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by linarith [abs_nonneg s.sum])
  · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
                                     linarith [sq_nonneg (1+(n:ℝ)*|M|)])
  · rw [abs_one]; linarith [sq_nonneg (1+(n:ℝ)*|M|),abs_nonneg s.sum]
  · rw [abs_zero]; positivity

theorem sqrt_der {x : ℝ} (h : 0 < x) :
    HasDerivAt sqrtResidual (1/(2*Real.sqrt x)) x :=
  (Real.hasDerivAt_sqrt h.ne').sub_const 1

theorem sqrt_chart (d : ℕ) : Chart sqrtResidual (quadratic d) := by
  have h : 0 < val (quadratic d) 0 := by simp
  have pos := eventually_gt_nhds h
  constructor
  · simp [sqrtResidual]
  · exact (sqrt_der h).differentiableAt
  · rw [(sqrt_der h).deriv]; positivity
  · have hc : ContinuousAt (fun x : ℝ => 1/(2*Real.sqrt x)) (val (quadratic d) 0) :=
      continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
        (by simp)
    exact hc.congr (pos.mono (fun x hx => (sqrt_der hx).deriv.symm))
  · filter_upwards [pos] with z hz
    rw [quad_val, sqrtResidual,add_sub_cancel,Real.sq_sqrt hz.le]
  · filter_upwards [pos] with z hz
    rw [(sqrt_der hz).deriv,quad_slope,sqrtResidual]
    have nz : Real.sqrt z ≠ 0 := by positivity
    field_simp
    ring
  · unfold target
    simp only [quad_slope]
    exact continuousAt_const.add (continuousAt_const.add continuousAt_id)
  · exact quad_controlled d

theorem sqrt_every_depth (d : ℕ) :
    ∃ V : ℕ → P, V 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (V j)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (1:ℝ),
        |(runAt sqrtResidual V z (d+1)).1 - 1| ≤ K * |z-1|^(2^(d+1) : ℕ) := by
  obtain ⟨V,h0,_,low,h⟩ := local_convergence_order d
  exact ⟨V,h0,low,by simpa using h _ _ (sqrt_chart d)⟩
end
end Varona
end

/-! ## Varona.Series -/
section
namespace Varona
noncomputable section
namespace Test
open PowerSeries
abbrev K := FractionRing P
abbrev A := PowerSeries K
abbrev emb := algebraMap P K
abbrev h : A := X
def c (j : ℕ) := emb (MvPolynomial.X j)
def t (j : ℕ) : A := C (c j) * h^(2^j : ℕ)
def u : ℕ → A
 | 0 => h
 | i+1 => u i * t i

theorem c_ne (j : ℕ) : c j ≠ 0 :=
  (map_ne_zero_iff emb (IsFractionRing.injective P K)).mpr (MvPolynomial.X_ne_zero _)

theorem td (j : ℕ) : h^(2^j : ℕ) ∣ t j := dvd_mul_left _ _
theorem u_size (i : ℕ) : ∃ a : A, IsUnit a ∧ u i = h^(2^i : ℕ) * a := by
  induction i with
  | zero => exact ⟨1,isUnit_one,by simp [u]⟩
  | succ i ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨a * C (c i), ha.mul ((isUnit_iff_ne_zero.mpr (c_ne i)).map (C : K →+* A)), ?_⟩
    rw [u,he,t,pow_succ,mul_two,pow_add]
    ring

theorem u_ne (i : ℕ) : u i ≠ 0 := by
  obtain ⟨a,ha,he⟩ := u_size i
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) ha.ne_zero

theorem diff_size (i j : ℕ) (hij : i < j) : ∃ a : A, IsUnit a ∧
    u j - u i = h^(2^i : ℕ) * a := by
  obtain ⟨a,ha,he⟩ := u_size i
  obtain ⟨b,hb,hf⟩ := u_size j
  have hh : (2:ℕ)^i < 2^j := pow_lt_pow_right₀ (by decide) hij
  refine ⟨h^(2^j-2^i : ℕ) * b - a,?_,?_⟩
  · rw [isUnit_iff_constantCoeff, map_sub, map_mul, map_pow, constantCoeff_X,
        zero_pow (by omega),zero_mul,zero_sub]
    exact (ha.map _).neg
  · rw [he,hf,mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le hh.le]

theorem vanish_size (i j : ℕ) (hij : i < j) :
    ∃ a : A, IsUnit a ∧ (Jet.vanish u i).atPt (u j) = h^(2^(i+1) : ℕ) * a := by
  induction i with
  | zero =>
    obtain ⟨a,ha,he⟩ := diff_size 0 j hij
    exact ⟨a*a,ha.mul ha,by simp only [Jet.vanish,Jet.shift_pt,Jet.one_pt,he]; norm_num; ring⟩
  | succ i ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    obtain ⟨b,hb,hf⟩ := diff_size (i+1) j hij
    refine ⟨b*a,hb.mul ha,?_⟩
    rw [Jet.vanish,Jet.shift_pt,he,hf,pow_succ 2 (i+1),mul_two,pow_add]
    ring

def readback (n : ℕ) (p : A) := ∑ k ∈ Finset.range n, coeff k p

theorem rb_shift (n m : ℕ) (p : A) :
    readback (m+n) (p*h^m) = readback n p := by
  unfold readback
  rw [Finset.sum_range_add]
  have z : ∑ k ∈ Finset.range m, coeff k (p*h^m) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_mul_X_pow',if_neg (not_le_of_gt (Finset.mem_range.mp hk))]
  rw [z,zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_mul_X_pow',if_pos (by omega),Nat.add_sub_cancel_left]

theorem read_poly {p : P} {n : ℕ} (H : Low n p) : readback n (ev t p) = emb p := by
  induction H with
  | zero => simp [readback]
  | const z hn =>
    have e : ev t (MvPolynomial.C z) = C (emb (MvPolynomial.C z)) := by
      simp [ev,emb]
    rw [e]
    simp only [readback,coeff_C]
    simp [hn]
  | plus _ _ ha hb =>
    rw [map_add,map_add,← ha,← hb]
    simp [readback,Finset.sum_add_distrib]
  | @times n p j hj _ ih =>
    rw [map_mul,evalX,map_mul]
    have hr := rb_shift (n-2^j) (2^j) (C (c j) * ev t p)
    rw [Nat.add_sub_of_le hj.le] at hr
    rw [t,show ev t p * (C (c j) * h^(2^j : ℕ)) = C (c j)*ev t p*h^(2^j : ℕ) by ring,hr]
    simp only [readback,coeff_C_mul,← Finset.mul_sum]
    rw [mul_comm]
    exact congrArg (fun v => v*c j) ih

theorem separate {p q : P} {n : ℕ} (hp : Low n p) (hq : Low n q)
    (e : h^n ∣ ev t p - ev t q) : p = q := by
  apply IsFractionRing.injective P K
  rw [← read_poly hp,← read_poly hq]
  apply Finset.sum_congr rfl
  intro k hk
  have hh := X_pow_dvd_iff.mp e k (Finset.mem_range.mp hk)
  rwa [map_sub,sub_eq_zero] at hh
end Test
end
end Varona
end

/-! ## Varona.Uniqueness -/
section
namespace Varona
noncomputable section
namespace Test
open Jet
variable {W : ℕ → P} {d : ℕ}

/-- Successively realize the generic, independent monomial ratios by
    a normalized polynomial inverse over the power series ring. -/
theorem realize (i : ℕ) (hi : i ≤ d) (good : ∀ j, j < i → GoodAt W j) :
    ∃ J : Jet A, J.diag (u 0) = 1 ∧ Prefix (J.table d) u t W i := by
  induction i with
  | zero =>
    exact ⟨(oneJ A).shift 0, by simp, fun _ hj => by omega,fun _ hj => by omega,
      fun _ hj => by omega⟩
  | succ i ih =>
    obtain ⟨J,hn,H⟩ := ih (by omega) (fun j hj => good j (by omega))
    have hg := (good i (by omega)).2 (J.table d) u t (by omega) H hn (fun j _ => td j)
    obtain ⟨a,ha,he⟩ := u_size i
    obtain ⟨b,hb,hf⟩ := u_size (i+1)
    have hdiff : h^(2^(i+1) : ℕ) ∣ J.atPt (u i) - J.atPt (u (i+1)) - u i * ev t (W i) := by
      have dd : h^(2^i : ℕ) ∣ u i := ⟨a,he⟩
      have dg := mul_dvd_mul dd hg
      rw [show u 0 = h from rfl, ← pow_add, ← mul_two, ← pow_succ] at dg
      have db : h^(2^(i+1) : ℕ) ∣ u (i+1) := ⟨b,hf⟩
      have dh := dvd_mul_of_dvd_left db (target (J.table d) (u (i+1)))
      have eq : J.atPt (u i) - J.atPt (u (i+1)) - u i*ev t (W i) =
          -(u i*(ev t (W i) - target (J.table d) (u i))) -
          u (i+1)*target (J.table d) (u (i+1)) := by
        change val (J.table d) (u i) - val (J.table d) (u (i+1)) - _ = _
        linear_combination atRoot (J.table d) (u i) - atRoot (J.table d) (u (i+1))
      rw [eq]
      exact dvd_sub (dvd_neg.mpr dg) dh
    obtain ⟨c,hc,hv⟩ := vanish_size i (i+1) (by omega)
    have dd : (vanish u i).atPt (u (i+1)) ∣ h^(2^(i+1) : ℕ) := by
      rw [hv]
      obtain ⟨z,hz⟩ := hc.exists_right_inv
      exact ⟨z,by rw [mul_assoc,hz,mul_one]⟩
    have hdiff := dd.trans hdiff
    obtain ⟨q,hq⟩ := hdiff
    refine ⟨J.mix (vanish u i) q, by simp [vanish_diag,hn],fun _ _ => rfl,?_,?_⟩
    · intro j hj
      change (J.mix _ _).atPt _ - (J.mix _ _).atPt _ = _
      rw [mix_pt,mix_pt,vanish_pt _ _ _ (by omega),mul_zero,add_zero]
      by_cases hji : j = i
      · subst j; linear_combination hq
      · rw [vanish_pt _ _ _ (by omega),mul_zero,add_zero]
        exact H.move j (by omega)
    · intro j _ x y e
      exact mul_left_cancel₀ (u_ne j) e

/-- Two sets of good weights must agree, without any assumed genericity
    of data or independence of leading coefficients. -/
theorem unique_prefix {V : ℕ → P} (d : ℕ)
    (a : ∀ j, j ≤ d → GoodAt W j) (b : ∀ j, j ≤ d → GoodAt V j)
    (i : ℕ) (hi : i ≤ d) : W i = V i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨J,hn,H⟩ := realize (W:=W) i hi (fun j hj => a j (by omega))
    have HV : Prefix (J.table d) u t V i :=
      ⟨H.chain, fun j hj => by rw [← ih j hj (by omega)]; exact H.move j hj, H.reg⟩
    have ha := (a i hi).2 _ _ _ hi H hn (fun j _ => td j)
    have hb := (b i hi).2 _ _ _ hi HV hn (fun j _ => td j)
    apply separate (a i hi).1 (b i hi).1
    have hh := dvd_sub ha hb
    rwa [sub_sub_sub_cancel_right] at hh
end Test

theorem exists_unique_weights (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → GoodAt W j) ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → GoodAt V j) → ∀ i, i ≤ d → V i = W i := by
  obtain ⟨W,h0,hw⟩ := weights d
  exact ⟨W,h0,hw,fun _ hv => Test.unique_prefix d hv hw⟩

end
end Varona
end

/-! ## Varona.Implicit -/
section
namespace Varona.Test
noncomputable section
open PowerSeries Jet

/-- Completeness in the h-adic metric, specialized to a strict contraction. -/
theorem fixed_point (F : A → A)
    (improve : ∀ (a b : A) (n : ℕ), h^n ∣ a-b → h^(n+1) ∣ F a-F b) :
    ∃ a : A, F a = a := by
  let v : ℕ → A := fun n => F^[n] 0
  have step (n : ℕ) : v (n+1) = F (v n) := Function.iterate_succ_apply' F n 0
  have hd (n : ℕ) : h^n ∣ v (n+1)-v n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step (n+1),step n]
      rw [step n] at ih
      exact improve _ _ _ ih
  have stable (k m : ℕ) (hm : k+1 ≤ m) : coeff k (v m) = coeff k (v (k+1)) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have q := X_pow_dvd_iff.mp (hd m) k hm
      rw [map_sub,sub_eq_zero] at q
      exact q.trans ih
  let a := PowerSeries.mk (fun k => coeff k (v (k+1)))
  have appr (m : ℕ) : h^m ∣ a-v m := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub,sub_eq_zero,stable k m hk]
    exact coeff_mk ..
  refine ⟨a,?_⟩
  apply PowerSeries.ext
  intro k
  have q := X_pow_dvd_iff.mp (improve a (v k) k (appr k)) k (by omega)
  rw [map_sub,sub_eq_zero,← step] at q
  exact q.trans (coeff_mk k (fun j => coeff j (v (j+1)))).symm

theorem slope_mod (J : Jet A) (hn : J.diag h = 1) (a b : A) (ha : h ∣ a) (hb : h ∣ b) :
    h ∣ 1 - J.dd (a ::ₘ b ::ₘ 0) := by
  have l := dvd_mul_of_dvd_left (dvd_sub (dvd_refl h) hb) (J.dd (h ::ₘ b ::ₘ h ::ₘ 0))
  rw [← J.diff] at l
  have r := dvd_mul_of_dvd_left (dvd_sub (dvd_refl h) ha) (J.dd (h ::ₘ a ::ₘ b ::ₘ 0))
  rw [← J.diff] at r
  rw [Multiset.cons_swap b h,show J.dd (h ::ₘ h ::ₘ 0) = 1 from hn] at l
  have eq := dvd_add l r
  rwa [sub_add_sub_cancel] at eq

theorem next_ratio (J : Jet A) (hn : J.diag h = 1) (a w : A) (ha : h ∣ a) (na : a ≠ 0) :
    ∃ b : A, J.atPt a - J.atPt (a*b) = a*w := by
  let L := fun z => J.dd (0 ::ₘ (a*z) ::ₘ 0)
  let F := fun z => J.dd (0 ::ₘ a ::ₘ 0) - w + z - z*L z
  have secant (x : A) : J.atPt (a*x) - J.atPt 0 = a*x*L x :=
    atRoot (J.table 0) _
  have imp (x y : A) (n : ℕ) (hd : h^n ∣ x-y) : h^(n+1) ∣ F x - F y := by
    let s := J.dd ((a*x) ::ₘ (a*y) ::ₘ 0)
    have he : x*L x - y*L y = (x-y)*s := by
      apply mul_left_cancel₀ na
      have hh : J.atPt (a*x) - J.atPt (a*y) = (a*x-a*y)*s := J.diff _ _ 0
      linear_combination hh - secant x + secant y
    have hm := slope_mod J hn _ _ (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left ha y)
    rw [pow_succ]
    convert mul_dvd_mul hd hm using 1
    unfold F s at *
    linear_combination -he
  obtain ⟨b,hb⟩ := fixed_point F imp
  refine ⟨b,?_⟩
  have ini : J.atPt a - J.atPt 0 = a*J.dd (0 ::ₘ a ::ₘ 0) := atRoot (J.table 0) _
  unfold F at hb
  linear_combination ini - secant b + a*hb

theorem dvd_square (n : ℕ) (a : A) (e : h^(n+n) ∣ a*a) : h^n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hh : h ∣ a*a := dvd_trans (dvd_pow_self _ (by omega : n+1+(n+1) ≠ 0)) e
    rw [X_dvd_iff,map_mul,mul_eq_zero] at hh
    obtain ⟨b,rfl⟩ := X_dvd_iff.mpr (hh.elim id id)
    rw [show n+1+(n+1) = 2+(n+n) by omega,pow_add,mul_mul_mul_comm,← sq] at e
    have := ih b ((mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp e)
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) this

end
end Varona.Test
end

/-! ## Varona.Terminal -/
section
namespace Varona.Test
noncomputable section
open Jet PowerSeries

structure Trial (V : ℕ → P) (i : ℕ) (J : Jet A) (v r : ℕ → A) : Prop where
  start : v 0 = h
  norm : J.diag h = 1
  nonzero : ∀ j, j ≤ i → v j ≠ 0
  rel : ∀ j, j < i → v (j+1) = v j * r j
  move : ∀ j, j < i → J.atPt (v j) - J.atPt (v (j+1)) = v j * ev r (V j)

def output (V : ℕ → P) (i : ℕ) (J : Jet A) (v r : ℕ → A) :=
  J.atPt (v i) - v i * ev r (V i) - J.atPt 0

def Final (V : ℕ → P) (i : ℕ) : Prop :=
  ∀ (J : Jet A) (v r : ℕ → A), Trial V i J v r → h^(2^(i+1) : ℕ) ∣ output V i J v r

def volume (v : ℕ → A) (i : ℕ) := (vanish v i).atPt 0
def Bound (V : ℕ → P) (i : ℕ) : Prop :=
  ∀ (J : Jet A) (v r : ℕ → A), Trial V i J v r → h^(2^(i+1) : ℕ) ∣ volume v i

variable {V : ℕ → P} {i : ℕ} {J : Jet A} {v r : ℕ → A}

theorem changed (H : Trial V i J v r) :
    Trial V i (J.mix (vanish v i) 1) v r := by
  refine ⟨H.start,?_,H.nonzero,H.rel,?_⟩
  · rw [mix_diag,show (vanish v i).diag h = 0 by rw [← H.start]; exact vanish_diag _ _,
        H.norm,mul_zero,add_zero]
  · intro j hj
    rw [mix_pt,mix_pt,vanish_pt _ _ _ (by omega),vanish_pt _ _ _ (by omega)]
    simpa using H.move j hj

theorem difference (_H : Trial V i J v r) :
    output V i J v r - output V i (J.mix (vanish v i) 1) v r = volume v i := by
  unfold output volume
  rw [mix_pt,mix_pt,vanish_pt _ _ _ le_rfl]
  ring

theorem initial_bound (F : Final V i) : Bound V i := by
  intro J v r H
  rw [← difference H]
  exact dvd_sub (F _ _ _ H) (F _ _ _ (changed H))

theorem inherited (H : Trial V i J v r) : ∀ j, j ≤ i → h ∣ v j := by
  intro j hj
  induction j with
  | zero => rw [H.start]
  | succ j ih =>
    rw [H.rel j hj]
    exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem vol_eq (v w : ℕ → A) (i : ℕ) (he : ∀ k, k ≤ i → v k = w k) :
    volume v i = volume w i := by
  induction i with
  | zero => simp [volume,vanish,he 0 le_rfl]
  | succ i ih =>
    unfold volume
    rw [vanish,vanish,shift_pt,shift_pt,he _ le_rfl]
    exact congrArg (fun z => (0-w (i+1))*z) (ih (fun k hk => he k (by omega)))

/-- Extend an arbitrary nonterminated trial by solving its next inverse equation.
    The extra node produces the next information product. -/
theorem extend_bound (L : ∀ j, j ≤ i → Low (2^j) (V j)) (b : Bound V (i+1))
    (H : Trial V i J v r) :
    h^(2^(i+2) : ℕ) ∣ volume v i * output V i J v r := by
  obtain ⟨y,hy⟩ := next_ratio J H.norm (v i) (ev r (V i))
    (inherited H _ le_rfl) (H.nonzero _ le_rfl)
  let z := v i*y
  let w := Function.update v (i+1) z
  let s := Function.update r i y
  have we (j : ℕ) (hj : j ≤ i) : w j = v j := Function.update_of_ne (by omega) _ _
  have wn : w (i+1) = z := Function.update_self ..
  have se (j : ℕ) (hj : j < i) : s j = r j := Function.update_of_ne hj.ne _ _
  have seq (j : ℕ) (hj : j ≤ i) : ev s (V j) = ev r (V j) := by
    refine (L j hj).congr (fun k hk => se k ?_)
    by_contra hb
    exact (not_le_of_gt hk) (Nat.pow_le_pow_right (by decide) (by omega))
  have out : output V i J v r = z*target (J.table 0) z := by
    have hh : J.atPt z - J.atPt 0 = z * target (J.table 0) z := atRoot (J.table 0) z
    change J.atPt (v i) - J.atPt z = _ at hy
    unfold output
    linear_combination hy + hh
  rw [out,← mul_assoc]
  by_cases nz : z = 0
  · simp [nz]
  have hw : Trial V (i+1) J w s := by
    refine ⟨(we _ (by omega)).trans H.start,H.norm,?_,?_,?_⟩
    · intro j hj
      by_cases hj' : j = i+1
      · rwa [hj',wn]
      rw [we j (by omega)]; exact H.nonzero _ (by omega)
    · intro j hj
      rw [we j (by omega)]
      by_cases hj' : j=i
      · subst j; rw [wn]; unfold s; rw [Function.update_self]
      rw [we _ (by omega), se _ (by omega), H.rel _ (by omega)]
    · intro j hj
      rw [seq j (by omega),we j (by omega)]
      by_cases hj' : j=i
      · subst j; rw [wn]; exact hy
      rw [we _ (by omega),H.move _ (by omega)]
  have vv : volume w (i+1) = -(volume v i*z) := by
    have ve := vol_eq w v i we
    unfold volume at *
    rw [vanish,shift_pt,wn,ve]; ring
  have hdiv := b _ _ _ hw
  rw [vv,dvd_neg] at hdiv
  exact dvd_mul_of_dvd_left hdiv _

theorem backward (L : ∀ j, j ≤ i → Low (2^j) (V j)) (b : Bound V (i+1)) :
    Bound V i := by
  intro J v r H
  have both := dvd_sub (extend_bound L b H) (extend_bound L b (changed H))
  rw [← mul_sub,difference H,pow_succ 2 (i+1),mul_two] at both
  exact dvd_square _ _ both

theorem all_bounds {d : ℕ} (L : ∀ j, j ≤ d → Low (2^j) (V j))
    (F : Final V d) (k : ℕ) (hk : k ≤ d) : Bound V k := by
  induction hk using Nat.decreasingInduction with
  | self => exact initial_bound F
  | of_succ j hj ih => exact backward (fun l hl => L _ (by omega)) ih

end
end Varona.Test
end

/-! ## Varona.Classification -/
section
namespace Varona.Test
noncomputable section
open Jet PowerSeries
variable {V W : ℕ → P} {i d : ℕ} {J : Jet A} {v r : ℕ → A}

theorem unit_target (J : Jet A) (hn : J.diag h = 1) (x : A) (hx : h ∣ x) (m : ℕ) :
    IsUnit (target (J.table m) x) := by
  have hh : h ∣ 1 - target (J.table m) x := slope_mod J hn _ _ (dvd_zero _) hx
  rw [X_dvd_iff,map_sub,map_one,sub_eq_zero] at hh
  rw [isUnit_iff_constantCoeff, ← hh]
  exact isUnit_one

theorem as_prefix (H : Trial W i J v r) (m : ℕ) :
    Prefix (J.table m) v r W i :=
  ⟨H.rel,H.move,fun _ hj _ _ e => mul_left_cancel₀ (H.nonzero _ hj.le) e⟩

theorem good_final (gw : ∀ j, j ≤ d → GoodAt W j) : Final W d := by
  intro L v r H
  have ht : ∀ j, j < d → v 0 ^ (2^j : ℕ) ∣ r j := by
    intro j hj
    cases d with
    | zero => omega
    | succ d =>
      have hr : Run (L.table d) v r W :=
        ⟨as_prefix H d,by rw [H.start]; exact H.norm,
          fun k hk => unit_target L H.norm _ (inherited H k hk) d⟩
      exact ratios_order hr (fun k hk => gw _ (by omega)) j (by omega)
  have hc := (gw d le_rfl).2 _ _ _ le_rfl (as_prefix H d)
    (by rw [H.start]; exact H.norm) ht
  have hm := mul_dvd_mul (size_data (as_prefix H d) ht).1 hc
  rw [H.start,← pow_add,← mul_two,← pow_succ] at hm
  have ho : output W d L v r = -(v d * (ev r (W d) - target (L.table d) (v d))) := by
    change val (L.table d) (v d) - _ - val (L.table d) 0 = _
    linear_combination atRoot (L.table d) (v d)
  rw [ho,dvd_neg]
  exact hm

theorem vol_size (n : ℕ) : ∃ a : A, IsUnit a ∧ volume u n = h^(2^(n+1) : ℕ) * a := by
  induction n with
  | zero =>
    refine ⟨1,isUnit_one,?_⟩
    simp [volume,vanish,u]; ring
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := u_size (n+1)
    refine ⟨-(b*a),(hb.mul ha).neg,?_⟩
    unfold volume at *
    rw [vanish,shift_pt,he,hf,pow_succ 2 (n+1),mul_two,pow_add]
    ring

theorem generic_early (L : ∀ j, j ≤ d → Low (2^j) (V j)) (F : Final V d)
    (hi : i ≤ d) (H : Trial V i J u t) : h^(2^(i+1) : ℕ) ∣ output V i J u t := by
  by_cases e : i=d
  · subst i; exact F J u t H
  have he := extend_bound (fun j hj => L j (by omega : j ≤ d))
    (all_bounds L F (i+1) (by omega)) H
  obtain ⟨a,ha,hv⟩ := vol_size i
  rw [hv, mul_assoc,pow_succ 2 (i+1),mul_two,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), ha.dvd_mul_left] at he
  exact he

theorem final_forces (gw : ∀ j, j ≤ d → GoodAt W j)
    (L : ∀ j, j ≤ d → Low (2^j) (V j)) (F : Final V d) (k : ℕ) (hk : k ≤ d) :
    V k = W k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨L0,hn,H⟩ := realize (W:=W) k hk (fun j hj => gw j (by omega))
    have hw : Trial W k L0 u t := ⟨rfl,hn,fun j _ => u_ne j,H.chain,H.move⟩
    have hv : Trial V k L0 u t :=
      ⟨rfl,hn,hw.nonzero,H.chain,fun j hj => by rw [ih j hj (by omega)]; exact hw.move j hj⟩
    have b := generic_early (fun j hj => (gw j hj).1) (good_final gw) hk hw
    have a := generic_early L F hk hv
    have hh : h^(2^(k+1) : ℕ) ∣ u k*(ev t (V k)-ev t (W k)) := by
      convert dvd_sub b a using 1
      unfold output; ring
    obtain ⟨q,hq,eq⟩ := u_size k
    rw [eq,mul_assoc,pow_succ,mul_two,pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), hq.dvd_mul_left] at hh
    exact separate (L _ hk) (gw _ hk).1 hh

/-- Formal classification from the FINAL order requirement alone.
    No intermediate order or coefficient-independence hypotheses. -/
theorem terminal_uniqueness (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧ Final W d ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Final V d →
      ∀ j, j ≤ d → V j = W j := by
  obtain ⟨V,h0,hw⟩ := weights d
  exact ⟨V,h0,fun j hj => (hw j hj).1,good_final hw,fun _ => final_forces hw⟩
end
end Varona.Test
end

/-! ## Varona.Sharp -/
section
namespace Varona.Test
noncomputable section
open Jet PowerSeries

/-- A witness that the order cannot be increased by even one in the
    formal model. This supplies one sharp example for each depth. -/
theorem sharp {d : ℕ} {W : ℕ → P} (good : ∀ j, j ≤ d → GoodAt W j) :
    ∃ J : Jet A, Trial W d J u t ∧
      ¬ h^(2^(d+1)+1 : ℕ) ∣ output W d J u t := by
  obtain ⟨J,hn,H⟩ := realize (W:=W) (d+1) le_rfl (fun j hj => good j (by omega))
  have hv : Trial W d J u t :=
    ⟨rfl,hn,fun k _ => u_ne k,fun k hk => H.chain k (by omega),
      fun k hk => H.move k (by omega)⟩
  refine ⟨J,hv,?_⟩
  have he : output W d J u t = u (d+1)*target (J.table (d+1)) (u (d+1)) := by
    change val (J.table (d+1)) (u d) - _ - val (J.table (d+1)) 0 = _
    linear_combination H.move d (by omega) + atRoot (J.table (d+1)) (u (d+1))
  obtain ⟨a,ha,eq⟩ := u_size (d+1)
  have he' : h ∣ u (d+1) := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by positivity)) _
  have un := unit_target J hn _ he' (d+1)
  rw [he,un.dvd_mul_right,eq,ha.dvd_mul_right]
  exact fun hh => (Nat.not_succ_le_self _) ((pow_dvd_pow_iff X_ne_zero
    (by rw [isUnit_iff_constantCoeff,constantCoeff_X]; exact not_isUnit_zero)).mp hh)

/-- Sharp order plus uniqueness among all integer weights of the allowed degrees. -/
theorem sharp_unique (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧ Final W d ∧
      (∃ J : Jet A, Trial W d J u t ∧ ¬ h^(2^(d+1)+1 : ℕ) ∣ output W d J u t) ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Final V d →
      ∀ j, j ≤ d → V j = W j := by
  obtain ⟨V,h0,hw⟩ := weights d
  exact ⟨V,h0,fun j hj => (hw j hj).1,good_final hw,sharp hw,fun _ => final_forces hw⟩
end
end Varona.Test
end

/-! ## Varona.Coefficients -/
section
namespace Varona.Test
noncomputable section
open PowerSeries







theorem low_first : Low 2 first := by
  convert Low.plus (Low.const (m:=2) 1 (by decide))
    (Low.times 0 (by decide : (2:ℕ)^0 < 2) (Low.const 2 (by decide))) using 1
  simp [first]

theorem low_second : Low 4 second := by
  have ha := Low.const (m:=4) 1 (by decide)
  have hb := Low.times 0 (by decide : (2:ℕ)^0 < 4) (Low.const 2 (by decide))
  have hc := Low.times 0 (by decide : (2:ℕ)^0 < 4)
    (Low.times 0 (by decide) (Low.const 1 (by decide)))
  have hd := Low.times 1 (by decide : (2:ℕ)^1 < 4) (Low.const 1 (by decide))
  have he := Low.times 0 (by decide : (2:ℕ)^0 < 4)
    (Low.times 0 (by decide) (Low.times 0 (by decide) (Low.const (-4) (by decide))))
  have hf := Low.times 1 (by decide : (2:ℕ)^1 < 4)
    (Low.times 0 (by decide) (Low.const 4 (by decide)))
  convert (((((ha.plus hb).plus hc).plus hd).plus he).plus hf) using 1
  norm_num [second]
  ring

theorem unit_sub {x : A} (hx : h ∣ x) : IsUnit (1-x) := by
  rw [isUnit_iff_constantCoeff,map_sub,map_one,X_dvd_iff.mp hx,sub_zero]
  exact isUnit_one

theorem poly_four (a : A) (s e : A) (p : (1-h*a)*s=1)
    (q : (1-h*a)*e=(1-h*a)*s+(s-1)) :
    h^2 ∣ e-(1+2*(h*a)) := by
  have hu := unit_sub (dvd_mul_right h a)
  rw [← (hu.mul hu).dvd_mul_left]
  refine ⟨3*a^2-2*h*a^3,?_⟩
  linear_combination (1-h*a)*q + (2-h*a)*p

theorem poly_eight (x y : A) (a b c d e : A)
    (ha : (1-(h*x)*(h^2*y))*a=1+h*x*(1+2*(h*x)))
    (hb : (1-h^2*y)*b=1+2*(h*x))
    (hc : (1-(h*x)*(h^2*y))*c=(1-(h*x)*(h^2*y))*a+(a-1))
    (hd : (1-h*x)*d=b-h*x*a) (he : (1-h*x)*e=d-h*x*c) :
    h^4 ∣ e-(1+2*(h*x)+(h*x)^2+h^2*y-4*(h*x)^3+4*(h*x)*(h^2*y)) := by
  let r := h*x
  let s := h^2*y
  let a' := 1+r+2*r^2+r*s
  let b' := 1+2*r+s+2*r*s
  let c' := 1+2*r+4*r^2+2*r*s
  let d' := 1+2*r+r^2+s-r^3+3*r*s
  have u1 := unit_sub (dvd_mul_right h x)
  have u2 := unit_sub (dvd_mul_of_dvd_left (dvd_pow_self h (by decide : 2 ≠ 0)) y)
  have u3 := unit_sub (dvd_mul_of_dvd_left (dvd_mul_right h x) (h^2*y))
  have qa : h^4 ∣ a-a' := by
    rw [← u3.dvd_mul_left]
    refine ⟨h^2*x^2*y^2+2*h*x^3*y+x^2*y,?_⟩
    unfold a' r s
    linear_combination ha
  have qb : h^4 ∣ b-b' := by
    rw [← u2.dvd_mul_left]
    refine ⟨2*h*x*y^2+y^2,?_⟩
    unfold b' r s
    linear_combination hb
  have qc : h^4 ∣ c-c' := by
    rw [← u3.dvd_mul_left]
    obtain ⟨k,hk⟩ := qa
    refine ⟨(2-r*s)*k + (h^2*x^2*y^2+2*h*x^3*y+x^2*y),?_⟩
    unfold a' r s at hk
    unfold c' r s
    linear_combination hc + (2-h*x*(h^2*y))*hk
  have qd : h^4 ∣ d-d' := by
    rw [← u1.dvd_mul_left]
    obtain ⟨k,hk⟩ := qa
    obtain ⟨l,hl⟩ := qb
    refine ⟨l-r*k-x^4+2*x^2*y,?_⟩
    unfold a' r s at hk
    unfold b' r s at hl
    unfold d' r s
    linear_combination hd + hl - h*x*hk
  rw [← u1.dvd_mul_left]
  obtain ⟨k,hk⟩ := qc
  obtain ⟨l,hl⟩ := qd
  refine ⟨l-h*x*k-4*x^4+2*x^2*y,?_⟩
  unfold c' r s at hk
  unfold d' r s at hl
  linear_combination he + hl - h*x*hk

theorem identify {W : ℕ → P} {i : ℕ} (g : ∀ j, j ≤ i → GoodAt W j)
    (p : P) (l : Low (2^i) p)
    (e : ∀ G : Table A i, Prefix G u t W i → slope G (u 0) (u 0) = 1 →
      h^(2^i : ℕ) ∣ cell G u i 0 i - ev t p) : W i = p := by
  obtain ⟨J,hn,H⟩ := realize (W:=W) i le_rfl (fun j hj => g j hj.le)
  let G := J.table i
  have he := e G H hn
  have hh := (g i le_rfl).2 G u t le_rfl H hn (fun j _ => td j)
  have hc := dvd_mul_of_dvd_left (size_data H (fun j _ => td j)).2
    (G.dd (0 ::ₘ u i ::ₘ seg u 0 (i+1)))
  apply separate (g i le_rfl).1 l
  change h^(2^i : ℕ) ∣ ev t (W i) - target G (u i) at hh
  change h^(2^i : ℕ) ∣ fac u 0 (i+1) * _ at hc
  convert dvd_add (dvd_add hh he) hc using 1
  unfold cell; ring

theorem first_eq {W : ℕ → P} (h0 : W 0 = 1) (g : ∀ j, j ≤ 1 → GoodAt W j) :
    W 1 = first := by
  refine identify g first low_first ?_
  intro G H hn
  have hp : (1-t 0)*cell G u 1 0 0 = 1 := by
    rw [single]
    change (1-t 0)*slope G (u 0) (u 1) = 1
    have q := H.move 0 (by decide)
    rw [h0,map_one,sec,show u 1 = u 0*t 0 from rfl] at q
    apply mul_left_cancel₀ (u_ne 0)
    change u 0*((1-t 0)*slope G (u 0) (u 0*t 0)) = _
    linear_combination q
  have hq := repeated G u le_rfl 1 (t 0) rfl hn
  obtain ⟨a,ha⟩ : h ∣ t 0 := by simpa using td 0
  rw [ha] at hp hq
  simp only [first,map_add,map_one,map_mul,map_ofNat,evalX,ha]
  exact poly_four a _ _ hp hq

theorem second_eq {W : ℕ → P} (h0 : W 0 = 1) (g : ∀ j, j ≤ 2 → GoodAt W j) :
    W 2 = second := by
  have h1 := first_eq h0 (fun j hj => g j (by omega))
  refine identify g second low_second ?_
  intro G H hn
  have ur : u 2 = u 0 * (t 0 * t 1) := by change u 0*t 0*t 1 = _; ring
  have ha : (1-t 0*t 1)*cell G u 2 0 0 = 1 + t 0*(1+2*t 0) := by
    rw [single]
    change (1-t 0*t 1)*slope G (u 0) (u 2) = _
    have q := (telescope H 0 2 le_rfl).2
    rw [sec,ur] at q
    simp only [steps,h0,h1,first,map_mul,map_add,map_one,map_zero,evalX,map_ofNat] at q
    apply mul_left_cancel₀ (u_ne 0)
    rw [ur]
    linear_combination q
  have hb : (1-t 1)*cell G u 2 2 0 = 1+2*t 0 := by
    rw [single]
    change (1-t 1)*slope G (u 1) (u 2) = _
    have q := H.move 1 (by decide)
    rw [sec,show u 2 = u 1*t 1 from rfl,h1] at q
    simp only [first,map_mul,map_add,map_one,evalX,map_ofNat] at q
    apply mul_left_cancel₀ (u_ne 1)
    change u 1*((1-t 1)*slope G (u 1) (u 1*t 1)) = _
    linear_combination q
  have hc := repeated G u (by decide) 2 (t 0*t 1) ur hn
  have hd := combine G u 2 1 0 (t 0) (by decide) rfl
  have he := combine G u 2 0 1 (t 0) (by decide) rfl
  have same : cell G u 2 1 0 = cell G u 2 0 0 := by rw [single,single]; rfl
  change (1-t 0)*cell G u 2 1 1 = cell G u 2 2 0 - t 0*cell G u 2 1 0 at hd
  rw [same] at hd
  obtain ⟨x,hx⟩ : h ∣ t 0 := by simpa using td 0
  obtain ⟨y,hy⟩ : h^2 ∣ t 1 := td 1
  simp only [hx,hy] at ha hb hc hd he
  simp only [second,map_add,map_sub,map_one,map_mul,map_pow,map_ofNat,evalX,hx,hy]
  exact poly_eight x y _ _ _ _ _ ha hb hc hd he
end
end Varona.Test
end

/-! ## Varona.Orders -/
section
/- The order combinatorics in (8). Index zero is the first Newton output.
The bound at each step is stored as the accumulated information exponent. -/
namespace Varona

def capacity (p : Nat → Nat) : Nat → Nat
 | 0 => 2
 | i+1 => capacity p i + p i

def Admissible (p : Nat → Nat) (d : Nat) :=
  ∀ i, i ≤ d → p i ≤ capacity p i

theorem upper {p : Nat → Nat} {d : Nat} (h : Admissible p d) (i : Nat)
    (hi : i ≤ d) : capacity p i ≤ 2^(i+1) := by
  induction i with
  | zero => exact Nat.le_refl 2
  | succ i ih =>
    have := h i (by omega)
    have := ih (by omega)
    rw [capacity, Nat.pow_succ]
    omega

theorem forward_loss {p : Nat → Nat} {d : Nat} (h : Admissible p d)
    (i k loss : Nat) (hi : i+1+k ≤ d) (hl : p i + loss ≤ 2^(i+1)) :
    capacity p (i+1+k) + 2^k * loss ≤ 2^(i+1+k+1) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, capacity]
    have := upper h i (by omega)
    rw [Nat.pow_succ]
    omega
  | succ k ih =>
    have := h (i+1+k) (by omega)
    have := ih (by omega)
    change capacity p (i+1+k+1) + 2^(k+1)*loss ≤ 2^(i+1+k+1+1)
    rw [capacity, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc, Nat.pow_succ 2 (i+1+k+1)]
    omega

theorem no_recovery {p : Nat → Nat} {d : Nat} (h : Admissible p d)
    (hit : 2^(d+1) ≤ p d) (i : Nat) (hi : i ≤ d) : p i = 2^(i+1) := by
  have up := Nat.le_trans (h i hi) (upper h i hi)
  by_cases e : i = d
  · subst i; omega
  have eq : i+1+(d-(i+1)) = d := by omega
  apply Classical.byContradiction
  intro bad
  have hh := forward_loss h i (d-(i+1)) 1 (by omega) (by omega)
  rw [eq, Nat.mul_one] at hh
  have hp : 0 < 2^(d-(i+1)) := Nat.pow_pos (by decide : 0 < 2)
  have := h d (Nat.le_refl _)
  omega

end Varona
end

/-! ## Varona -/
section
namespace Varona
open Filter Topology

/-- One and the same sequence of integer weights satisfies the analytic
estimate for the given inverse charts, the sharp formal order, and the
formal uniqueness result. Final is quantified over power-series trials. -/
theorem certificate (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧
      (1 ≤ d → W 1 = Test.first) ∧ (2 ≤ d → W 2 = Test.second) ∧
      (∀ (f : ℝ → ℝ) (G : Table ℝ d), Chart f G →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (val G 0),
        |(runAt f W z (d+1)).1 - val G 0| ≤ K * |z - val G 0|^(2^(d+1) : ℕ)) ∧
      Test.Final W d ∧
      (∃ J : Jet Test.A, Test.Trial W d J Test.u Test.t ∧
        ¬ Test.h^(2^(d+1)+1 : ℕ) ∣ Test.output W d J Test.u Test.t) ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Test.Final V d →
      ∀ j, j ≤ d → V j = W j := by
  obtain ⟨W,h0,good,low,realBound⟩ := local_convergence_order d
  exact ⟨W,h0,low,fun h => Test.first_eq h0 (fun j hj => good j (by omega)),
    fun h => Test.second_eq h0 (fun j hj => good j (by omega)),realBound,Test.good_final good,Test.sharp good,fun _ => Test.final_forces good⟩

end Varona
end

/-! ## Inverse -/
section
noncomputable section
namespace Interpolation
open Filter Topology Rules
variable {n : ℕ} {f : ℝ → ℝ} {a : ℝ}

theorem extend (h : ContDiffAt ℝ n f a) : ∃ g, S n g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.eventually (by simp))
  let b : ContDiffBump a := ⟨r/2,r, by linarith, by linarith⟩
  refine ⟨fun y => b y * f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases q : y ∈ Metric.closedBall a r
    · have e : ContDiffAt ℝ n (⇑b) y := by
        simpa using (b.contDiffAt (x := y) (n := (n : ℕ∞)))
      exact e.mul (hball q)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(Metric.isClosed_closedBall (x := a) (ε := r)).isOpen_compl.mem_nhds q] with z hz
      have u : ¬ dist z a ≤ r := hz
      simp only [b.zero_of_le_dist (not_le.mp u).le,zero_mul]
  · filter_upwards [Metric.closedBall_mem_nhds a b.rIn_pos] with y hy
    simp [b.one_of_mem_closedBall hy]

theorem inverse (h : ContDiffAt ℝ n f a) (nz : deriv f a ≠ 0) (hn : 1 ≤ n) :
    ∃ g, S n g ∧ ∀ᶠ z in 𝓝 a, g (f z) = z := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e := (h.differentiableAt hn').hasDerivAt.hasFDerivAt_equiv nz
  obtain ⟨g,hg,he⟩ := extend (h.to_localInverse e hn')
  refine ⟨g,hg,?_⟩
  filter_upwards [h.continuousAt.eventually he, (h.hasStrictFDerivAt' e hn').eventually_left_inverse]
    with z hz hz'
  exact hz.trans hz'

theorem derivativeId {g : ℝ → ℝ} (h : ContDiffAt ℝ n f a) (hn : 1 ≤ n)
    (hg : S n g) (he : ∀ᶠ z in 𝓝 a, g (f z) = z) :
    ∀ᶠ z in 𝓝 a, deriv f z * deriv g (f z) = 1 := by
  filter_upwards [h.eventually (by simp),eventually_eventually_nhds.mpr he] with z hz e
  have p : g ∘ f =ᶠ[𝓝 z] id := e
  have hf := (hz.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))).hasDerivAt
  have cmp := ((toD hg hn) _).hasDerivAt.comp z hf
  rw [mul_comm,← cmp.deriv,p.deriv_eq,deriv_id]

theorem dc (h : ContDiffAt ℝ n f a) (hn : 1 ≤ n) : ContinuousAt (deriv f) a := by
  have e := (h.fderiv_right (m := 0) (by rw [zero_add]; exact_mod_cast hn))
  exact (e.clm_apply (contDiffAt_const (c := (1 : ℝ)))).continuousAt
end Interpolation
end
end

/-! ## Estimates -/
section
noncomputable section
namespace Rules
open Set Filter Topology MeasureTheory
variable {f : ℝ → ℝ} {n : ℕ} {a M K : ℝ}

theorem jbound (k : ℕ) (ha : |a| ≤ M) (h : ∀ y, |y| ≤ M → |f y| ≤ K)
    (x : ℝ) (hx : |x| ≤ M) : |J k f a x| ≤ K := by
  unfold J
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) ?_).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have t0 := ht.1.le
  have t1 := ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg t0]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ t0 t1)).trans (h _ ?_)
  rw [abs_le] at ha hx ⊢
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ha.1),
    mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr ha.2)]

theorem jiter (k : ℕ) (h : S n f) :
    deriv^[n] (J k f a) = J (k+n) (deriv^[n] f) a := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show deriv (J k f a) = J (k+1) (deriv f) a from
        funext fun x => (jd k a x (lower 1 h (by omega))).deriv,
      ih _ (down n h), show k+1+n = k+n.succ by omega]

theorem dbound (ha : |a| ≤ M) (h : S (n+1) f)
    (hb : ∀ y, |y| ≤ M → |(deriv^[n+1] f) y| ≤ K) :
    ∀ x, |x| ≤ M → |(deriv^[n] (dslope f a)) x| ≤ K := by
  rw [slopeJ a (lower 1 h (by omega)), jiter _ (down n h)]
  exact jbound _ ha hb

theorem flip (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  by_cases e : b = a
  · rw [e]
  rw [dslope_of_ne _ e,dslope_of_ne _ (Ne.symm e),slope_def_field,slope_def_field]
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem swap (a b : ℝ) (h : S 2 f) :
    dslope (dslope f a) b = dslope (dslope f b) a := by
  by_cases e : a = b
  · rw [e]
  funext x
  have avoid : ∀ y : ℝ, ∀ᶠ z in 𝓝[≠] x, z ≠ y := by
    intro y
    by_cases q : x = y
    · subst y; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds q).filter_mono nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    ((delta b 0 (delta a 1 h)).continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ)))
    ((delta a 0 (delta b 1 h)).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [avoid a, avoid b] with z za zb
  rw [dslope_of_ne _ zb, dslope_of_ne _ za, slope_def_field, slope_def_field,
    dslope_of_ne _ za, dslope_of_ne _ zb, flip f a b, dslope_of_ne _ e]
  simp only [slope_def_field]
  have h1 := sub_ne_zero.mpr za
  have h2 := sub_ne_zero.mpr zb
  have h3 := sub_ne_zero.mpr e
  field_simp [h1,h2,h3]
  ring
end Rules
end
end

/-! ## Nodes -/
section
noncomputable section
namespace Interpolation
open Rules
variable {f : ℝ → ℝ} {n : ℕ} {a M K : ℝ}
def fold (f : ℝ → ℝ) (l : List ℝ) := l.foldl dslope f
def entry (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | a::l => fold f l a

theorem fold_perm {l r : List ℝ} (p : l.Perm r) (h : S n f) (hn : l.length ≤ n) :
    fold f l = fold f r := by
  induction p generalizing n f with
  | nil => rfl
  | cons x p ih =>
    simp only [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n => exact ih (delta x n h) (by omega)
  | swap x y l =>
    simp only [List.length_cons] at hn
    change fold (dslope (dslope f y) x) l = fold (dslope (dslope f x) y) l
    rw [Rules.swap y x (lower 2 h (by omega))]
  | trans p q u v =>
    exact (u h hn).trans (v h (p.length_eq ▸ hn))

theorem move (x : ℝ) (l : List ℝ) (h : S n f) (hn : l.length+1 ≤ n) :
    fold f (x::l) = dslope (fold f l) x := by
  have p : (x::l).Perm (l++[x]) := List.perm_append_comm (l₁ := [x])
  rw [fold_perm p h hn]
  simp [fold,List.foldl_append]

theorem entry_perm {l r : List ℝ} (p : l.Perm r) (h : S n f) (hn : l.length ≤ n+1) :
    entry f l = entry f r := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [List.length_cons] at hn
    rw [entry,entry,fold_perm p h (by omega)]
  | swap x y l =>
    simp only [List.length_cons] at hn
    rw [entry,entry,move x l h (by omega),move y l h (by omega),Rules.flip]
  | trans p q u v => exact (u hn).trans (v (p.length_eq ▸ hn))

def raw (n : ℕ) (f : ℝ → ℝ) (s : Multiset ℝ) :=
  if s.card ≤ n+1 then entry f s.toList else 0
theorem raw_list (l : List ℝ) (h : S n f) (hn : l.length ≤ n+1) :
    raw n f l = entry f l := by
  unfold raw
  rw [if_pos (by simpa using hn)]
  exact entry_perm (Multiset.coe_eq_coe.mp (Multiset.coe_toList _)) h (by simpa using hn)

theorem raw_cons (x : ℝ) (s : Multiset ℝ) (h : S n f) (hn : s.card ≤ n) :
    raw n f (x ::ₘ s) = fold f s.toList x := by
  simpa only [← Multiset.cons_coe,Multiset.coe_toList,entry] using
    raw_list (x::s.toList) h (by simpa using hn)

theorem raw_diff (x y : ℝ) (s : Multiset ℝ) (h : S n f) (hn : s.card+1 ≤ n) :
    raw n f (x ::ₘ s) - raw n f (y ::ₘ s) = (x-y) * raw n f (x ::ₘ y ::ₘ s) := by
  have q := raw_list (x::y::s.toList) h (by simp; omega)
  simp only [← Multiset.cons_coe,Multiset.coe_toList,entry] at q
  rw [raw_cons x s h (by omega),raw_cons y s h (by omega),q,move y _ h (by simpa using hn)]
  exact (sub_smul_dslope _ _ _).symm

end Interpolation
end
end

/-! ## Induction -/
section
namespace Interpolation
open Rules
variable {f : ℝ → ℝ} {M K : ℝ}

/-- The statement, induction and unfolding are supplied. Lean searches for
    the compositions in each branch. -/
theorem many (l : List ℝ) (h : S l.length f)
    (hb : ∀ y, |y| ≤ M → |(deriv^[l.length] f) y| ≤ K)
    (hl : ∀ z ∈ l, |z| ≤ M) :
    ∀ x, |x| ≤ M → |fold f l x| ≤ K := by
  induction l generalizing f with
  | nil => solve_by_elim only [h,hb,hl]
  | cons a l ih =>
    simp only [List.length_cons] at h hb
    rw [List.forall_mem_cons] at hl
    obtain ⟨ha,ht⟩ := hl
    change ∀ x, |x| ≤ M → |fold (dslope f a) l x| ≤ K
    solve_by_elim (maxDepth := 12) only [ih, h, hb, ha, ht, delta, dbound, down, lower, compact]
end Interpolation
end

/-! ## Bridge -/
section
noncomputable section
namespace Interpolation
open Filter Topology Rules Varona
variable {d n : ℕ} {f g : ℝ → ℝ} {a : ℝ}

theorem raw_bound (h : S n g) (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, ∀ s : Multiset ℝ, s.card = m → (∀ z ∈ s, |z| ≤ M) → |raw n g s| ≤ K := by
  by_cases q : m ≤ n+1
  · obtain ⟨K,hK⟩ := Transfer.derivativeBound (k := m-1) h (by omega) M
    refine ⟨max K 0, fun s hs hz => ?_⟩
    rw [raw, if_pos (by omega)]
    have hl : s.toList.length = m := by simpa using hs
    have hu : ∀ z ∈ s.toList, |z| ≤ M := by simpa using hz
    cases e : s.toList with
    | nil => simp [entry]
    | cons x l =>
      rw [e,List.length_cons] at hl
      rw [e,List.forall_mem_cons] at hu
      rw [entry]
      have r : l.length = m-1 := by omega
      refine le_trans (many l (lower _ h (by omega)) ?_ hu.2 x hu.1) (le_max_left K 0)
      rw [r]
      exact fun y hy => hK y (abs_le.mp hy)
  · exact ⟨0,fun s hs _ => by simp [raw,hs,q]⟩

def table (h : S (d+2) g) : Table ℝ d where
  dd := raw (d+2) g
  diff := fun x y s hs => raw_diff x y s h (by omega)

theorem table_val (h : S (d+2) g) (x : ℝ) : val (table h) x = g x := by
  change raw (d+2) g (x ::ₘ 0) = g x
  rw [raw_cons _ _ h (by simp)]
  simp [fold]

theorem table_slope (h : S (d+2) g) (x y : ℝ) :
    Varona.slope (table h) x y = dslope g x y := by
  change raw (d+2) g (x ::ₘ y ::ₘ 0) = _
  rw [raw_cons _ _ h (by simp), Rules.flip]
  simp [fold]

theorem chart_of_smooth (h : ContDiffAt ℝ (↑(d+2 : ℕ)) f a)
    (root : f a = 0) (nz : deriv f a ≠ 0) :
    ∃ G : Table ℝ d, val G 0 = a ∧ Chart f G := by
  obtain ⟨g,hg,he⟩ := inverse h nz (by omega)
  have eg := he.self_of_nhds
  rw [root] at eg
  have v : val (table hg) 0 = a := (table_val hg 0).trans eg
  refine ⟨table hg,v,?_⟩
  constructor
  · rwa [v]
  · rw [v]; exact h.differentiableAt (by simp)
  · rwa [v]
  · rw [v]; exact dc h (by omega)
  · rw [v]; simpa only [table_val] using he
  · rw [v]; simpa only [table_slope,dslope_same] using derivativeId h (by omega) hg he
  · have t : target (table hg) = dslope g 0 := funext (table_slope hg 0)
    rw [t]
    exact Transfer.diagonal 0 hg (by omega)
  · exact raw_bound hg

end Interpolation
namespace Varona
open Filter Topology
theorem smooth_certificate (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧
      (1 ≤ d → W 1 = Test.first) ∧ (2 ≤ d → W 2 = Test.second) ∧
      (∀ (f : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ (↑(d+2 : ℕ)) f a →
        f a = 0 → deriv f a ≠ 0 →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        |(runAt f W z (d+1)).1 - a| ≤ K * |z - a|^(2^(d+1) : ℕ)) ∧
      Test.Final W d ∧
      (∃ J : Jet Test.A, Test.Trial W d J Test.u Test.t ∧
        ¬ Test.h^(2^(d+1)+1 : ℕ) ∣ Test.output W d J Test.u Test.t) ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Test.Final V d →
      ∀ j, j ≤ d → V j = W j := by
  obtain ⟨W,h0,hl,h1,h2,hb,hf,hs,hu⟩ := certificate d
  refine ⟨W,h0,hl,h1,h2,?_,hf,hs,hu⟩
  intro f a h hr hn
  obtain ⟨G,he,hG⟩ := Interpolation.chart_of_smooth h hr hn
  simpa only [he] using hb f G hG
end Varona
end
end

/-! ## Holomorphic -/
section
noncomputable section
namespace Varona.Cx
open Filter Topology Metric

theorem chart (d : ℕ) {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a)
    (root : f a = 0) (nz : deriv f a ≠ 0) :
    ∃ G : Branch d, val G 0 = a ∧ Chart f G := by
  have hc : ContDiffAt ℂ 1 f a := h.contDiffAt
  have e := (hc.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt_equiv nz
  let g := hc.localInverse e one_ne_zero
  have hg : ContDiffAt ℂ 1 g 0 := by
    have H : ContDiffAt ℂ 1 g (f a) := hc.to_localInverse e one_ne_zero
    rwa [root] at H
  have he : ∀ᶠ z in 𝓝 a, g (f z) = z :=
    (hc.hasStrictFDerivAt' e one_ne_zero).eventually_left_inverse
  have eg := he.self_of_nhds
  rw [root] at eg
  have hd : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ g z :=
    (hg.eventually (by simp)).mono fun _ hz => hz.differentiableAt one_ne_zero
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hd
  let G : Branch d := ⟨g,r,hr,fun z hz => (hb hz).differentiableWithinAt⟩
  have v : val G 0 = a := eg
  refine ⟨G,v,?_⟩
  constructor
  · rwa [v]
  · rw [v]; exact h.differentiableAt
  · rwa [v]
  · rw [v]; exact h.deriv.continuousAt
  · rw [v]; exact he
  · rw [v]
    rw [← root] at hd
    filter_upwards [h.eventually_analyticAt,eventually_eventually_nhds.mpr he,
      h.continuousAt.eventually hd] with z hz ht hu
    have eq : g ∘ f =ᶠ[𝓝 z] id := ht
    have hc' := hu.hasDerivAt.comp z hz.differentiableAt.hasDerivAt
    change deriv f z * dslope g (f z) (f z) = 1
    rw [dslope_same,mul_comm,← hc'.deriv,eq.deriv_eq,deriv_id]
  · exact continuousAt_dslope_same.mpr (hg.differentiableAt one_ne_zero)
end Varona.Cx

namespace Varona
open Filter Topology

/-- A common sequence of integer weights at each depth works over both fields.
    The analytic estimates concern order at least 2^(d+1). -/
theorem both_fields (d : ℕ) :
    ∃ W : ℕ → P, W 0 = 1 ∧ (∀ j, j ≤ d → Low (2^j) (W j)) ∧
      (1 ≤ d → W 1 = Test.first) ∧ (2 ≤ d → W 2 = Test.second) ∧
      (∀ (f : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ (↑(d+2 : ℕ)) f a →
        f a = 0 → deriv f a ≠ 0 →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        |(runAt f W z (d+1)).1 - a| ≤ K * |z - a|^(2^(d+1) : ℕ)) ∧
      (∀ (f : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ f a → f a = 0 → deriv f a ≠ 0 →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        ‖(Cx.runAt f W z (d+1)).1 - a‖ ≤ K * ‖z - a‖^(2^(d+1) : ℕ)) ∧
      Test.Final W d ∧
      (∃ J : Jet Test.A, Test.Trial W d J Test.u Test.t ∧
        ¬ Test.h^(2^(d+1)+1 : ℕ) ∣ Test.output W d J Test.u Test.t) ∧
      ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Test.Final V d →
      ∀ j, j ≤ d → V j = W j := by
  obtain ⟨W,h0,good,low,order⟩ := local_convergence_order d
  refine ⟨W,h0,low,fun h => Test.first_eq h0 (fun j hj => good j (by omega)),
    fun h => Test.second_eq h0 (fun j hj => good j (by omega)),?_,?_,
    Test.good_final good,Test.sharp good,fun _ => Test.final_forces good⟩
  · intro f a h hr hn
    obtain ⟨G,he,hG⟩ := Interpolation.chart_of_smooth h hr hn
    simpa only [he] using order f G hG
  · intro f a h hr hn
    obtain ⟨G,he,hG⟩ := Cx.chart d h hr hn
    simpa only [he] using Cx.estimate hG good
end Varona
end
end

/-! ## Limit -/
section
namespace Varona.Cx
open Filter Topology MvPolynomial
variable {d : ℕ} {f : ℂ → ℂ} {G : Branch d} (W : ℕ → P)

theorem aevaluation {a : ℂ} (t : ℂ → ℕ → ℂ) (p : P)
    (ht : ∀ j, AnalyticAt ℂ (fun z => t z j) a) :
    AnalyticAt ℂ (fun z => ev (t z) p) a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂Hom_C]; exact analyticAt_const
  | add p q x y => simp only [map_add]; exact x.add y
  | mul_X p j x => simp only [map_mul,evalX]; exact x.mul (ht j)

theorem aux_analytic (C : Chart f G) (hf : AnalyticAt ℂ f (val G 0)) (i : ℕ) :
    let a := val G 0
    AnalyticAt ℂ (fun z => (auxAt f G W z i).1) a ∧
    ∀ j, AnalyticAt ℂ (fun z => (auxAt f G W z i).2 j) a := by
  induction i with
  | zero => exact ⟨analyticAt_id,fun _ => analyticAt_const⟩
  | succ i ih =>
    let a := val G 0
    let s := fun z => auxAt f G W z i
    let y := fun z => stepPoint f W z i (s z)
    obtain ⟨h1,h2⟩ := ih
    have h0 : (s a).1 = a := (aux_properties W C i).1
    have hh : y a = a := (aux_properties W C (i+1)).1
    have fs := hf.comp_of_eq h1 h0
    have ce := aevaluation (fun z => (s z).2) (W i) h2
    have ci := hf.deriv.inv C.simple
    have cy : AnalyticAt ℂ y a := h1.sub ((fs.mul ci).mul ce)
    have fy := hf.comp_of_eq cy hh
    have hy : f (y a) = 0 := by rw [hh]; exact C.root
    have hs : f (s a).1 = 0 := by rw [h0]; exact C.root
    have hm := Metric.closedBall_mem_nhds (0:ℂ) G.pos
    have ha : AnalyticAt ℂ (target G) 0 :=
      ((Complex.differentiableOn_dslope hm).mpr G.holo).analyticAt hm
    have ct := ha.comp_of_eq fs hs
    have cu := ha.comp_of_eq fy hy
    refine ⟨cy,?_⟩
    intro j
    simp only [auxAt]
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      exact (ct.sub (ci.mul ce)).div cu (by change target G (f (y a)) ≠ 0; rw [hy]; exact slope_zero C)
    · simp only [Function.update_of_ne hj]
      exact h2 j

theorem limit_of_estimate {a : ℂ} (hf : AnalyticAt ℂ f a) (hr : f a = 0) (hn : deriv f a ≠ 0)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
      ‖(runAt f W z (d+1)).1 - a‖ ≤ K * ‖z - a‖^(2^(d+1) : ℕ)) :
    ∃ c : ℂ, Tendsto (fun z => ((runAt f W z (d+1)).1 - a) /
        (z - a)^(2^(d+1) : ℕ)) (𝓝[≠] a) (𝓝 c) := by
  obtain ⟨G,he,C⟩ := chart d hf hr hn
  subst a
  let a := val G 0
  let p := (2^(d+1) : ℕ)
  let A := fun z => (auxAt f G W z (d+1)).1
  let q := fun z => (A z - a) / (z-a)^p
  have ha : AnalyticAt ℂ A a := (aux_analytic W C hf (d+1)).1
  have eq : ∀ᶠ z in 𝓝[≠] a, A z = (runAt f W z (d+1)).1 := by
    filter_upwards [(eventually_safe W C).filter_mono nhdsWithin_le_nhds] with z S
    exact ((literal S (d+1) le_rfl).elim (fun h => congrArg Prod.fst h) (fun h => h.1)).symm
  have hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ q z := by
    filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz nz
    exact (hz.differentiableAt.sub_const a).div (((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const a).pow p)
      (pow_ne_zero _ (sub_ne_zero.mpr nz))
  obtain ⟨K,_,hk⟩ := h
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun z => ‖q z - q a‖ := by
    refine ⟨K+‖q a‖,eventually_map.mpr ?_⟩
    filter_upwards [eq,hk.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z e b nz
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ le_rfl
    unfold q
    rw [e,norm_div,norm_pow]
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr nz)) _)).mpr b
  refine ⟨_,(Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb).congr' ?_⟩
  filter_upwards [eq] with z e
  unfold q
  rw [e]
end Varona.Cx
end

/-! ## AllDepths -/
section
namespace Varona
noncomputable section
open Filter Topology
def canonical (j : ℕ) := (weights j).choose j

theorem agrees {d : ℕ} {W : ℕ → P} (g : ∀ i, i ≤ d → GoodAt W i)
    (j : ℕ) (hj : j ≤ d) : canonical j = W j :=
  Test.unique_prefix j (weights j).choose_spec.2 (fun i hi => g i (hi.trans hj)) j le_rfl

theorem real_same {W : ℕ → P} {d : ℕ} (g : ∀ i, i ≤ d → GoodAt W i)
    (f : ℝ → ℝ) (z : ℝ) (n : ℕ) (hn : n ≤ d+1) :
    runAt f canonical z n = runAt f W z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runAt, runAt, ih (by omega)]
    simp only [stepPoint,agrees g n (by omega)]

theorem complex_same {W : ℕ → P} {d : ℕ} (g : ∀ i, i ≤ d → GoodAt W i)
    (f : ℂ → ℂ) (z : ℂ) (n : ℕ) (hn : n ≤ d+1) :
    Cx.runAt f canonical z n = Cx.runAt f W z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cx.runAt, Cx.runAt, ih (by omega)]
    simp only [Cx.stepPoint,agrees g n (by omega)]

/-- One infinite sequence, independent of the requested depth or field. -/
theorem all_depths :
    canonical 0 = 1 ∧ canonical 1 = Test.first ∧ canonical 2 = Test.second ∧
    (∀ i, Low (2^i) (canonical i)) ∧ ∀ d : ℕ,
    (∀ (f : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ (↑(d+2 : ℕ)) f a →
      f a = 0 → deriv f a ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
      |(runAt f canonical z (d+1)).1 - a| ≤ K * |z - a|^(2^(d+1) : ℕ)) ∧
    (∀ (f : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ f a → f a = 0 → deriv f a ≠ 0 →
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        ‖(Cx.runAt f canonical z (d+1)).1 - a‖ ≤ K * ‖z - a‖^(2^(d+1) : ℕ)) ∧
      ∃ c : ℂ, Tendsto (fun z => ((Cx.runAt f canonical z (d+1)).1 - a) /
          (z - a)^(2^(d+1) : ℕ)) (𝓝[≠] a) (𝓝 c)) ∧
    ∀ V : ℕ → P, (∀ j, j ≤ d → Low (2^j) (V j)) → Test.Final V d →
    ∀ j, j ≤ d → V j = canonical j := by
  obtain ⟨U,hu,gu⟩ := weights 2
  refine ⟨(weights 0).choose_spec.1,(agrees gu 1 (by decide)).trans
    (Test.first_eq hu (fun i hi => gu i (by omega))),
    (agrees gu 2 le_rfl).trans (Test.second_eq hu gu),
    fun i => ((weights i).choose_spec.2 i le_rfl).1,?_⟩
  intro d
  obtain ⟨W,_,g,_,order⟩ := local_convergence_order d
  refine ⟨?_,?_,fun V l t j hj => (Test.final_forces g l t j hj).trans (agrees g j hj).symm⟩
  · intro f a hf hr hn
    obtain ⟨G,he,hG⟩ := Interpolation.chart_of_smooth hf hr hn
    simp only [real_same g f _ (d+1) le_rfl]
    simpa only [he] using order f G hG
  · intro f a hf hr hn
    obtain ⟨G,he,hG⟩ := Cx.chart d hf hr hn
    simp only [complex_same g f _ (d+1) le_rfl]
    have b := Cx.estimate hG g
    rw [he] at b
    exact ⟨b,Cx.limit_of_estimate W hf hr hn b⟩
end
end Varona
end

/-! ## Free -/
section
namespace Varona.Free
noncomputable section
/-- The j-th correction may see only ratios indexed below j.
    This support condition imposes no degree cutoff. -/
def Uses (j : ℕ) (p : P) := ∀ {R : Type} [CommRing R] (x y : ℕ → R),
    (∀ k, k < j → x k = y k) → ev x p = ev y p

def LocalRule (W : ℕ → P) (i : ℕ) :=
  Uses i (W i) ∧ ∀ {R : Type} [CommRing R] {d : ℕ} (G : Table R d)
    (u t : ℕ → R), i ≤ d → Prefix G u t W i → slope G (u 0) (u 0) = 1 →
    (∀ j, j < i → u 0 ^ (2^j : ℕ) ∣ t j) →
    u 0 ^ (2^i : ℕ) ∣ ev t (W i) - target G (u i)

def wanted (W : ℕ → P) (i : ℕ) : P :=
  if i = 0 then 1 else cut (raw W i (2^i) i 0) (2^i)
def Matches (W : ℕ → P) (i : ℕ) := cut (W i) (2^i) = wanted W i

theorem want_low (W : ℕ → P) (i : ℕ) : Low (2^i) (wanted W i) := by
  unfold wanted
  split
  · simpa using Low.const (m:=2^i) 1 (by positivity)
  · exact (cut_spec ..).1

variable {W : ℕ → P} {i d : ℕ}
theorem desired (prev : ∀ j, j < i → Uses j (W j)) {R : Type} [CommRing R]
    (G : Table R d) (u t : ℕ → R) (hd : i ≤ d) (H : Prefix G u t W i)
    (hn : slope G (u 0) (u 0) = 1)
    (ht : ∀ j, j < i → u 0 ^ (2^j : ℕ) ∣ t j) :
    u 0 ^ (2^i : ℕ) ∣ ev t (wanted W i) - target G (u i) := by
  by_cases z : i=0
  · subst i
    rw [wanted, if_pos rfl,map_one, ← hn, pow_zero, pow_one, slope, target, slope,
      G.diff _ _ _ (by simp), sub_zero]
    exact dvd_mul_right _ _
  have hi : 0 < i := by omega
  rw [wanted, if_neg z]
  let s := fun j => if j < i then t j else 0
  have eq : ∀ j, j < i → s j = t j := fun j hj => if_pos hj
  have same : ∀ j, j ≤ i → ∀ k, 2^k < (2:ℕ)^j → s k = t k := by
    intro j hj k hk
    apply eq
    by_contra hb
    exact (not_le_of_gt hk) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : ∀ j, u 0 ^ (2^j : ℕ) ∣ s j := by
    intro j
    by_cases hj : j < i
    · rw [eq j hj]; exact ht j hj
    · simp [s,hj]
  have HW : Prefix G u s W i := by
    refine ⟨fun j hj => by rw [eq j hj]; exact H.chain _ hj, ?_, H.reg⟩
    intro j hj
    rw [H.move j hj, prev j hj s t (fun k hk => eq k (by omega))]
  have sm : ∀ j, u 0 ∣ s j :=
    fun j => dvd_trans (dvd_pow_self _ (by positivity : (2:ℕ)^j ≠ 0)) (hs j)
  have a := raw_spec HW sm hn hi hd (2^i) i 0 (by omega)
  have b := (cut_spec (raw W i (2^i) i 0) (2^i)).2 (u 0) s hs
  have c := dvd_mul_of_dvd_left (size_data H ht).2
    (G.dd (0 ::ₘ u i ::ₘ seg u 0 (i+1)))
  rw [← (cut_spec _ _).1.congr (same i le_rfl)]
  convert dvd_sub (dvd_sub a b) c using 1
  unfold cell
  ring


theorem local_of_match (scope : ∀ j, j ≤ i → Uses j (W j)) (ok : Matches W i) :
    LocalRule W i := by
  refine ⟨scope i le_rfl,?_⟩
  intro R inst d G u t hd H hn ht
  have a := desired (fun j hj => scope j hj.le) G u t hd H hn ht
  let s := fun j => if j < i then t j else 0
  have eq : ∀ j, j < i → s j = t j := fun j hj => if_pos hj
  have hs : ∀ j, u 0 ^ (2^j : ℕ) ∣ s j := by
    intro j
    by_cases hj : j < i
    · rw [eq j hj]; exact ht j hj
    · simp [s,hj]
  have b := (cut_spec (W i) (2^i)).2 _ s hs
  unfold Matches at ok
  have he : ev s (wanted W i) = ev t (wanted W i) := by
    refine (want_low W i).congr (fun k hk => eq k ?_)
    by_contra hb
    exact (not_le_of_gt hk) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [scope i le_rfl s t eq,ok,he] at b
  simpa only [sub_add_sub_cancel] using dvd_add b a

section
variable {R : Type} [CommRing R] {G : Table R d} {u t : ℕ → R}
theorem ratio_size (H : Run G u t W) (hw : ∀ j, j ≤ d → LocalRule W j)
    (i : ℕ) (hi : i ≤ d) : u 0 ^ (2^i : ℕ) ∣ t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have H' : Prefix G u t W i := ⟨fun j hj => H.chain j (by omega),
      fun j hj => H.move j (by omega), fun j hj => H.reg j (by omega)⟩
    have h := (hw i hi).2 G u t hi H' H.start (fun j hj => ih j hj (by omega))
    have step : ev t (W i) - target G (u i) = -(t i * target G (u (i+1))) := by
      apply H.reg i (by omega)
      change u i * _ = u i * _
      have hnext := atRoot G (u (i+1))
      rw [H.chain i (by omega)] at hnext
      have move := H.move i (by omega)
      rw [H.chain i (by omega)] at move
      rw [H.chain i (by omega)]
      linear_combination -move + atRoot G (u i) - hnext
    rw [step, dvd_neg, (H.invertible _ (by omega)).dvd_mul_right] at h
    exact h


end
open Test Jet PowerSeries
variable {J : Jet A} {v r : ℕ → A}
theorem extend_volume (L : ∀ j, j ≤ i → Uses j (W j)) (b : Bound W (i+1))
    (H : Trial W i J v r) :
    h^(2^(i+2) : ℕ) ∣ volume v i * output W i J v r := by
  obtain ⟨y,hy⟩ := next_ratio J H.norm (v i) (ev r (W i))
    (inherited H _ le_rfl) (H.nonzero _ le_rfl)
  let z := v i*y
  let w := Function.update v (i+1) z
  let s := Function.update r i y
  have we (j : ℕ) (hj : j ≤ i) : w j = v j := Function.update_of_ne (by omega) _ _
  have wn : w (i+1) = z := Function.update_self ..
  have se (j : ℕ) (hj : j < i) : s j = r j := Function.update_of_ne hj.ne _ _
  have seq (j : ℕ) (hj : j ≤ i) : ev s (W j) = ev r (W j) := by
    exact L j hj s r (fun k hk => se k (by omega))
  have out : output W i J v r = z*target (J.table 0) z := by
    have hh : J.atPt z - J.atPt 0 = z * target (J.table 0) z := atRoot (J.table 0) z
    change J.atPt (v i) - J.atPt z = _ at hy
    unfold output
    linear_combination hy + hh
  rw [out,← mul_assoc]
  by_cases nz : z = 0
  · simp [nz]
  have hw : Trial W (i+1) J w s := by
    refine ⟨(we _ (by omega)).trans H.start,H.norm,?_,?_,?_⟩
    · intro j hj
      by_cases hj' : j = i+1
      · rwa [hj',wn]
      rw [we j (by omega)]; exact H.nonzero _ (by omega)
    · intro j hj
      rw [we j (by omega)]
      by_cases hj' : j=i
      · subst j; rw [wn]; unfold s; rw [Function.update_self]
      rw [we _ (by omega), se _ (by omega), H.rel _ (by omega)]
    · intro j hj
      rw [seq j (by omega),we j (by omega)]
      by_cases hj' : j=i
      · subst j; rw [wn]; exact hy
      rw [we _ (by omega),H.move _ (by omega)]
  have vv : volume w (i+1) = -(volume v i*z) := by
    have ve := vol_eq w v i we
    unfold volume at *
    rw [vanish,shift_pt,wn,ve]; ring
  have hdiv := b _ _ _ hw
  rw [vv,dvd_neg] at hdiv
  exact dvd_mul_of_dvd_left hdiv _

theorem backward_volume (L : ∀ j, j ≤ i → Uses j (W j)) (b : Bound W (i+1)) :
    Bound W i := by
  intro J v r H
  have both := dvd_sub (extend_volume L b H) (extend_volume L b (changed H))
  rw [← mul_sub,difference H,pow_succ 2 (i+1),mul_two] at both
  exact dvd_square _ _ both

theorem all_volumes {d : ℕ} (L : ∀ j, j ≤ d → Uses j (W j))
    (F : Final W d) (k : ℕ) (hk : k ≤ d) : Bound W k := by
  induction hk using Nat.decreasingInduction with
  | self => exact initial_bound F
  | of_succ j hj ih => exact backward_volume (fun l hl => L _ (by omega)) ih

theorem early (L : ∀ j, j ≤ d → Uses j (W j)) (F : Final W d)
    (hi : i ≤ d) (H : Trial W i J u t) : h^(2^(i+1) : ℕ) ∣ output W i J u t := by
  by_cases e : i=d
  · subst i; exact F J u t H
  have he := extend_volume (fun j hj => L j (by omega : j ≤ d))
    (all_volumes L F (i+1) (by omega)) H
  obtain ⟨a,ha,hv⟩ := vol_size i
  rw [hv, mul_assoc,pow_succ 2 (i+1),mul_two,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), ha.dvd_mul_left] at he
  exact he

theorem generic (i : ℕ) (hi : i ≤ d) (good : ∀ j, j < i → LocalRule W j) :
    ∃ J : Jet A, J.diag (u 0) = 1 ∧ Prefix (J.table d) u t W i := by
  induction i with
  | zero =>
    exact ⟨(oneJ A).shift 0, by simp, fun _ hj => by omega,fun _ hj => by omega,
      fun _ hj => by omega⟩
  | succ i ih =>
    obtain ⟨J,hn,H⟩ := ih (by omega) (fun j hj => good j (by omega))
    have hg := (good i (by omega)).2 (J.table d) u t (by omega) H hn (fun j _ => td j)
    obtain ⟨a,ha,he⟩ := u_size i
    obtain ⟨b,hb,hf⟩ := u_size (i+1)
    have hdiff : h^(2^(i+1) : ℕ) ∣ J.atPt (u i) - J.atPt (u (i+1)) - u i * ev t (W i) := by
      have dd : h^(2^i : ℕ) ∣ u i := ⟨a,he⟩
      have dg := mul_dvd_mul dd hg
      rw [show u 0 = h from rfl, ← pow_add, ← mul_two, ← pow_succ] at dg
      have db : h^(2^(i+1) : ℕ) ∣ u (i+1) := ⟨b,hf⟩
      have dh := dvd_mul_of_dvd_left db (target (J.table d) (u (i+1)))
      have eq : J.atPt (u i) - J.atPt (u (i+1)) - u i*ev t (W i) =
          -(u i*(ev t (W i) - target (J.table d) (u i))) -
          u (i+1)*target (J.table d) (u (i+1)) := by
        change val (J.table d) (u i) - val (J.table d) (u (i+1)) - _ = _
        linear_combination atRoot (J.table d) (u i) - atRoot (J.table d) (u (i+1))
      rw [eq]
      exact dvd_sub (dvd_neg.mpr dg) dh
    obtain ⟨c,hc,hv⟩ := vanish_size i (i+1) (by omega)
    have dd : (vanish u i).atPt (u (i+1)) ∣ h^(2^(i+1) : ℕ) := by
      rw [hv]
      obtain ⟨z,hz⟩ := hc.exists_right_inv
      exact ⟨z,by rw [mul_assoc,hz,mul_one]⟩
    have hdiff := dd.trans hdiff
    obtain ⟨q,hq⟩ := hdiff
    refine ⟨J.mix (vanish u i) q, by simp [vanish_diag,hn],fun _ _ => rfl,?_,?_⟩
    · intro j hj
      change (J.mix _ _).atPt _ - (J.mix _ _).atPt _ = _
      rw [mix_pt,mix_pt,vanish_pt _ _ _ (by omega),mul_zero,add_zero]
      by_cases hji : j = i
      · subst j; linear_combination hq
      · rw [vanish_pt _ _ _ (by omega),mul_zero,add_zero]
        exact H.move j (by omega)
    · intro j _ x y e
      exact mul_left_cancel₀ (u_ne j) e

theorem sufficient (gw : ∀ j, j ≤ d → LocalRule W j) : Final W d := by
  intro L v r H
  have ht : ∀ j, j < d → v 0 ^ (2^j : ℕ) ∣ r j := by
    intro j hj
    cases d with
    | zero => omega
    | succ d =>
      have hr : Run (L.table d) v r W :=
        ⟨as_prefix H d,by rw [H.start]; exact H.norm,
          fun k hk => unit_target L H.norm _ (inherited H k hk) d⟩
      exact ratio_size hr (fun k hk => gw _ (by omega)) j (by omega)
  have hc := (gw d le_rfl).2 _ _ _ le_rfl (as_prefix H d)
    (by rw [H.start]; exact H.norm) ht
  have hm := mul_dvd_mul (size_data (as_prefix H d) ht).1 hc
  rw [H.start,← pow_add,← mul_two,← pow_succ] at hm
  have ho : output W d L v r = -(v d * (ev r (W d) - target (L.table d) (v d))) := by
    change val (L.table d) (v d) - _ - val (L.table d) 0 = _
    linear_combination atRoot (L.table d) (v d)
  rw [ho,dvd_neg]
  exact hm


theorem necessary (scope : ∀ j, j ≤ d → Uses j (W j)) (hw : Final W d)
    (k : ℕ) (hk : k ≤ d) : Matches W k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev := fun j (hj : j < k) => local_of_match (W:=W)
      (fun l hl => scope l (by omega)) (ih j hj (by omega))
    obtain ⟨J,hn,H⟩ := generic (W:=W) k hk prev
    have tr : Trial W k J u t := ⟨rfl,hn,fun j _ => u_ne j,H.chain,H.move⟩
    have b := early scope hw hk tr
    have a := desired (fun j hj => scope j (by omega)) (J.table d) u t hk H hn (fun j _ => td j)
    have c := mul_dvd_mul (size_data H (fun j _ => td j)).1 a
    rw [show u 0 = h from rfl,← pow_add,← mul_two,← pow_succ] at c
    have e : h^(2^(k+1) : ℕ) ∣ u k*(ev t (W k)-ev t (wanted W k)) := by
      convert dvd_neg.mpr (dvd_add b c) using 1
      unfold output
      change _ = -(Varona.val (J.table d) (u k) - _ - Varona.val (J.table d) 0 + _)
      linear_combination atRoot (J.table d) (u k)
    obtain ⟨q,hq,eq⟩ := u_size k
    rw [eq,mul_assoc,pow_succ,mul_two,pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), hq.dvd_mul_left] at e
    have j := (cut_spec (W k) (2^k)).2 h t td
    apply separate (cut_spec ..).1 (want_low W k)
    convert dvd_sub e j using 1
    ring

/-- All integer tails, with each required low part computed from the actual prefix. -/
theorem classify (scope : ∀ j, j ≤ d → Uses j (W j)) :
    Final W d ↔ ∀ i, i ≤ d → Matches W i :=
  ⟨necessary scope, fun h => sufficient fun i hi =>
    local_of_match (fun j hj => scope j (hj.trans hi)) (h i hi)⟩

end
end Varona.Free
end

/-! ## TailBounds -/
section
/- Adapt the bounded-ring argument to unrestricted integer polynomials.
   Only causal dependence on earlier ratios is needed for lifting. -/
namespace Varona
noncomputable section
open Filter Topology
variable {I : Type} {d : ℕ} {W : ℕ → P}
variable {T : Table (B I) d} {u : ℕ → B I} {t : I → ℕ → ℝ}

theorem lift_extra (S : Samples T u t W) (low : ∀ j, j ≤ d → Free.Uses j (W j))
    (i : ℕ) (hi : i ≤ d+1) : ∃ r : ℕ → B I, ∀ j, j < i → ∀ x, pt x (r j) = t x j := by
  induction i with
  | zero => exact ⟨0,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := (S.inv (i+1) hi).exists_right_inv
    let a := (target T (u i) - ev r (W i)) * b
    refine ⟨Function.update r i a, ?_⟩
    intro j hj x
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      have hv : u i * a = u (i+1) := by
        have hm : val T (u i) - val T (u (i+1)) = u i * ev r (W i) := by
          apply point_ext
          intro y
          rw [S.move _ (by omega), map_mul, point_eval]
          rw [(low i (by omega)) _ (t y) (fun k hk => hr k hk y)]
        have he : u i * (target T (u i) - ev r (W i)) =
            u (i+1) * target T (u (i+1)) := by
          linear_combination hm - atRoot T (u i) + atRoot T (u (i+1))
        rw [show a = _ from rfl, ← mul_assoc, he, mul_assoc, hb, mul_one]
      apply mul_left_cancel₀ (S.nz i (by omega) x)
      rw [← map_mul, hv, S.next _ (by omega)]
    · rw [Function.update_of_ne h]
      exact hr _ (by omega) x

theorem makeExtra (S : Samples T u t W) (low : ∀ j, j ≤ d → Free.Uses j (W j)) :
    ∃ r : ℕ → B I, Run T u r W := by
  obtain ⟨r,hr⟩ := lift_extra S low (d+1) le_rfl
  refine ⟨r, ⟨⟨?_,?_,?_⟩,S.start,S.inv⟩⟩
  · intro j hj
    apply point_ext
    intro x
    rw [map_mul, hr _ hj, S.next _ (by omega)]
  · intro j hj
    apply point_ext
    intro x
    rw [S.move _ (by omega),map_mul,point_eval]
    rw [(low j (by omega)) _ (t x) (fun k hk => hr k (by omega) x)]
  · intro j hj a b hab
    apply point_ext
    intro x
    exact mul_left_cancel₀ (S.nz j (by omega) x) (by rw [← map_mul, ← map_mul]; exact congrArg (pt x) hab)

theorem extra_real (good : ∀ i, i ≤ d → Free.LocalRule W i) :
    ∀ {I : Type} (G : Table ℝ d) (hc : Controlled G) (D : B I)
    (u : ℕ → B I) (t : I → ℕ → ℝ), Samples (liftTable G hc D) u t W →
    ∃ K : ℝ, ∀ x : I, |val G (pt x (u (d+1))) - val G 0| ≤
        K * |val G (pt x (u 0)) - val G 0|^(2^(d+1) : ℕ) := by
  intro I G hc D u t S
  let T := liftTable G hc D
  obtain ⟨r,H⟩ := makeExtra S (fun j hj => (good j hj).1)
  have hm := (size_data H.toPrefix (fun j hj => Free.ratio_size H good j (by omega))).1
  have hb : u 0 ^ (2^(d+1) : ℕ) ∣ val T (u (d+1)) - val T 0 := by
    rw [atRoot]
    exact dvd_mul_of_dvd_left hm _
  have hD : IsUnit D := IsUnit.of_mul_eq_one _ S.start
  let X := fun j => liftDD G hc (u j ::ₘ 0) - liftDD G hc (0 ::ₘ 0)
  have he (j : ℕ) : val T (u j) - val T 0 = D * X j := by
    unfold X
    rw [mul_sub]
    rfl
  rw [he, hD.dvd_mul_left] at hb
  have hinit : X 0 ∣ u 0 := by
    rw [← (S.inv 0 (by omega)).dvd_mul_right, ← atRoot, he]
    exact dvd_mul_left _ _
  obtain ⟨K,hK⟩ := point_order (X 0) (X (d+1)) _
    ((pow_dvd_pow_of_dvd hinit _).trans hb)
  refine ⟨K,fun x => ?_⟩
  simpa only [X,map_sub,evalDD,Multiset.map_cons,Multiset.map_zero,map_zero,val] using hK x
variable {f : ℝ → ℝ} {G : Table ℝ d}
theorem extra_data (C : Chart f G) (low : ∀ i, i ≤ d → Free.Uses i (W i)) :
    Samples (liftTable G C.controlled (scale f G W)) (res f G W) (fun z => Q f G W z.val) W := by
  constructor
  · intro j hj z
    rw [pres z j (by omega)]
    exact z.property.2 j hj
  · intro j hj z
    rw [pres z _ (by omega), pres z _ (by omega)]
    unfold Q
    rw [stable j (j+1) (d+1) (by omega) (by omega)]
    exact update_actual z.property.1 j hj
  · intro j hj z
    have H := z.property.1
    rw [map_sub,point_val,point_val,pres z _ (by omega),pres z _ (by omega),
      H.coord _ (by omega),H.coord _ (by omega)]
    rw [(low j hj) (Q f G W z.val) (auxAt f G W z.val j).2
      (fun k hk => stable k j (d+1) hk (by omega))]
    change deriv f z.val * (auxAt f G W z.val j).1 -
      deriv f z.val * stepPoint f W z.val j (auxAt f G W z.val j) = _
    have hn := left_ne_zero_of_mul_eq_one H.normal
    unfold stepPoint U
    field_simp
    ring
  · apply point_ext
    intro z
    rw [point_slope, pres z _ (by omega), map_one]
    exact z.property.1.normal
  · intro j hj
    let a : B (Live f G W) := ⟨fun z => (deriv f z.val)⁻¹,
      |(deriv f (val G 0))⁻¹|+1, fun z => z.property.1.dinv⟩
    let b : B (Live f G W) := ⟨fun z => (target G (U f G W z.val j))⁻¹,
      |(target G 0)⁻¹|+1, fun z => z.property.1.bnd j hj⟩
    apply IsUnit.of_mul_eq_one (a*b)
    apply point_ext
    intro z
    rw [map_mul,target,point_slope,map_zero,pres z _ hj,map_mul,map_one]
    change deriv f z.val * target G (U f G W z.val j) *
      ((deriv f z.val)⁻¹ * (target G (U f G W z.val j))⁻¹) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one z.property.1.normal),
      mul_inv_cancel₀ (z.property.1.nz j hj),one_mul]

theorem extra_chart {V : ℕ → P} (good : ∀ i, i ≤ d → Free.LocalRule V i) :
    ∀ (F : ℝ → ℝ) (T : Table ℝ d), Chart F T →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (val T 0),
        |(runAt F V z (d+1)).1 - val T 0| ≤ K * |z - val T 0|^(2^(d+1) : ℕ) := by
  intro F T C
  obtain ⟨K,hK⟩ := extra_real good T C.controlled (scale F T V) _ _
    (extra_data C (fun j hj => (good j hj).1))
  refine ⟨max 1 K,by positivity,?_⟩
  filter_upwards [eventually_safe V C] with z S
  have he := (literal S (d+1) le_rfl).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
  rw [he]
  by_cases hn : ∀ j, j ≤ d → U F T V z j ≠ 0
  · let a : Live F T V := ⟨z,S,hn⟩
    have hh := hK a
    rw [pres a _ le_rfl,pres a _ (by omega),S.coord _ le_rfl,S.coord _ (by omega)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push_neg at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : ∀ n : ℕ, j ≤ n → n ≤ d+1 → U F T V z n = 0 := by
      intro n h h'
      induction n with
      | zero => have : j = 0 := by omega
                exact this ▸ hz
      | succ n ih =>
        by_cases k : j = n+1
        · exact k ▸ hz
        rw [update_actual S n (by omega), ih (by omega) (by omega), zero_mul]
    rw [← S.coord _ le_rfl,hz' _ (by omega) le_rfl,sub_self,abs_zero]
    positivity
end
end Varona

namespace Varona.Cx
open Filter Topology
noncomputable section
variable {I : Type} {d : ℕ} {W : ℕ → P}
variable {T : Table (B I) d} {u : ℕ → B I} {t : I → ℕ → ℂ}

theorem lift_extra (S : Samples T u t W) (low : ∀ j, j ≤ d → Free.Uses j (W j))
    (i : ℕ) (hi : i ≤ d+1) : ∃ r : ℕ → B I, ∀ j, j < i → ∀ x, pt x (r j) = t x j := by
  induction i with
  | zero => exact ⟨0,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := (S.inv (i+1) hi).exists_right_inv
    let a := (Varona.target T (u i) - ev r (W i)) * b
    refine ⟨Function.update r i a, ?_⟩
    intro j hj x
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      have hv : u i * a = u (i+1) := by
        have hm : Varona.val T (u i) - Varona.val T (u (i+1)) = u i * ev r (W i) := by
          apply point_ext
          intro y
          rw [S.move _ (by omega), map_mul, point_eval]
          rw [(low i (by omega)) _ (t y) (fun k hk => hr k hk y)]
        have he : u i * (Varona.target T (u i) - ev r (W i)) =
            u (i+1) * Varona.target T (u (i+1)) := by
          linear_combination hm - Varona.atRoot T (u i) + Varona.atRoot T (u (i+1))
        rw [show a = _ from rfl, ← mul_assoc, he, mul_assoc, hb, mul_one]
      apply mul_left_cancel₀ (S.nz i (by omega) x)
      rw [← map_mul, hv, S.next _ (by omega)]
    · rw [Function.update_of_ne h]
      exact hr _ (by omega) x

theorem makeExtra (S : Samples T u t W) (low : ∀ j, j ≤ d → Free.Uses j (W j)) :
    ∃ r : ℕ → B I, Run T u r W := by
  obtain ⟨r,hr⟩ := lift_extra S low (d+1) le_rfl
  refine ⟨r, ⟨⟨?_,?_,?_⟩,S.start,S.inv⟩⟩
  · intro j hj
    apply point_ext
    intro x
    rw [map_mul, hr _ hj, S.next _ (by omega)]
  · intro j hj
    apply point_ext
    intro x
    rw [S.move _ (by omega),map_mul,point_eval]
    rw [(low j (by omega)) _ (t x) (fun k hk => hr k (by omega) x)]
  · intro j hj a b hab
    apply point_ext
    intro x
    exact mul_left_cancel₀ (S.nz j (by omega) x) (by rw [← map_mul, ← map_mul]; exact congrArg (pt x) hab)

variable {f : ℂ → ℂ} {G : Branch d} {J : Jet (B (Live f G W))}
theorem extra_data (low : ∀ i, i ≤ d → Free.Uses i (W i)) (H : Matched J) :
    Samples (scaled J (scale f G W) d) (res f G W) (fun z => Q f G W z.val) W := by
  constructor
  · intro j hj z
    rw [pres z j (by omega)]
    exact z.property.2 j hj
  · intro j hj z
    rw [pres z _ (by omega), pres z _ (by omega)]
    unfold Q
    rw [stable j (j+1) (d+1) (by omega) (by omega)]
    exact update_actual z.property.1 j hj
  · intro j hj z
    have S := z.property.1
    change pt z (scale f G W * J.atPt _ - scale f G W * J.atPt _) = _
    rw [map_sub,map_mul,map_mul,jval H z _ (by omega),jval H z _ (by omega),pres z _ (by omega)]
    rw [(low j hj) (Q f G W z.val) (auxAt f G W z.val j).2
      (fun k hk => stable k j (d+1) hk (by omega))]
    change deriv f z.val * (auxAt f G W z.val j).1 -
      deriv f z.val * stepPoint f W z.val j (auxAt f G W z.val j) = _
    have hn := left_ne_zero_of_mul_eq_one S.normal
    unfold stepPoint U
    field_simp
    ring
  · apply point_ext
    intro z
    change pt z (scale f G W * J.diag (res f G W 0)) = _
    rw [map_mul,map_one,((H.nodes 0 (by omega)) z).2,pres z 0 (by omega)]
    have h := z.property.1.normal
    rw [slope,dslope_same] at h
    exact h
  · intro j hj
    let a : B (Live f G W) := ⟨fun z => (deriv f z.val)⁻¹,
      ‖(deriv f (val G 0))⁻¹‖+1, fun z => z.property.1.dinv⟩
    let b : B (Live f G W) := ⟨fun z => (target G (U f G W z.val j))⁻¹,
      ‖(target G 0)⁻¹‖+1, fun z => z.property.1.bnd j hj⟩
    apply IsUnit.of_mul_eq_one (a*b)
    apply point_ext
    intro z
    change pt z (scale f G W * Varona.target (J.table d) (res f G W j) * (a*b)) = _
    rw [map_mul,map_mul,jtarget H z j hj,map_mul,map_one]
    change deriv f z.val * target G (U f G W z.val j) *
      ((deriv f z.val)⁻¹ * (target G (U f G W z.val j))⁻¹) = 1
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one z.property.1.normal),
      mul_inv_cancel₀ (z.property.1.nz j hj),one_mul]

theorem extra_estimate (C : Chart f G) (good : ∀ i, i ≤ d → Free.LocalRule W i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (val G 0),
      ‖(runAt f W z (d+1)).1 - val G 0‖ ≤ K * ‖z - val G 0‖^(2^(d+1) : ℕ) := by
  obtain ⟨J,H⟩ := build f G W
  let D := scale f G W
  let T := scaled J D d
  let u := res f G W
  have low : ∀ i, i ≤ d → Free.Uses i (W i) := fun i hi => (good i hi).1
  have S := extra_data low H
  obtain ⟨r,R⟩ := makeExtra S low
  have hm := (size_data R.toPrefix (fun j hj => Free.ratio_size R good j (by omega))).1
  have hb : u 0 ^ (2^(d+1) : ℕ) ∣ Varona.val T (u (d+1)) - Varona.val T 0 := by
    rw [Varona.atRoot]
    exact dvd_mul_of_dvd_left hm _
  have hD : IsUnit D := IsUnit.of_mul_eq_one _ S.start
  let X := fun j => J.atPt (u j) - J.atPt 0
  have he (j : ℕ) : Varona.val T (u j) - Varona.val T 0 = D * X j := by
    unfold X
    rw [mul_sub]
    rfl
  rw [he, hD.dvd_mul_left] at hb
  have hinit : X 0 ∣ u 0 := by
    rw [← (S.inv 0 (by omega)).dvd_mul_right, ← Varona.atRoot, he]
    exact dvd_mul_left _ _
  obtain ⟨K,hK⟩ := point_order (X 0) (X (d+1)) _
    ((pow_dvd_pow_of_dvd hinit _).trans hb)
  refine ⟨max 1 K,by positivity,?_⟩
  filter_upwards [eventually_safe W C] with z S
  have e := (literal S (d+1) le_rfl).elim (fun h => congrArg Prod.fst h) (fun h => h.1)
  rw [e]
  by_cases hn : ∀ j, j ≤ d → U f G W z j ≠ 0
  · let a : Live f G W := ⟨z,S,hn⟩
    have hh := hK a
    unfold X u at hh
    rw [map_sub,map_sub,jval H a _ le_rfl,jval H a _ (by omega),jzero H a] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · push_neg at hn
    obtain ⟨j,hj,hz⟩ := hn
    have hz' : ∀ n : ℕ, j ≤ n → n ≤ d+1 → U f G W z n = 0 := by
      intro n h h'
      induction n with
      | zero => have : j = 0 := by omega
                exact this ▸ hz
      | succ n ih =>
        by_cases k : j = n+1
        · exact k ▸ hz
        rw [update_actual S n (by omega), ih (by omega) (by omega), zero_mul]
    rw [← S.coord _ le_rfl,hz' _ (by omega) le_rfl,sub_self,norm_zero]
    positivity
end
end Varona.Cx

namespace Varona.Free
open Filter Topology
/-- With arbitrary tails, a match at every stage suffices in both fields. -/
theorem analytic_sufficiency {d : ℕ} {W : ℕ → P}
    (scope : ∀ j, j ≤ d → Uses j (W j)) (ok : ∀ j, j ≤ d → Matches W j) :
    (∀ (f : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ (↑(d+2 : ℕ)) f a →
      f a = 0 → deriv f a ≠ 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
      |(runAt f W z (d+1)).1 - a| ≤ K * |z - a|^(2^(d+1) : ℕ)) ∧
    (∀ (f : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ f a → f a = 0 → deriv f a ≠ 0 →
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 a,
        ‖(Cx.runAt f W z (d+1)).1 - a‖ ≤ K * ‖z - a‖^(2^(d+1) : ℕ)) ∧
      ∃ c : ℂ, Tendsto (fun z => ((Cx.runAt f W z (d+1)).1 - a) /
          (z - a)^(2^(d+1) : ℕ)) (𝓝[≠] a) (𝓝 c)) := by
  have good : ∀ i, i ≤ d → LocalRule W i :=
    fun i hi => local_of_match (fun j hj => scope j (hj.trans hi)) (ok i hi)
  constructor
  · intro f a hf hr hn
    obtain ⟨G,he,hG⟩ := Interpolation.chart_of_smooth hf hr hn
    simpa only [he] using extra_chart good f G hG
  · intro f a hf hr hn
    obtain ⟨G,he,hG⟩ := Cx.chart d hf hr hn
    have b := Cx.extra_estimate hG good
    rw [he] at b
    exact ⟨b,Cx.limit_of_estimate W hf hr hn b⟩
end Varona.Free
end

namespace Varona
open Filter Topology
/-- Uniform local error estimates and a complex normalized error limit. -/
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
  refine ⟨canonical, all_depths.1, all_depths.2.1, all_depths.2.2.1, all_depths.2.2.2.1, ?_⟩
  intro d
  exact ⟨(all_depths.2.2.2.2 d).1, (all_depths.2.2.2.2 d).2.1⟩
end Varona

#print axioms Varona.integer_weights
