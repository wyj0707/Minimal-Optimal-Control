import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Vector.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Hom.ContinuousEval
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.LeftRight

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Basic



namespace ThreePasteFin

/-
1. Manual concatenation of coordinate vectors of type Fin n → α.
Define a pastecart-style concatenation function
for two vectors x : Fin m → α and y : Fin n → α,
producing Fin (m + n) → α. -/

def pasteFin {α : Type*} {m n : ℕ}
    (x : Fin m → α) (y : Fin n → α) : Fin (m + n) → α :=
  fun i =>
    if h : i.val < m then
      x ⟨i.val, h⟩
    else
      let k := i.val - m
      have hk : k < n := by
        have hm : m ≤ i.val := Nat.le_of_not_lt h
        exact Nat.sub_lt_left_of_lt_add hm i.isLt
      y ⟨k, hk⟩

def pasteFin_fst {α : Type*} {m n : ℕ} (z : Fin (m + n) → α) : Fin m → α :=
  fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩

def pasteFin_snd {α : Type*} {m n : ℕ} (z : Fin (m + n) → α) : Fin n → α :=
  fun j => z ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

-- ---------------- Properties of pasteFin for general types ----------------

theorem pasteFin_add {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (x x' : Fin m → α) (y y' : Fin n → α) :
    pasteFin (x + x') (y + y') = pasteFin x y + pasteFin x' y' := by
  ext i
  simp [pasteFin, Pi.add_apply]
  by_cases h : i.val < m
  · simp [h]
  · simp [h]

theorem pasteFin_smul {α : Type*} [Semiring α] {m n : ℕ} (c : α)
    (x : Fin m → α) (y : Fin n → α) :
    pasteFin (c • x) (c • y) = c • pasteFin x y := by
  ext i
  simp [pasteFin, Pi.smul_apply]

theorem pasteFin_continuous {α : Type*} [TopologicalSpace α] {m n : ℕ} :
    Continuous (fun (p : (Fin m → α) × (Fin n → α)) => pasteFin p.1 p.2) := by
  -- 1. In a Pi type, continuity is equivalent to continuity of each component.
  refine continuous_pi fun i => ?_
  -- 2. Unfold pasteFin to expose its conditional structure.
  dsimp [pasteFin]
  -- 3. Split according to whether index i is less than m.
  by_cases h : i.val < m
  · -- Case 1: i < m.
    simp only [dif_pos h]
    exact (continuous_apply (⟨i.val, h⟩ : Fin m)).comp continuous_fst
  · -- Case 2: i ≥ m.
    simp only [dif_neg h]
    exact (continuous_apply _).comp continuous_snd

theorem pasteFin_fst_continuous {α : Type*} [TopologicalSpace α] {m n : ℕ} :
    Continuous (pasteFin_fst : (Fin (m + n) → α) → (Fin m → α)) := by
  -- 1. By the product topology, it suffices to prove continuity of each coordinate map i.
  refine continuous_pi fun i => ?_
  simp only [pasteFin_fst]
  -- 2. Evaluation at a fixed index (coordinate projection) is continuous in the product function space.
  exact continuous_apply (Fin.castAdd n i)

theorem pasteFin_snd_continuous {α : Type*} [TopologicalSpace α] {m n : ℕ} :
    Continuous (pasteFin_snd : (Fin (m + n) → α) → (Fin n → α)) := by
  -- 1. Similarly reduce to componentwise continuity.
  refine continuous_pi fun j => ?_
  simp only [pasteFin_snd]
  -- 2. Apply continuity of evaluation.
  exact continuous_apply (Fin.natAdd m j)

theorem pasteFin_fst_pasteFin_eq {α : Type*} {m n : ℕ}
  (x : Fin m → α) (y : Fin n → α) :
  pasteFin_fst (pasteFin x y) = x := by
  ext i
  simp only [pasteFin_fst, pasteFin]
  have h_lt : i.val < m := i.isLt
  rw [dif_pos h_lt]

theorem pasteFin_snd_pasteFin_eq {α : Type*} {m n : ℕ}
  (x : Fin m → α) (y : Fin n → α) :
  pasteFin_snd (pasteFin x y) = y := by
  ext j
  -- pasteFin_snd selects position m + j.val.
  simp only [pasteFin_snd, pasteFin]
  -- Establish h : ¬(m + j.val < m) to select the y branch.
  have h : ¬(m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [dif_neg h]
  -- Simplify y ⟨(m + j.val) - m, _⟩ = y ⟨j.val, _⟩ = y j.
  simp only [Nat.add_sub_cancel_left]

theorem pasteFin_fst_snd_eq {α : Type*} {m n : ℕ}
  (q : Fin (m + n) → α) :
  pasteFin (pasteFin_fst q) (pasteFin_snd q) = q := by
  ext k
  unfold pasteFin pasteFin_fst pasteFin_snd
  split_ifs with h_lt
  · -- k < m
    simp
  · -- k ≥ m
    simp
    -- Verify index arithmetic: m + (k - m) = k.
    have : m + (k.val - m) = k.val := Nat.add_sub_of_le (Nat.le_of_not_lt h_lt)
    congr


-- ---------------- Properties of pasteFin on Fin n → ℝ ----------------
variable {n m : ℕ}

lemma pasteFin_add_at_component_real (a a' : Fin m → ℝ) (b b' : Fin n → ℝ) (k : Fin (m + n)) :
    (pasteFin a b + pasteFin a' b') k = pasteFin (a + a') (b + b') k := by
  -- Unfold all definitions.
  simp only [pasteFin, Pi.add_apply]
  -- Split according to the location of k.
  split_ifs with h
  · -- First m coordinates: h holds, i.e., k.val < m.
    simp
  · -- Last n coordinates: h does not hold, i.e., ¬(k.val < m).
    have hk_val_ge : m ≤ k.val := Nat.le_of_not_lt h
    have hk_val_lt : k.val < m + n := k.2
    have h_sub : k.val - m < n :=
      Nat.sub_lt_left_of_lt_add hk_val_ge hk_val_lt
    simp

lemma pasteFin_smul_at_component_real (c : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) (k : Fin (m + n)) :
    (c • pasteFin a b) k = pasteFin (c • a) (c • b) k := by
  by_cases h : k.val < m
  · let i : Fin m := ⟨k.val, h⟩
    have hk : k = Fin.castAdd n i := Fin.ext rfl
    rw [hk]
    simp [pasteFin, Pi.smul_apply]
  · have hk_val_ge : m ≤ k.val := by omega
    have hk_val_lt : k.val < m + n := k.2
    have h_sub : k.val - m < n := by omega
    let j : Fin n := ⟨k.val - m, h_sub⟩
    have hk : k = Fin.natAdd m j := Fin.ext (by
      simp [Fin.natAdd, j]
      exact (Nat.add_sub_of_le hk_val_ge).symm)
    rw [hk]
    simp [pasteFin, Pi.smul_apply]

lemma pasteFin_continuous_real :
    Continuous (fun (p : (Fin m → ℝ) × (Fin n → ℝ)) => pasteFin p.1 p.2) := by
  -- In Fin (m+n) → ℝ, continuity is characterized componentwise by the product topology.
  refine continuous_pi fun i => ?_
  simp [pasteFin]
  -- Split into i.val < m and i.val ≥ m.
  by_cases h : i.val < m
  · -- Case 1: i.val < m; use component i.val of a.
    simp [h]
    exact ((continuous_apply (⟨i.val, h⟩ : Fin m)).comp continuous_fst)
  · -- Case 2: i.val ≥ m; use component (i.val - m) of b.
    have hm : m ≤ i.val := Nat.le_of_not_lt h
    have hk : i.val - m < n := by
      exact Nat.sub_lt_left_of_lt_add hm i.isLt
    simp [h]
    exact ((continuous_apply (⟨i.val - m, hk⟩ : Fin n)).comp continuous_snd)

lemma pasteFin_fst_index_eq (i : Fin m) :
    (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩ : Fin (m + n)) = Fin.castAdd n i :=
  Fin.ext rfl

lemma pasteFin_snd_index_eq (j : Fin n) :
    (⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ : Fin (m + n)) = Fin.natAdd m j :=
  Fin.ext (by simp [Fin.natAdd])

lemma pasteFin_fst_continuous_real:
    Continuous (pasteFin_fst : (Fin (m + n) → ℝ) → (Fin m → ℝ)) := by
  -- In Fin m → ℝ, continuity is equivalent to continuity of all components.
  refine continuous_pi fun i => ?_
  -- Each component i is z ↦ pasteFin_fst z i.
  simp [pasteFin_fst, pasteFin_fst_index_eq i]
  -- This equals z ↦ z (Fin.castAdd n i), a coordinate projection.
  exact continuous_apply (Fin.castAdd n i)

lemma pasteFin_snd_continuous_real :
    Continuous (pasteFin_snd : (Fin (m + n) → ℝ) → (Fin n → ℝ)) := by
  -- In Fin n → ℝ, continuity is equivalent to continuity of all components.
  refine continuous_pi fun j => ?_
  -- Each component j is z ↦ pasteFin_snd z j.
  simp [pasteFin_snd, pasteFin_snd_index_eq j]
  -- This equals z ↦ z (Fin.natAdd m j), a coordinate projection.
  exact continuous_apply (Fin.natAdd m j)

----------------------------------------------------------------------------

/-
2. Manual concatenation of coordinate vectors of type Fin n → α.
Define a Three_pasteFin-style concatenation function
for x : Fin m → α, y : Fin n → α, and z : Fin p → α,
producing Fin (m + n + p) → α. -/

-- ---------------- Three blocks of `Fin (m + n + p) → α` and their properties ----------------

-- Extract the first m coordinates of `Fin (m + n + p) → α`.
def Three_pasteFin_fst {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) : Fin m → α :=
  fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp [Nat.add_assoc])⟩

-- Extract the middle n coordinates of `Fin (m + n + p) → α`.
def Three_pasteFin_snd {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) : Fin n → α :=
  fun j =>
    f ⟨m + j.val,
      by
        apply Nat.lt_of_lt_of_le
        · exact Nat.add_lt_add_left j.isLt m
        · simp [Nat.add_assoc]⟩

-- Extract the last p coordinates of `Fin (m + n + p) → α`.
def Three_pasteFin_trd {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) : Fin p → α :=
  fun k =>
    f ⟨m + n + k.val,
      Nat.add_lt_add_left k.isLt (m + n)⟩

def vec {α : Type*} (a : α)  (n : ℕ): Fin n → α :=
  fun _ => a

def vec0 {α : Type*} [Zero α] (n : ℕ) : Fin n → α := fun _ => 0

variable {R : Type*} [Semiring R]
variable [AddCommMonoid α] [Module R α]

-- Three-block concatenation property: Three_pasteFin_fst.
theorem Three_pasteFin_fst_isLinearMap {R : Type*} [Semiring R] {m n p : ℕ} :
IsLinearMap R (Three_pasteFin_fst : (Fin (m + n + p) → R) → (Fin m → R)) :=
{ map_add := fun f g => by
    funext i
    simp [Three_pasteFin_fst]
  map_smul := fun c f => by
    funext i
    simp [Three_pasteFin_fst]
}

theorem Three_pasteFin_fst_vec {α : Type*} (a : α) {m n p : ℕ} :
  Three_pasteFin_fst (vec a (m+n+p): Fin (m + n + p) → α) = vec a m := by
  ext i
  -- Three_pasteFin_fst selects the first m coordinates of vec.
  simp only [Three_pasteFin_fst, vec]

theorem Three_pasteFin_fst_add {α : Type*} [Add α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_fst (f + g) = Three_pasteFin_fst f + Three_pasteFin_fst g := by
  funext i
  simp [Three_pasteFin_fst, Pi.add_apply]

theorem Three_pasteFin_fst_sub {α : Type*} [AddGroup α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_fst (f - g) = Three_pasteFin_fst f - Three_pasteFin_fst g := by
  funext i
  simp [Three_pasteFin_fst, Pi.sub_apply]

theorem Three_pasteFin_fst_smul {m n p : ℕ}
  (r : R) (f : Fin (m + n + p) → α) :
  Three_pasteFin_fst (r • f) = r • Three_pasteFin_fst f := by
  funext i
  simp [Three_pasteFin_fst, Pi.smul_apply]

theorem Three_pasteFin_fst_neg {α : Type*} [Neg α]
  {m n p : ℕ} (f : Fin (m + n + p) → α) :
  Three_pasteFin_fst (-f) = - Three_pasteFin_fst f := by
  funext i
  simp [Three_pasteFin_fst, Pi.neg_apply]

variable {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
variable {ι : Type*} {s : Finset ι} {m n p : ℕ}
variable (x : ι → Fin (m + n + p) → α)

theorem Three_pasteFin_fst_sum :
    Three_pasteFin_fst (∑ i ∈ s, x i) = ∑ i ∈ s, Three_pasteFin_fst (x i) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Three_pasteFin_fst]
  exact Finset.sum_apply _ _ _

-- Three-block concatenation property: Three_pasteFin_snd.
theorem Three_pasteFin_snd_isLinearMap {R : Type*} [Semiring R] {m n p : ℕ} :
IsLinearMap R (Three_pasteFin_snd : (Fin (m + n + p) → R) → (Fin n → R)) :=
{ map_add := fun f g => by
    funext j
    simp [Three_pasteFin_snd],
  map_smul := fun c f => by
    funext j
    simp [Three_pasteFin_snd]
}

theorem Three_pasteFin_snd_vec {α : Type*} (a : α) {m n p : ℕ} :
  Three_pasteFin_snd (vec a (m + n + p) : Fin (m + n + p) → α) = vec a n:= by
  ext j
  simp only [Three_pasteFin_snd, vec]
  -- Goal: vec a ⟨m + j.val, _⟩ = a, matching the right-hand side vec a j = a.

theorem Three_pasteFin_snd_add {α : Type*} [Add α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_snd (f + g) = Three_pasteFin_snd f + Three_pasteFin_snd g := by
  funext j
  simp [Three_pasteFin_snd, Pi.add_apply]

theorem Three_pasteFin_snd_sub {α : Type*} [AddGroup α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_snd (f - g) = Three_pasteFin_snd f - Three_pasteFin_snd g := by
  funext j
  simp [Three_pasteFin_snd, Pi.sub_apply]

theorem Three_pasteFin_snd_smul {m n p : ℕ}
  (r : R) (f : Fin (m + n + p) → α) :
  Three_pasteFin_snd (r • f) = r • Three_pasteFin_snd f := by
  funext j
  simp [Three_pasteFin_snd, Pi.smul_apply]

theorem Three_pasteFin_snd_neg {α : Type*} [Neg α]
  {m n p : ℕ} (f : Fin (m + n + p) → α) :
  Three_pasteFin_snd (-f) = - Three_pasteFin_snd f := by
  funext j
  simp [Three_pasteFin_snd, Pi.neg_apply]

theorem Three_pasteFin_snd_sum :
    Three_pasteFin_snd (∑ i ∈ s, x i) = ∑ i ∈ s, Three_pasteFin_snd (x i) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Three_pasteFin_snd]
  exact Finset.sum_apply _ _ _

-- Three-block concatenation property: Three_pasteFin_trd.
theorem Three_pasteFin_trd_isLinearMap {R : Type*} [Semiring R] {m n p : ℕ} :
IsLinearMap R (Three_pasteFin_trd : (Fin (m + n + p) → R) → (Fin p → R)) :=
{ map_add := fun f g => by
    funext k
    simp [Three_pasteFin_trd],
  map_smul := fun c f => by
    funext k
    simp [Three_pasteFin_trd]
}

theorem Three_pasteFin_trd_vec {α : Type*} (a : α) {m n p : ℕ} :
  Three_pasteFin_trd (vec a (m + n + p): Fin (m + n + p) → α) = vec a p:= by
  ext k
  simp only [Three_pasteFin_trd, vec]

theorem Three_pasteFin_trd_add {α : Type*} [Add α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_trd (f + g) = Three_pasteFin_trd f + Three_pasteFin_trd g := by
  funext k
  simp [Three_pasteFin_trd, Pi.add_apply]

theorem Three_pasteFin_trd_sub {α : Type*} [Sub α]
  {m n p : ℕ} (f g : Fin (m + n + p) → α) :
  Three_pasteFin_trd (f - g) = Three_pasteFin_trd f - Three_pasteFin_trd g := by
  funext k
  simp [Three_pasteFin_trd, Pi.sub_apply]

theorem Three_pasteFin_trd_smul {m n p : ℕ}
  (r : R) (f : Fin (m + n + p) → α) :
  Three_pasteFin_trd (r • f) = r • Three_pasteFin_trd f := by
  funext k
  simp [Three_pasteFin_trd, Pi.smul_apply]

theorem Three_pasteFin_trd_neg {α : Type*} [Neg α]
  {m n p : ℕ} (f : Fin (m + n + p) → α) :
  Three_pasteFin_trd (-f) = - Three_pasteFin_trd f := by
  funext k
  simp [Three_pasteFin_trd, Pi.neg_apply]

theorem Three_pasteFin_trd_sum :
    Three_pasteFin_trd (∑ i ∈ s, x i) = ∑ i ∈ s, Three_pasteFin_trd (x i) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Three_pasteFin_trd]
  exact Finset.sum_apply _ _ _

-- ---------------- Construct `Fin (m + n + p) → α` ----------------

-- Extract the first m+n coordinates of `Fin (m + n + p) → α`.
def Three_pasteFin_fstsnd {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) : Fin (m + n) → α :=
  fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp [Nat.add_assoc])⟩

-- Concatenate `x : Fin (m+n) → α` and `y : Fin p → α` into `Fin (m + n + p) → α`.
def Three_pasteFin_fstsnd_trd {α : Type*} {m n p : ℕ}
  (x : Fin (m + n) → α) (y : Fin p → α) :
  Fin (m + n + p) → α :=
fun i =>
  if h₁ : i.val < m + n then
    x ⟨i.val, h₁⟩
  else
    let k := i.val - (m + n)
    have hk : k < p := by
      have hmn : m + n ≤ i.val := Nat.le_of_not_lt h₁
      exact Nat.sub_lt_left_of_lt_add hmn i.isLt
    y ⟨k, hk⟩

-- Extract the last n+p coordinates of `Fin (m + n + p) → α`.
def Three_pasteFin_sndtrd {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) : Fin (n + p) → α :=
fun i =>
  f ⟨m + i.val,
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt m) (by rw [← Nat.add_assoc])⟩

def Three_pasteFin {α : Type*} {m n p : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) : Fin (m + n + p) → α :=
Three_pasteFin_fstsnd_trd (pasteFin x y) z


-- Relationship between three-block concatenation and its components.
-- (Three_pasteFin_fst, Three_pasteFin_snd, Three_pasteFin_trd)

theorem Three_pasteFin_fst_Three_pasteFin {α : Type*} {m n p : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin_fst (Three_pasteFin x y z) = x := by
  unfold Three_pasteFin Three_pasteFin_fst
  -- Obtain fun i ↦ Three_pasteFin_fstsnd_trd (pasteFin x y) z ⟨i.val, _⟩.
  apply funext
  intro i
  -- The index ⟨i.val, ...⟩ satisfies i.val < m and hence i.val < m+n; select the x branch.
  -- pasteFin x y ⟨i.val, _⟩ is x i.
  have h₁ : i.val < m + n := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)
  simp only [Three_pasteFin_fstsnd_trd, h₁]
  -- In pasteFin x y ⟨i.val, h₁⟩, i.val < m selects x ⟨i.val, _⟩.
  have hx : i.val < m := i.isLt
  simp only [pasteFin, hx]
  rfl

theorem Three_pasteFin_fstsnd_Three_pasteFin_fstsnd_trd
  {α : Type*} {m n p : ℕ}
  (x : Fin (m + n) → α) (y : Fin p → α) :
  Three_pasteFin_fstsnd (Three_pasteFin_fstsnd_trd x y) = x := by
  ext i
  simp only [Three_pasteFin_fstsnd, Three_pasteFin_fstsnd_trd]
  -- Since i.val < m + n, take the then branch to obtain f i = x i.
  have h : i.val < m + n := i.isLt
  rw [dif_pos h]

theorem Three_pasteFin_fstsnd_Three_pasteFin
  {α : Type*} {m n p : ℕ} (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin_fstsnd (Three_pasteFin x y z) = pasteFin x y := by
  ext i
  simp only [Three_pasteFin, Three_pasteFin_fstsnd, Three_pasteFin_fstsnd_trd]
  -- Goal: f i = pasteFin x y i; if i.val < m + n, take the then branch.
  have h : i.val < m + n := i.isLt
  rw [dif_pos h]

theorem pasteFin_fst_Three_pasteFin_fstsnd
  {α : Type*} {m n p : ℕ} (x : Fin (m + n + p) → α) :
  pasteFin_fst (Three_pasteFin_fstsnd x) = Three_pasteFin_fst x := by
  ext i
  simp only [pasteFin_fst, Three_pasteFin_fstsnd, Three_pasteFin_fst]

theorem pasteFin_snd_Three_pasteFin_fstsnd
  {α : Type*} {m n p : ℕ} (x : Fin (m + n + p) → α) :
  pasteFin_snd (Three_pasteFin_fstsnd x) = Three_pasteFin_snd x := by
  ext j
  simp only [pasteFin_snd, Three_pasteFin_fstsnd, Three_pasteFin_snd]

theorem Three_pasteFin_fstsnd_trd_Three_pasteFin_fstsnd_Three_pasteFin_trd
  {α : Type*} {m n p : ℕ} (z : Fin (m + n + p) → α) :
  Three_pasteFin_fstsnd_trd (Three_pasteFin_fstsnd z) (Three_pasteFin_trd z) = z := by
  ext i
  simp only [Three_pasteFin_fstsnd_trd, Three_pasteFin_fstsnd, Three_pasteFin_trd]
  split_ifs with h
  · -- Case i.val < m + n.
    rfl
  · -- Case i.val ≥ m + n.
    let k := i.val - (m + n)
    have h_le : m + n ≤ i.val := Nat.le_of_not_lt h
    have eq_val : m + n + k = i.val := Nat.add_sub_cancel' h_le
    -- Prove finite-index equality: ⟨m + n + k, _⟩ = i.
    apply congrArg z
    apply Fin.ext
    exact eq_val

-- Prove an additional lemma for Three_pasteFin_fst_snd_trd.
theorem pasteFin_fst_snd_eq_fstsnd
  {α : Type*} {m n p : ℕ} (x : Fin (m + n + p) → α) :
  pasteFin (Three_pasteFin_fst x) (Three_pasteFin_snd x) = Three_pasteFin_fstsnd x := by
  ext i
  simp only [pasteFin, Three_pasteFin_fst, Three_pasteFin_snd, Three_pasteFin_fstsnd]
  split_ifs with h
  · -- Case i.val < m.
    rfl
  · -- Case i.val ≥ m.
    let j := i.val - m
    have h_le : m ≤ i.val := Nat.le_of_not_lt h
    have eq_val: m + j = i.val := Nat.add_sub_cancel' h_le
    apply congrArg x
    apply Fin.ext
    exact eq_val

theorem Three_pasteFin_fst_snd_trd
  {α : Type*} {m n p : ℕ} (x : Fin (m + n + p) → α) :
  Three_pasteFin (Three_pasteFin_fst x) (Three_pasteFin_snd x) (Three_pasteFin_trd x) = x := by
  unfold Three_pasteFin
  -- First rewrite pasteFin using Three_pasteFin_fstsnd.
  rw [pasteFin_fst_snd_eq_fstsnd]
  -- Then reconstruct x using the concatenation theorem.
  exact Three_pasteFin_fstsnd_trd_Three_pasteFin_fstsnd_Three_pasteFin_trd x

theorem Three_pasteFin_eq {α : Type*} {m n p : ℕ} {x y : Fin (m + n + p) → α} :
  x = y ↔
    Three_pasteFin_fst x = Three_pasteFin_fst y ∧
    Three_pasteFin_snd x = Three_pasteFin_snd y ∧
    Three_pasteFin_trd x = Three_pasteFin_trd y :=
by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hx, hy, hz⟩
    -- Key step: reconstruct by concatenation.
    rw [← Three_pasteFin_fst_snd_trd x, ← Three_pasteFin_fst_snd_trd y]
    -- Use congr for equality of the three components.
    rw [hx, hy, hz]

theorem Three_pasteFin_snd_Three_pasteFin
  {α : Type*} {m n p : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin_snd (Three_pasteFin x y z) = y := by
  unfold Three_pasteFin Three_pasteFin_snd
  apply funext
  intro j
  -- Simplify to Three_pasteFin_fstsnd_trd and pasteFin.
  simp only [Three_pasteFin_fstsnd_trd]
  -- Since j : Fin n, m + j.val ∈ [m,m+n), so h₁ : i.val < m+n holds.
  have h₁ : m + j.val < m + n := Nat.add_lt_add_left j.isLt m
  simp only [h₁]
  -- By pasteFin_snd, pasteFin x y ⟨m + j.val, _⟩ = y j.
  exact congrFun (pasteFin_snd_pasteFin_eq x y) j

theorem Three_pasteFin_trd_Three_pasteFin
  {α : Type*} {m n p : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin_trd (Three_pasteFin x y z) = z := by
  ext k
  simp only [Three_pasteFin, Three_pasteFin_trd, Three_pasteFin_fstsnd_trd]
  -- Let i := m + n + k.val.
  let i : Fin (m + n + p) := ⟨m + n + k.val, Nat.add_lt_add_left k.isLt (m + n)⟩
  -- i.val ≥ m + n selects the else branch.
  have h : ¬(i.val < m + n) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [dif_neg h]
  -- z ⟨(m + n + k.val) - (m + n), _⟩ = z k
  simp only [Nat.add_sub_cancel_left]

-- Logical equivalence for three-block concatenation.

theorem Forall_Three_pasteFin (α : Type*) (m n p : ℕ)
  (P : (Fin (m + n + p) → α) → Prop) :
  (∀ p : Fin (m + n + p) → α, P p) ↔
  (∀ A : Fin m → α, ∀ B : Fin n → α, ∀ C : Fin p → α, P (Three_pasteFin A B C)) :=
by
  -- Proof outline:
  -- “∀ p, P p” ⇒ “∀ A B C, P (Three_pasteFin A B C)”
  constructor
  · intro h A B C
    apply h
  · intro h p
    -- Any p can be decomposed into three blocks using concatenation and extraction.
    have := h (Three_pasteFin_fst p) (Three_pasteFin_snd p) (Three_pasteFin_trd p)
    rw [Three_pasteFin_fst_snd_trd p] at this
    exact this

theorem exists_Three_pasteFin (α : Type*) (m n p : ℕ) (P : (Fin (m + n + p) → α) → Prop) :
    (∃ f : Fin (m + n + p) → α, P f)
    ↔ (∃ A : Fin m → α, ∃ B : Fin n → α, ∃ C : Fin p → α, P (Three_pasteFin A B C)) :=
by
  constructor
  · -- Forward direction: split the full vector into three blocks.
    rintro ⟨f, hf⟩
    use Three_pasteFin_fst f, Three_pasteFin_snd f, Three_pasteFin_trd f
    exact Eq.subst (Three_pasteFin_fst_snd_trd f).symm hf
  · -- Reverse direction: reconstruct the full vector by concatenation.
    rintro ⟨A, B, C, hABC⟩
    exact ⟨Three_pasteFin A B C, hABC⟩

theorem Three_pasteFin_inj {α : Type*} {m n p : ℕ}
  (A₁ A₂ : Fin m → α) (B₁ B₂ : Fin n → α) (C₁ C₂ : Fin p → α) :
  Three_pasteFin A₁ B₁ C₁ = Three_pasteFin A₂ B₂ C₂
    ↔ A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ :=
by
  rw [Three_pasteFin_eq, Three_pasteFin_fst_Three_pasteFin, Three_pasteFin_snd_Three_pasteFin,
  Three_pasteFin_trd_Three_pasteFin]
  rw [Three_pasteFin_fst_Three_pasteFin, Three_pasteFin_snd_Three_pasteFin,
  Three_pasteFin_trd_Three_pasteFin]

-- Three-block concatenation property: Three_pasteFin_fstsnd_trd.
theorem Three_pasteFin_fstsnd_trd_vec {α : Type*} (a : α) {m n p : ℕ} :
    Three_pasteFin_fstsnd_trd (vec a (m + n)) (vec a p) = vec a (m + n + p):= by
  funext i
  simp [Three_pasteFin_fstsnd_trd, vec]

theorem Three_pasteFin_fstsnd_trd_add
  {α : Type*} [Add α] {m n p : ℕ}
  (x₁ x₂ : Fin (m + n) → α) (y₁ y₂ : Fin p → α) :
  Three_pasteFin_fstsnd_trd x₁ y₁ + Three_pasteFin_fstsnd_trd x₂ y₂
    = Three_pasteFin_fstsnd_trd (x₁ + x₂) (y₁ + y₂) := by
  funext i
  simp only [Three_pasteFin_fstsnd_trd, Pi.add_apply]
  split_ifs with h₁
  · -- Case i.val < m + n.
    rfl
  · -- Case i.val ≥ m + n.
    let k := i.val - (m + n)
    have hmn : m + n ≤ i.val := Nat.le_of_not_lt h₁
    have hk : k < p := Nat.sub_lt_left_of_lt_add hmn i.isLt
    simp only

theorem Three_pasteFin_fstsnd_trd_sub
  {α : Type*} [AddGroup α] {m n p : ℕ}
  (x₁ x₂ : Fin (m + n) → α) (y₁ y₂ : Fin p → α) :
  Three_pasteFin_fstsnd_trd x₁ y₁ - Three_pasteFin_fstsnd_trd x₂ y₂
    = Three_pasteFin_fstsnd_trd (x₁ - x₂) (y₁ - y₂) := by
  funext i
  simp only [Three_pasteFin_fstsnd_trd, Pi.sub_apply]
  split_ifs with h₁
  · -- i < m + n
    rfl
  · -- i ≥ m + n
    let k := i.val - (m + n)
    have hmn : m + n ≤ i.val := Nat.le_of_not_lt h₁
    have hk : k < p := Nat.sub_lt_left_of_lt_add hmn i.isLt
    simp only

theorem Three_pasteFin_fstsnd_trd_smul
  {R α : Type*} [SMul R α] {m n p : ℕ}
  (c : R) (x : Fin (m + n) → α) (y : Fin p → α) :
  Three_pasteFin_fstsnd_trd (c • x) (c • y) = c • Three_pasteFin_fstsnd_trd x y := by
  funext i
  simp only [Three_pasteFin_fstsnd_trd, Pi.smul_apply]
  split_ifs with h₁
  · -- i < m + n
    rfl
  · -- i ≥ m + n
    let k := i.val - (m + n)
    have hmn : m + n ≤ i.val := Nat.le_of_not_lt h₁
    have hk : k < p := Nat.sub_lt_left_of_lt_add hmn i.isLt
    simp only

theorem Three_pasteFin_fstsnd_trd_neg
  {α : Type*} [AddGroup α]
  {m n p : ℕ} (x : Fin (m + n) → α) (y : Fin p → α) :
  Three_pasteFin_fstsnd_trd (-x) (-y) = -Three_pasteFin_fstsnd_trd x y := by
  funext i
  simp only [Three_pasteFin_fstsnd_trd, Pi.neg_apply]
  split_ifs with h₁
  · -- i < m + n
    rfl
  · -- i ≥ m + n
    let k := i.val - (m + n)
    have hmn : m + n ≤ i.val := Nat.le_of_not_lt h₁
    have hk : k < p := Nat.sub_lt_left_of_lt_add hmn i.isLt
    simp only

theorem Three_pasteFin_fstsnd_trd_eq {α : Type*} {m n p : ℕ}
{x₁ x₂ : Fin (m + n) → α} {y₁ y₂ : Fin p → α} :
Three_pasteFin_fstsnd_trd x₁ y₁ = Three_pasteFin_fstsnd_trd x₂ y₂ ↔
x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    constructor
    · funext i
      have eq := congr_fun h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (m + n) p)⟩
      simp only [Three_pasteFin_fstsnd_trd] at eq
      split_ifs at eq with hi
      · exact eq
      · exfalso
        apply Nat.lt_irrefl i.val
        apply Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hi)
    · funext j
      have eq := congr_fun h ⟨m + n + j.val, Nat.add_lt_add_left j.isLt (m + n)⟩
      simp only [Three_pasteFin_fstsnd_trd] at eq
      split_ifs at eq with hi
      · exfalso
        apply Nat.lt_irrefl (m + n + j.val)
        apply Nat.lt_of_lt_of_le hi (Nat.le_add_right (m + n) j.val)
      · have h_lt : m + n + j.val - (m + n) < p := by
          rw [Nat.add_sub_cancel_left]
          exact j.isLt
        have hj_eq : ⟨m + n + j.val - (m + n), h_lt⟩ = j := by
          apply Fin.ext
          simp only [Nat.add_sub_cancel_left]
        rw [hj_eq] at eq
        exact eq
  · rintro ⟨hx, hy⟩
    subst hx
    subst hy
    rfl

theorem Three_pasteFin_fstsnd_fstsnd_trd {α : Type*} {m n p : ℕ}
  (x : Fin (m + n) → α) (y : Fin p → α) :
  Three_pasteFin_fstsnd (Three_pasteFin_fstsnd_trd x y) = x := by
  funext i
  simp only [Three_pasteFin_fstsnd, Three_pasteFin_fstsnd_trd]
  split_ifs with h
  · -- i.val < m + n holds.
    rfl
  · -- If i.val < m + n fails, it contradicts i.isLt.
    exfalso
    apply h
    exact i.isLt

theorem Three_pasteFin_trd_fstsnd_trd {α : Type*} {m n p : ℕ}
  (x : Fin (m + n) → α) (y : Fin p → α) :
  Three_pasteFin_trd (Three_pasteFin_fstsnd_trd x y) = y := by
  funext i
  simp only [Three_pasteFin_trd, Three_pasteFin_fstsnd_trd]
  -- The goal y ⟨…, …⟩ = y i reduces to equality of the indices.
  split_ifs with h
  · exfalso
    -- m + n + i.val < m + n is impossible.
    apply Nat.lt_irrefl (m + n + i.val)
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  · -- The goal becomes y ⟨m + n + i.val - (m + n), _⟩ = y i.
    apply congr_arg y
    apply Fin.ext
    simp only [Nat.add_sub_cancel_left]

theorem Three_pasteFin_fstsnd_trd_eq_alt {α : Type*} {m n p : ℕ}
  (x₁ x₂ : Fin (m + n) → α) (y₁ y₂ : Fin p → α) :
  Three_pasteFin_fstsnd_trd x₁ y₁ = Three_pasteFin_fstsnd_trd x₂ y₂ ↔
  Three_pasteFin_fstsnd (Three_pasteFin_fstsnd_trd x₁ y₁) =
  Three_pasteFin_fstsnd (Three_pasteFin_fstsnd_trd x₂ y₂) ∧
  Three_pasteFin_trd (Three_pasteFin_fstsnd_trd x₁ y₁) =
  Three_pasteFin_trd (Three_pasteFin_fstsnd_trd x₂ y₂) := by
  constructor
  · -- Forward direction: equality of concatenated vectors implies equality of projections.
    intro h
    constructor
    · rw [h]
    · rw [h]
  · -- Reverse direction: equality of projections implies equality of concatenated vectors.
    intro ⟨h₁, h₂⟩
    -- Recover x₁ = x₂ and y₁ = y₂ from the given identities.
    have x_eq : x₁ = x₂ := by
      rw [← Three_pasteFin_fstsnd_fstsnd_trd x₁ y₁,
          ← Three_pasteFin_fstsnd_fstsnd_trd x₂ y₂, h₁]
    have y_eq : y₁ = y₂ := by
      rw [← Three_pasteFin_trd_fstsnd_trd x₁ y₁,
          ← Three_pasteFin_trd_fstsnd_trd x₂ y₂, h₂]
    rw [Three_pasteFin_fstsnd_trd_eq]
    split_ands
    exact x_eq
    exact y_eq

-- Three-block concatenation property: Three_pasteFin.
theorem Three_pasteFin_vec {α : Type*} {m n p : ℕ} (a : α) :
  Three_pasteFin (vec a m: Fin m → α) (vec a n: Fin n → α) (vec a p: Fin p → α) =
  vec a (m + n + p):= by
  funext i
  dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin, vec]
  split_ifs with h₁ h₂
  all_goals { rfl }

theorem Three_pasteFin_add {α : Type*} [Add α] {m n p : ℕ}
 (x₁ x₂ : Fin m → α) (y₁ y₂ : Fin n → α) (z₁ z₂ : Fin p → α) :
  Three_pasteFin x₁ y₁ z₁ + Three_pasteFin x₂ y₂ z₂ =
  Three_pasteFin (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  funext i
  dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
  split_ifs with h₁ h₂
  -- i.val < m
  simp
  -- m ≤ i.val < m + n
  simp
  -- i.val ≥ m + n
  simp

theorem Three_pasteFin_sub {α : Type*} [Sub α] {m n p : ℕ}
 (x₁ x₂ : Fin m → α) (y₁ y₂ : Fin n → α) (z₁ z₂ : Fin p → α)  :
  Three_pasteFin x₁ y₁ z₁ - Three_pasteFin x₂ y₂ z₂ =
  Three_pasteFin (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  funext i
  dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
  split_ifs with h₁ h₂
  · simp  -- (f - g) i = f i - g i
  · simp
  · simp

theorem Three_pasteFin_smul {R : Type*} {α : Type*} [SMul R α] {m n p : ℕ} (c : R)
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin (c • x) (c • y) (c • z) = c • Three_pasteFin x y z := by
  funext i
  dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
  split_ifs with h₁ h₂
  · simp
  · simp
  · simp

theorem Three_pasteFin_neg {α : Type*} [Neg α] {m n p : ℕ}
 (x: Fin m → α) (y: Fin n → α) (z: Fin p → α) :
  - Three_pasteFin x y z = Three_pasteFin (-x) (-y) (-z) := by
  funext i
  dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
  split_ifs with h₁ h₂
  · simp  -- (-f) i = -(f i)
  · simp
  · simp

variable {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
variable {ι : Type*} {s : Finset ι} {m n p : ℕ}
variable (x : ι → Fin m → α) (y : ι → Fin n → α) (z : ι → Fin p → α)

theorem Three_pasteFin_sum :
    Three_pasteFin (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i)
      = ∑ i ∈ s, Three_pasteFin (x i) (y i) (z i) := by
  apply Three_pasteFin_eq.mpr
  constructor
  · rw [Three_pasteFin_fst_Three_pasteFin, Three_pasteFin_fst_sum]
    congr
    funext i
    rw[Three_pasteFin_fst_Three_pasteFin]
  · constructor
    · rw [Three_pasteFin_snd_Three_pasteFin, Three_pasteFin_snd_sum]
      congr
      funext i
      rw[Three_pasteFin_snd_Three_pasteFin]
    · rw [Three_pasteFin_trd_Three_pasteFin, Three_pasteFin_trd_sum]
      congr
      funext i
      rw[Three_pasteFin_trd_Three_pasteFin]

variable {R : Type*} [Semiring R]
variable {α : Type*} [AddCommMonoid α] [Module R α]
variable {q m n p : ℕ}

variable (f : (Fin q → α) → (Fin m → α))
variable (g : (Fin q → α) → (Fin n → α))
variable (h : (Fin q → α) → (Fin p → α))

theorem Three_pasteFin_fstsnd_trd_linear
  (hf : IsLinearMap R f)
  (hg : IsLinearMap R g)
  (hh : IsLinearMap R h):
  IsLinearMap R (fun x : Fin q → α =>
    Three_pasteFin_fstsnd_trd (pasteFin (f x) (g x)) (h x)) := by
 -- Unpack IsLinearMap.
  constructor
  · intro x y
    -- Use additivity of f, g, and h separately.
    rw[← Three_pasteFin]
    rw[← Three_pasteFin]
    rw[← Three_pasteFin]
    rw [Three_pasteFin_add]
    rw [hf.map_add, hg.map_add, hh.map_add]
  · intro c x
    -- Use preservation of scalar multiplication by f, g, and h separately.
    rw[← Three_pasteFin]
    rw[← Three_pasteFin]
    rw [← Three_pasteFin_smul]
    rw [hf.map_smul, hg.map_smul, hh.map_smul]

theorem Three_pasteFin_linear
  (hf : IsLinearMap R f)
  (hg : IsLinearMap R g)
  (hh : IsLinearMap R h) :
  IsLinearMap R (fun x ↦ Three_pasteFin (f x) (g x) (h x)) := by
  constructor
  · intros x y
    rw [Three_pasteFin_add]
    rw [hf.map_add, hg.map_add, hh.map_add]
  · intros c x
    rw [← Three_pasteFin_smul]
    rw [hf.map_smul, hg.map_smul, hh.map_smul]

theorem Three_pasteFin_vec0_add {α : Type*} [AddCommMonoid α] {m n p : ℕ}
(x : Fin m → α) (y : Fin n → α) (z : Fin p → α):
    Three_pasteFin_fstsnd_trd (pasteFin x y) z =
    Three_pasteFin_fstsnd_trd (pasteFin x (vec0 n)) (vec0 p) +
      Three_pasteFin_fstsnd_trd (pasteFin (vec0 m) y) (vec0 p) +
      Three_pasteFin_fstsnd_trd (pasteFin (vec0 m) (vec0 n)) z := by
  funext i
  dsimp [Three_pasteFin_fstsnd_trd, pasteFin, vec0]
  split_ifs with h1 h2
  · -- i < m + n, i.val < m
    rw [add_zero, add_zero]
  · -- i < m + n, i.val ≥ m
    rw [zero_add, add_zero]
  · -- If i ≥ m + n, the value comes from the third block z.
    simp only [add_zero, zero_add]

theorem Three_pasteFin_eq_vec {α : Type*} [AddCommMonoid α] {m n p : ℕ} (a : α)
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
  Three_pasteFin x y z = vec a (m + n + p) ↔ x = vec a m ∧ y = vec a n ∧ z = vec a p := by
  -- Use the equivalence for componentwise equality of concatenated vectors.
  apply Iff.trans Three_pasteFin_eq
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hx' : x = vec a m := calc
     x = Three_pasteFin_fst (Three_pasteFin x y z) := by rw [Three_pasteFin_fst_Three_pasteFin]
     _ = Three_pasteFin_fst (vec a (m+n+p)) := by rw [hx]
     _ = (vec a m) := by rw [Three_pasteFin_fst_vec]
    have hy' : y = vec a n := calc
     y = Three_pasteFin_snd (Three_pasteFin x y z) := by rw [Three_pasteFin_snd_Three_pasteFin]
     _ = Three_pasteFin_snd (vec a (m+n+p)) := by rw [hy]
     _ = vec a n := by rw [Three_pasteFin_snd_vec]
    have hz' : z = vec a p := calc
     z = Three_pasteFin_trd (Three_pasteFin x y z) := by rw [Three_pasteFin_trd_Three_pasteFin]
     _ = Three_pasteFin_trd (vec a (m+n+p)) := by rw [hz]
     _ = (vec a p) := by rw [Three_pasteFin_trd_vec]
    exact ⟨hx', hy', hz'⟩
  · rintro ⟨hx, hy, hz⟩
    have H : Three_pasteFin x y z = vec a (m+n+p):= by
     rw [hx, hy, hz]
     exact Three_pasteFin_vec a
    rw [H]
    exact ⟨rfl, rfl, rfl⟩

-- Three-block concatenation property: Three_pasteFin_fstsnd.
theorem Three_pasteFin_fstsnd_linear {R : Type*} {α : Type*} [Semiring R] [AddCommMonoid α] [Module R α] {m n p : ℕ}:
  IsLinearMap R (Three_pasteFin_fstsnd : (Fin (m + n + p) → α) → (Fin (m + n) → α)) := by
  constructor
  · -- Preservation of addition.
    intros f g
    funext i
    dsimp [Three_pasteFin_fstsnd]
  · -- Preservation of scalar multiplication.
    intros c f
    funext i
    dsimp [Three_pasteFin_fstsnd]

theorem Three_pasteFin_fstsnd_vec {α : Type*} {m n p : ℕ} (a : α) :
  Three_pasteFin_fstsnd (vec a (m+n+p): Fin (m + n + p) → α) = vec a (m+n):=
by
  funext i
  unfold Three_pasteFin_fstsnd vec
  -- The goal reduces to a = a.
  rfl

theorem Three_pasteFin_fstsnd_add {α : Type*} [Add α] {m n p : ℕ}
  (x y : Fin (m + n + p) → α) :
  Three_pasteFin_fstsnd (x + y) = Three_pasteFin_fstsnd x + Three_pasteFin_fstsnd y := by
  funext i
  unfold Three_pasteFin_fstsnd
  simp only [Pi.add_apply]

theorem Three_pasteFin_fstsnd_sub {α : Type*} [Sub α] {m n p : ℕ}
  (x y : Fin (m + n + p) → α) :
  Three_pasteFin_fstsnd (x - y) = Three_pasteFin_fstsnd x - Three_pasteFin_fstsnd y :=
by
  funext i
  unfold Three_pasteFin_fstsnd
  simp only [Pi.sub_apply]

theorem Three_pasteFin_fstsnd_smul {R α : Type*} [SMul R α] {m n p : ℕ}
  (c : R) (x : Fin (m + n + p) → α) :
  Three_pasteFin_fstsnd (c • x) = c • Three_pasteFin_fstsnd x := by
  funext i
  unfold Three_pasteFin_fstsnd
  simp only [Pi.smul_apply]

theorem Three_pasteFin_fstsnd_neg {α : Type*} [Neg α] {m n p : ℕ}
  (x : Fin (m + n + p) → α) :
  - Three_pasteFin_fstsnd x = Three_pasteFin_fstsnd (-x) := by
  funext i
  unfold Three_pasteFin_fstsnd
  simp only [Pi.neg_apply]

theorem Three_pasteFin_fstsnd_sum {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
 {ι : Type*} (s : Finset ι) {m n p : ℕ}
  (x : ι → Fin (m + n + p) → α) :
  Three_pasteFin_fstsnd (∑ i ∈ s, x i) = ∑ i ∈ s, Three_pasteFin_fstsnd (x i) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Three_pasteFin_fstsnd]
  exact Finset.sum_apply _ _ _

theorem Three_pasteFin_fstsnd_component {α : Type*} {m n p : ℕ}
  (f : Fin (m + n + p) → α) (i : Fin (m + n)) :
  Three_pasteFin_fstsnd f i = f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by simp [Nat.add_assoc])⟩ :=
  rfl

-- Three-block concatenation property: Three_pasteFin_sndtrd.
theorem Three_pasteFin_sndtrd_linear
  {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α] {m n p : ℕ} :
  IsLinearMap R (Three_pasteFin_sndtrd : (Fin (m + n + p) → α) → (Fin (n + p) → α)) := by
  constructor
  · intro f g
    funext i
    simp only [Three_pasteFin_sndtrd, Pi.add_apply]
  · intro c f
    funext i
    simp only [Three_pasteFin_sndtrd, Pi.smul_apply]

theorem Three_pasteFin_sndtrd_vec {α : Type*} {m n p : ℕ} (a : α) :
  Three_pasteFin_sndtrd (vec a (m + n + p): Fin (m + n + p) → α) = vec a (n + p):= by
  funext i
  dsimp [Three_pasteFin_sndtrd, vec]

theorem Three_pasteFin_sndtrd_add {α : Type*} [Add α]
  {m n p : ℕ} (x y : Fin (m + n + p) → α) :
  Three_pasteFin_sndtrd (x + y) = Three_pasteFin_sndtrd x + Three_pasteFin_sndtrd y := by
  funext i
  dsimp [Three_pasteFin_sndtrd]

theorem Three_pasteFin_sndtrd_sub {α : Type*} [Sub α]
  {m n p : ℕ} (x y : Fin (m + n + p) → α) :
  Three_pasteFin_sndtrd (x - y) = Three_pasteFin_sndtrd x - Three_pasteFin_sndtrd y := by
  funext i
  dsimp [Three_pasteFin_sndtrd]

theorem Three_pasteFin_sndtrd_smul
  {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
  {m n p : ℕ} (c : R) (x : Fin (m + n + p) → α) :
  Three_pasteFin_sndtrd (c • x) = c • Three_pasteFin_sndtrd x := by
  funext i
  simp [Three_pasteFin_sndtrd, Pi.smul_apply]

theorem Three_pasteFin_sndtrd_neg {α : Type*} [Neg α]
  {m n p : ℕ} (f : Fin (m + n + p) → α) :
  - Three_pasteFin_sndtrd f = Three_pasteFin_sndtrd (-f) := by
  funext i
  dsimp [Three_pasteFin_sndtrd]

theorem Three_pasteFin_sndtrd_sum {R α ι : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
  {m n p : ℕ} (s : Finset ι) (x : ι → Fin (m + n + p) → α) :
  Three_pasteFin_sndtrd (∑ i ∈ s, x i)
    = ∑ i ∈ s, Three_pasteFin_sndtrd (x i) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Three_pasteFin_sndtrd]
  exact Finset.sum_apply _ _ _

theorem Three_pasteFin_sndtrd_component {α : Type*} {m n p : ℕ}
  (x : Fin (m + n + p) → α) (i : Fin (n + p)) :
  Three_pasteFin_sndtrd x i = x ⟨m + i, by
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left i.isLt m⟩ :=
rfl

---------------------------------------------------------------------------------------
/-
3. Manual concatenation of coordinate vectors of type Fin n → α.
Define a Three_fpasteFin-style concatenation function
for three vector-valued functions x1, x2, and x3 with different coordinate dimensions.
-/

-------------------------------------------------------------------------------------

def funmap_Three {A B C D E : Type*}
  (f : B → C → D → E)
  (g₁ : A → B) (g₂ : A → C) (g₃ : A → D) : A → E :=
  fun x => f (g₁ x) (g₂ x) (g₃ x)

theorem FunMap_Three_thm {A B C D E : Type*}
  (f : B → C → D → E)
  (g₁ : A → B) (g₂ : A → C) (g₃ : A → D) (x : A) :
  funmap_Three f g₁ g₂ g₃ x = f (g₁ x) (g₂ x) (g₃ x) := rfl

def k_def {A B : Type} (x : A) : B → A :=
  fun (_ : B) => x

theorem k_thm {A B : Type} (x : A) (y : B) : k_def x y = x :=
rfl

def endItList {α : Type*} (f : α → α → α) : List α → Option α
  | []      => none
  | (x::xs) => some (xs.foldl f x)

def conjs (xs : List Prop) : Option Prop :=
  endItList (· ∧ ·) xs

def Three_fpasteFin {A α : Type*} {m n p : ℕ}
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) : A → Fin (m + n + p) → α :=
  funmap_Three (Three_pasteFin) f g h

def Three_fpasteFin_fst {A α : Type*} {m n p : ℕ}
  (y : A → Fin (m + n + p) → α) : A → Fin m → α :=
  Three_pasteFin_fst ∘ y

def Three_fpasteFin_snd {A α : Type*} {m n p : ℕ}
  (y : A → Fin (m + n + p) → α) : A → Fin n → α :=
  Three_pasteFin_snd ∘ y

def Three_fpasteFin_trd {A α : Type*} {m n p : ℕ}
  (y : A → Fin (m + n + p) → α) : A → Fin p → α :=
  Three_pasteFin_trd ∘ y

def Three_fpasteFin_fstsnd {A α : Type*} {m n p : ℕ}
  (y : A → Fin (m + n + p) → α) : A → Fin (m + n) → α :=
  Three_pasteFin_fstsnd ∘ y

theorem Three_fpasteFin_fst_Three_fpasteFin {A α : Type*} {m n p : ℕ}
  (y₁ : A → Fin m → α) (y₂ : A → Fin n → α) (y₃ : A → Fin p → α) :
  Three_fpasteFin_fst (Three_fpasteFin y₁ y₂ y₃) = y₁ := by
  funext a
  unfold Three_fpasteFin_fst Three_fpasteFin
  dsimp [Function.comp]
  unfold funmap_Three
  rw [Three_pasteFin_fst_Three_pasteFin]

theorem Three_fpasteFin_snd_Three_fpasteFin {A α : Type*} {m n p : ℕ}
  (y₁ : A → Fin m → α) (y₂ : A → Fin n → α) (y₃ : A → Fin p → α) :
  Three_fpasteFin_snd (Three_fpasteFin y₁ y₂ y₃) = y₂ := by
  funext a
  unfold Three_fpasteFin_snd Three_fpasteFin
  dsimp [Function.comp]
  unfold funmap_Three
  rw [Three_pasteFin_snd_Three_pasteFin]

theorem Three_fpasteFin_trd_Three_fpasteFin {A α : Type*} {m n p : ℕ}
  (y₁ : A → Fin m → α) (y₂ : A → Fin n → α) (y₃ : A → Fin p → α) :
  Three_fpasteFin_trd (Three_fpasteFin y₁ y₂ y₃) = y₃ := by
  funext a
  unfold Three_fpasteFin_trd Three_fpasteFin
  dsimp [Function.comp]
  unfold funmap_Three
  rw [Three_pasteFin_trd_Three_pasteFin]

theorem Three_fpasteFin_fst_snd_trd {A α : Type*} {m n p : ℕ}
  (y : A → Fin (m + n + p) → α) :
  Three_fpasteFin (Three_fpasteFin_fst y)
                  (Three_fpasteFin_snd y)
                  (Three_fpasteFin_trd y) = y := by
  funext a
  -- Unfold the definition.
  unfold Three_fpasteFin Three_fpasteFin_fst Three_fpasteFin_snd Three_fpasteFin_trd funmap_Three
  -- Use Three_pasteFin_eq to reduce equality to three component equalities.
  apply (Three_pasteFin_eq).mpr
  dsimp [Function.comp]
  exact ⟨
    by rw [Three_pasteFin_fst_Three_pasteFin],
    by rw [Three_pasteFin_snd_Three_pasteFin],
    by rw [Three_pasteFin_trd_Three_pasteFin]
  ⟩

theorem Three_fpasteFin_eq {A α : Type*} {m n p : ℕ}
  {x y : A → Fin (m + n + p) → α} :
  x = y ↔
    Three_fpasteFin_fst x = Three_fpasteFin_fst y ∧
    Three_fpasteFin_snd x = Three_fpasteFin_snd y ∧
    Three_fpasteFin_trd x = Three_fpasteFin_trd y :=
by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hx, hy, hz⟩
    rw [← Three_fpasteFin_fst_snd_trd x, ← Three_fpasteFin_fst_snd_trd y]
    rw [← Three_fpasteFin_fst_snd_trd x, ← Three_fpasteFin_fst_snd_trd y]
    rw [hx, hy, hz]


theorem Three_fpasteFin_vec {A α : Type*} [AddCommMonoid α]
    {m n p : ℕ} (a : α) :
    Three_fpasteFin (fun _ :A => vec a m) (fun _ => vec a n) (fun _ => vec a p)
      = fun _ :A => vec a (m + n + p)  := by
  ext x i
  simp only [Three_fpasteFin, funmap_Three, Three_pasteFin]
  simp only [Three_pasteFin_fstsnd_trd, vec, pasteFin]
  dsimp
  split_ifs with h
  · -- Case i.val < m + n.
    rfl
  · -- Case i.val ≥ m + n.
    rfl
  rfl

theorem Three_fpasteFin_add {A α : Type*} {m n p : ℕ} [AddCommMonoid α](x₁ x₂ : A → Fin m → α) (y₁ y₂ : A → Fin n → α) (z₁ z₂ : A → Fin p → α):
  Three_fpasteFin x₁ y₁ z₁ + Three_fpasteFin x₂ y₂ z₂ =
    Three_fpasteFin (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  funext a
  unfold Three_fpasteFin funmap_Three
  simp only [Pi.add_apply]
  -- Use Three_pasteFin_add.
  apply Three_pasteFin_add

theorem Three_fpasteFin_sub {A α : Type*} [AddCommGroup α] {m n p : ℕ}
(x₁ x₂ : A → Fin m → α) (y₁ y₂ : A → Fin n → α) (z₁ z₂ : A → Fin p → α) :
  Three_fpasteFin x₁ y₁ z₁ - Three_fpasteFin x₂ y₂ z₂ =
  Three_fpasteFin (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  funext a
  simp only [Three_fpasteFin, funmap_Three, Pi.sub_apply]
  apply Three_pasteFin_sub

variable {R A E : Type*} [SMul R E]

def vfcmul (c : R) : (A → E) → (A → E) :=
  fun f => fun x => c • f x

theorem Three_fpasteFin_vfcmul {R A α : Type*} [SMul R α] {m n p : ℕ}
  (c : R) (x : A → Fin m → α) (y : A → Fin n → α) (z : A → Fin p → α) :
  Three_fpasteFin (vfcmul c x) (vfcmul c y) (vfcmul c z) =
    vfcmul c (Three_fpasteFin x y z) := by
  -- Unfold the definition.
  funext a
  simp only [Three_fpasteFin, vfcmul, funmap_Three]
  -- Simplify.
  exact Three_pasteFin_smul c (x a) (y a) (z a)

theorem Three_fpasteFin_neg {A α : Type*} [Neg α] {m n p : ℕ}
  (x : A → Fin m → α) (y : A → Fin n → α) (z : A → Fin p → α) :
  Three_fpasteFin (-x) (-y) (-z) = - Three_fpasteFin x y z := by
  funext a
  simp only [Three_fpasteFin, funmap_Three, Pi.neg_apply]
  rw[←Three_pasteFin_neg]

theorem Three_fpasteFin_forall {A α : Type*} {m n p : ℕ}
  (P : (A → Fin (m + n + p) → α) → Prop) :
  (∀ f, P f) ↔ ∀ y₁ y₂ y₃, P (Three_fpasteFin y₁ y₂ y₃) := by
  constructor
  · intro h y₁ y₂ y₃
    exact h (Three_fpasteFin y₁ y₂ y₃)
  · intro h f
    rw[←Three_fpasteFin_fst_snd_trd f]
    exact h _ _ _

theorem Three_fpasteFin_exists_iff {A α : Type*} {m n p : ℕ}
  (P : (A → Fin (m + n + p) → α) → Prop) :
  (∃ f, P f) ↔ ∃ y₁ y₂ y₃, P (Three_fpasteFin y₁ y₂ y₃) := by
  constructor
  · rintro ⟨f, hf⟩
    -- Eta-expand f into Three_fpasteFin form.
    use Three_fpasteFin_fst f, Three_fpasteFin_snd f, Three_fpasteFin_trd f
    rw [Three_fpasteFin_fst_snd_trd f]
    exact hf
  · rintro ⟨y₁, y₂, y₃, h⟩
    exact ⟨Three_fpasteFin y₁ y₂ y₃, h⟩

theorem Three_fpasteFin_inj {A α : Type*} {m n p : ℕ}
    {y₁ z₁ : A → Fin m → α} {y₂ z₂ : A → Fin n → α} {y₃ z₃ : A → Fin p → α} :
    Three_fpasteFin y₁ y₂ y₃ = Three_fpasteFin z₁ z₂ z₃ ↔
      y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃ := by
  rw [Three_fpasteFin_eq, Three_fpasteFin_fst_Three_fpasteFin, Three_fpasteFin_snd_Three_fpasteFin,
  Three_fpasteFin_trd_Three_fpasteFin]
  rw [Three_fpasteFin_fst_Three_fpasteFin, Three_fpasteFin_snd_Three_fpasteFin,
  Three_fpasteFin_trd_Three_fpasteFin]


-- Continuity of three-block function concatenation.

/-
Overview of analytical properties of three-block function concatenation:

(1) The concatenated function is continuous on s if and only if each of the three component functions is continuous on s.
(2) The concatenated function has a specified Fréchet derivative within s at x if and only if the three components
have the corresponding components of that derivative as their derivatives.
(3) Vector derivatives can likewise be characterized componentwise: the whole has the specified derivative if and only if
the three blocks have their corresponding vector derivatives.
-/

----------------------------------------------------------------------------------


/-
4. Manual concatenation of coordinate vectors of type Fin n → α.
Define a Four_pasteFin-style concatenation function
for x : Fin m → α, y : Fin n → α, z : Fin p → α, and q : Fin q → α,
producing Fin (m + n + p + q) → α. -/

-- ---------------- Four blocks of `Fin (m + n + p + q) → α` and their properties ----------------

def Four_pasteFin {α : Type*} {m n p q : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
  Fin (m + n + p + q) → α :=
  Three_pasteFin_fstsnd_trd (pasteFin (pasteFin x y) z) w

variable {α : Type*} {m n p q : ℕ}

theorem Four_pasteFin_add [AddCommMonoid α] (x x' : Fin m → α) (y y' : Fin n → α)
    (z z' : Fin p → α) (w w' : Fin q → α) :
    Four_pasteFin (x + x') (y + y') (z + z') (w + w') =
    Four_pasteFin x y z w + Four_pasteFin x' y' z' w' := by
  ext i
  unfold Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd, pasteFin, Pi.add_apply]
  by_cases h1 : i.val < m + n + p
  · by_cases h2 : i.val < m + n
    · by_cases h3 : i.val < m
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem Four_pasteFin_smul [Semiring R] [AddCommMonoid α] [Module R α]
    (c : R) (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
    Four_pasteFin (c • x) (c • y) (c • z) (c • w) = c • Four_pasteFin x y z w := by
  ext i
  unfold Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd, pasteFin, Pi.smul_apply]


/-- Extract the first m coordinates of `Fin (m + n + p + q) → α`. -/
def Four_pasteFin_fst {α : Type*} {m n p q : ℕ}
  (f : Fin (m + n + p + q) → α) : Fin m → α :=
  fun i => f ⟨i.val,
    calc
      i.val < m := i.isLt
      _ ≤ m + n := by omega
      _ ≤ m + n + p := by omega
      _ ≤ m + n + p + q := by omega⟩

/-- Extract the second block of `Fin (m + n + p + q) → α` (indices m through m+n-1). -/
def Four_pasteFin_snd {α : Type*} {m n p q : ℕ}
  (f : Fin (m + n + p + q) → α) : Fin n → α :=
  fun j => f ⟨m + j.val,
    by
      have := j.isLt
      simp [Nat.add_assoc]
      omega⟩

/-- Extract the third block of `Fin (m + n + p + q) → α` (indices m+n through m+n+p-1). -/
def Four_pasteFin_trd {α : Type*} {m n p q : ℕ}
  (f : Fin (m + n + p + q) → α) : Fin p → α :=
  fun k => f ⟨m + n + k.val,
    by
      have := k.isLt
      simp [Nat.add_assoc]
      omega⟩

/-- Extract the fourth block of `Fin (m + n + p + q) → α` (last q coordinates). -/
def Four_pasteFin_frth {α : Type*} {m n p q : ℕ}
  (f : Fin (m + n + p + q) → α) : Fin q → α :=
  fun l => f ⟨m + n + p + l.val,
    by
      have := l.isLt
      omega⟩

/-- Decomposition of four-block vectors. -/
theorem Four_pasteFin_fst_snd_trd_frth_eq {α : Type*} {m n p q : ℕ}
  (f : Fin (m + n + p + q) → α) :
  Four_pasteFin (Four_pasteFin_fst f) (Four_pasteFin_snd f) (Four_pasteFin_trd f) (Four_pasteFin_frth f) = f := by
  ext i
  unfold Four_pasteFin Four_pasteFin_fst Four_pasteFin_snd Four_pasteFin_trd Four_pasteFin_frth
  unfold Three_pasteFin_fstsnd_trd pasteFin
  -- Split according to the location of i.
  by_cases h1 : i.val < m
  · -- In the first block.
    have h12 : i.val < m + n := by omega
    have h13 : i.val < m + n + p := by omega
    simp [h1, h12, h13]
  · -- i.val ≥ m
    by_cases h2 : i.val < m + n
    · -- Case 2: m ≤ i.val < m + n (second block).
      have h21: m ≤ i.val := Nat.le_of_not_lt h1
      have h2' : i.val - m < n := by
        exact Nat.sub_lt_left_of_lt_add h21 h2
      simp [h1, h2]
      have h3 : i.val < m + n + p := by omega
      simp [h3]
      congr
      exact Nat.add_sub_of_le h21
    · -- i.val ≥ m + n
      by_cases h3 : i.val < m + n + p
      · -- Case 3: m + n ≤ i.val < m + n + p (third block).
        have h31: m + n ≤ i.val := Nat.le_of_not_lt h2
        have h3' : i.val - (m + n) < p := by
          exact Nat.sub_lt_left_of_lt_add h31 h3
        simp [h2, h3]
        congr
        exact Nat.add_sub_of_le h31
      · -- Case 4: m + n + p ≤ i.val < m + n + p + q (fourth block).
        have h41: m + n + p ≤ i.val := Nat.le_of_not_lt h3
        have h4 : i.val - (m + n + p) < q := by
          exact Nat.sub_lt_left_of_lt_add h41 i.isLt
        simp [h3]
        congr
        exact Nat.add_sub_of_le h41

theorem Four_pasteFin_fst_eq {α : Type*} {m n p q : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
  Four_pasteFin_fst (Four_pasteFin x y z w) = x := by
  ext i
  unfold Four_pasteFin_fst Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd, pasteFin]
  -- By the location of i, it lies in the first block.
  have h : i.val < m := i.isLt
  split_ifs
  · rfl
  · omega
  · omega

theorem Four_pasteFin_snd_eq {α : Type*} {m n p q : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
  Four_pasteFin_snd (Four_pasteFin x y z w) = y := by
  ext j
  unfold Four_pasteFin_snd Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd, pasteFin]
  -- j lies in the second block; check i.val = m + j.val < m + n.
  have h1 : ¬(m + j.val < m) := by omega
  have h2 : m + j.val < m + n := by
    have := j.isLt
    omega
  intro h
  omega

theorem Four_pasteFin_trd_eq {α : Type*} {m n p q : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
  Four_pasteFin_trd (Four_pasteFin x y z w) = z := by
  ext k
  unfold Four_pasteFin_trd Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd, pasteFin]


theorem Four_pasteFin_frth_eq {α : Type*} {m n p q : ℕ}
  (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) (w : Fin q → α) :
  Four_pasteFin_frth (Four_pasteFin x y z w) = w := by
  ext l
  unfold Four_pasteFin_frth Four_pasteFin
  simp [Three_pasteFin_fstsnd_trd]

variable {α : Type*} {m n p q : ℕ}

-- First component of four-block concatenation: Four_pasteFin_fst.
theorem Four_pasteFin_fst_add [Add α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_fst (x + y) = Four_pasteFin_fst x + Four_pasteFin_fst y := by
  ext i
  simp [Four_pasteFin_fst, Pi.add_apply]

theorem Four_pasteFin_fst_sub [Sub α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_fst (x - y) = Four_pasteFin_fst x - Four_pasteFin_fst y := by
  ext i
  simp [Four_pasteFin_fst, Pi.sub_apply]

theorem Four_pasteFin_fst_smul [SMul R α] (c : R) (x : Fin (m + n + p + q) → α) :
    Four_pasteFin_fst (c • x) = c • Four_pasteFin_fst x := by
  ext i
  simp [Four_pasteFin_fst, Pi.smul_apply]

theorem Four_pasteFin_fst_zero [Zero α] :
    Four_pasteFin_fst (0 : Fin (m + n + p + q) → α) = (0 : Fin m → α) := by
  ext i
  simp [Four_pasteFin_fst]

-- Second component of four-block concatenation: Four_pasteFin_snd.
theorem Four_pasteFin_snd_add [Add α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_snd (x + y) = Four_pasteFin_snd x + Four_pasteFin_snd y := by
  ext j
  simp [Four_pasteFin_snd, Pi.add_apply]

theorem Four_pasteFin_snd_sub [Sub α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_snd (x - y) = Four_pasteFin_snd x - Four_pasteFin_snd y := by
  ext j
  simp [Four_pasteFin_snd, Pi.sub_apply]

theorem Four_pasteFin_snd_smul [SMul R α] (c : R) (x : Fin (m + n + p + q) → α) :
    Four_pasteFin_snd (c • x) = c • Four_pasteFin_snd x := by
  ext j
  simp [Four_pasteFin_snd, Pi.smul_apply]

-- Third component of four-block concatenation: Four_pasteFin_trd.
theorem Four_pasteFin_trd_add [Add α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_trd (x + y) = Four_pasteFin_trd x + Four_pasteFin_trd y := by
  ext k
  simp [Four_pasteFin_trd, Pi.add_apply]

theorem Four_pasteFin_trd_sub [Sub α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_trd (x - y) = Four_pasteFin_trd x - Four_pasteFin_trd y := by
  ext k
  simp [Four_pasteFin_trd, Pi.sub_apply]

theorem Four_pasteFin_trd_smul [SMul R α] (c : R) (x : Fin (m + n + p + q) → α) :
    Four_pasteFin_trd (c • x) = c • Four_pasteFin_trd x := by
  ext k
  simp [Four_pasteFin_trd, Pi.smul_apply]

-- Fourth component of four-block concatenation: Four_pasteFin_frth.
theorem Four_pasteFin_frth_add [Add α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_frth (x + y) = Four_pasteFin_frth x + Four_pasteFin_frth y := by
  ext l
  simp [Four_pasteFin_frth, Pi.add_apply]

theorem Four_pasteFin_frth_sub [Sub α] (x y : Fin (m + n + p + q) → α) :
    Four_pasteFin_frth (x - y) = Four_pasteFin_frth x - Four_pasteFin_frth y := by
  ext l
  simp [Four_pasteFin_frth, Pi.sub_apply]

theorem Four_pasteFin_frth_smul [SMul R α] (c : R) (x : Fin (m + n + p + q) → α) :
    Four_pasteFin_frth (c • x) = c • Four_pasteFin_frth x := by
  ext l
  simp [Four_pasteFin_frth, Pi.smul_apply]
----------------------------------------------------------------------


/-- Four-component function concatenator. -/
def funmap_Four {A B C D E F : Type*}
  (f : B → C → D → E → F)
  (g₁ : A → B) (g₂ : A → C) (g₃ : A → D) (g₄ : A → E) : A → F :=
  fun x => f (g₁ x) (g₂ x) (g₃ x) (g₄ x)

/-- Four-component vector concatenator. -/
def Four_fpasteFin {A α : Type*} {m n p q : ℕ}
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) (i : A → Fin q → α) :
  A → Fin (m + n + p + q) → α :=
  funmap_Four (Four_pasteFin (α := α) (m := m) (n := n) (p := p) (q := q)) f g h i

-- Composition with extraction functions.
theorem Four_fpasteFin_fst_comp
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) (i : A → Fin q → α) (a : A) :
  Four_pasteFin_fst (Four_fpasteFin f g h i a) = f a := by
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_fst_eq]

theorem Four_fpasteFin_snd_comp
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) (i : A → Fin q → α) (a : A) :
  Four_pasteFin_snd (Four_fpasteFin f g h i a) = g a := by
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_snd_eq]

theorem Four_fpasteFin_trd_comp
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) (i : A → Fin q → α) (a : A) :
  Four_pasteFin_trd (Four_fpasteFin f g h i a) = h a := by
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_trd_eq]

theorem Four_fpasteFin_frth_comp
  (f : A → Fin m → α) (g : A → Fin n → α) (h : A → Fin p → α) (i : A → Fin q → α) (a : A) :
  Four_pasteFin_frth (Four_fpasteFin f g h i a) = i a := by
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_frth_eq]

-- Decomposition and reconstruction properties.
theorem Four_fpasteFin_decompose
  (F : A → Fin (m + n + p + q) → α) :
  Four_fpasteFin (Four_pasteFin_fst ∘ F) (Four_pasteFin_snd ∘ F)
    (Four_pasteFin_trd ∘ F) (Four_pasteFin_frth ∘ F) = F := by
  ext a i
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_fst_snd_trd_frth_eq]

-- Linearity properties when α has the corresponding structure.
theorem Four_fpasteFin_add [AddCommMonoid α]
  (f f' : A → Fin m → α) (g g' : A → Fin n → α)
  (h h' : A → Fin p → α) (i i' : A → Fin q → α) :
  Four_fpasteFin (f + f') (g + g') (h + h') (i + i') =
  Four_fpasteFin f g h i + Four_fpasteFin f' g' h' i' := by
  ext a j
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_add, Pi.add_apply]

theorem Four_fpasteFin_smul [Semiring R] [AddCommMonoid α] [Module R α]
  (c : R) (f : A → Fin m → α) (g : A → Fin n → α)
  (h : A → Fin p → α) (i : A → Fin q → α) :
  Four_fpasteFin (c • f) (c • g) (c • h) (c • i) =
  c • Four_fpasteFin f g h i := by
  ext a j
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin_smul, Pi.smul_apply]

-- Interaction with constant functions.
theorem Four_fpasteFin_const (a : A) [Zero α] :
  Four_fpasteFin (fun _ : A => (0 : Fin m → α)) (fun _ : A => (0 : Fin n → α))
                 (fun _ : A => (0 : Fin p → α)) (fun _ : A => (0 : Fin q → α)) a =
  (0 : Fin (m + n + p + q) → α) := by
  ext j
  simp [Four_fpasteFin, funmap_Four, Four_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]

-- Compatibility with function composition.
theorem Four_fpasteFin_comp {B : Type*}
  (φ : B → A) (f : A → Fin m → α) (g : A → Fin n → α)
  (h : A → Fin p → α) (i : A → Fin q → α) :
  Four_fpasteFin (f ∘ φ) (g ∘ φ) (h ∘ φ) (i ∘ φ) =
  (Four_fpasteFin f g h i) ∘ φ := by
  rfl

-- Properties involving equal functions.
theorem Four_fpasteFin_id [Zero α] :
  Four_fpasteFin (fun x : Fin m → α => x) (fun _ => (0 : Fin n → α)) (fun _ => (0 : Fin p → α)) (fun _ => (0 : Fin q → α)) =
  (fun x : Fin m → α => Four_pasteFin x (0 : Fin n → α) (0 : Fin p → α) (0 : Fin q → α)) := by
  ext x
  simp [Four_fpasteFin, funmap_Four]
