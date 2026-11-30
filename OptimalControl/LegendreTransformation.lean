import OptimalControl.ThreePasteFin
import OptimalControl.Functional
import OptimalControl.FnSampleVariationProblem



namespace LegendreTransformation

open ThreePasteFin Funcational FnSampleVariationProblem
open Real Set Filter ContinuousLinearMap Function Matrix EuclideanSpace
open scoped Topology RealInnerProductSpace BigOperators






-- Map the result back to (Fin n → ℝ), the coordinate gradient type.
noncomputable def grad_in_Fn {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ)) : (Fin n → ℝ) :=
  fun j => (fderiv ℝ f x) (Pi.single j 1)

-- Define an alternative dot-product linear map for Fin n → ℝ.
def Fn_dotProductLinear {n : ℕ} (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ where
  toFun v := dotProduct x v
  map_add' v w := by
    simp [dotProduct, Finset.sum_add_distrib, Pi.add_apply, mul_add]
  map_smul' c v := by
    simp [dotProduct, Finset.mul_sum, Pi.smul_apply, mul_left_comm]
  cont := by
    refine continuous_finsetSum _ fun i _ => ?_
    apply Continuous.mul
    · exact continuous_const
    · exact continuous_apply i






-- Vector decomposition lemma.
lemma vector_decomposition {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • (fun j => if j = i then (1 : ℝ) else 0) := by
  ext k
  simp [Finset.sum_apply, Pi.smul_apply, Finset.sum_ite_eq, Finset.mem_univ]

-- A nonzero determinant implies invertibility of the matrix.
lemma det_ne_zero_iff_invertible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ≠ 0 ↔ IsUnit M := by
  constructor
  · intro h
    have h_det : IsUnit M.det := isUnit_iff_ne_zero.mpr h
    exact (Matrix.isUnit_iff_isUnit_det M).mpr h_det
  · intro h
    have h_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
    exact h_det.ne_zero

lemma injective_iff_invFun_apply {α β : Type*} [Nonempty α] (f : α → β) :
  Injective f ↔ ∀ x, invFun f (f x) = x := by
  constructor
  · -- Direction 1: injectivity implies the left-inverse property under the given assumptions.
    intro h_inj
    exact leftInverse_invFun h_inj
  · -- Direction 2: the left-inverse property implies injectivity.
    intro h_inv
    exact LeftInverse.injective h_inv



end LegendreTransformation
