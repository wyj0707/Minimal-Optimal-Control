import OptimalControl.ThreePasteFin
import OptimalControl.Functional
import OptimalControl.FnSampleVariationProblem
import OptimalControl.LegendreTransformation



namespace HamiltonCanonicalEquations

open ThreePasteFin Funcational FnSampleVariationProblem LegendreTransformation

variable {n : ℕ}


lemma grad_in_Fn_add {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : Fin n)
  (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
  grad_in_Fn (fun y => f y + g y) x k = grad_in_Fn f x k + grad_in_Fn g x k := by
  unfold grad_in_Fn
  rw [fderiv_fun_add hf hg]
  rfl

lemma grad_in_Fn_const {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (k : Fin n) :
  grad_in_Fn (fun _ : Fin n → ℝ => c) x k = 0 := by
  unfold grad_in_Fn
  simp

lemma grad_in_Fn_dotProduct_right {n : ℕ} (a : Fin n → ℝ) (x : Fin n → ℝ) (k : Fin n) :
  grad_in_Fn (fun y => dotProduct a y) x k = a k := by
  unfold grad_in_Fn
  change (fderiv ℝ (Fn_dotProductLinear a) x) (Pi.single k 1) = a k
  rw [ContinuousLinearMap.fderiv]
  simp [Fn_dotProductLinear, dotProduct, Pi.single_apply]

lemma deriv_component_eq (x : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n)
  (h_diff_x : DifferentiableAt ℝ x t) :
  deriv (fun s => x s k) t = (deriv x t) k := by
  have h_comps : ∀ (i : Fin n), DifferentiableAt ℝ (fun s => x s i) t := by
    rw [differentiableAt_pi] at h_diff_x
    exact h_diff_x
  rw [deriv_pi h_comps]

end HamiltonCanonicalEquations
