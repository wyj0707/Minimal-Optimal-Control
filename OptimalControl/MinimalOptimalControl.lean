import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.ProjIcc
import OptimalControl.ThreePasteFin
import OptimalControl.Functional
import OptimalControl.FnSampleVariationProblem
import OptimalControl.LegendreTransformation
import OptimalControl.HamiltonCanonicalEquations

namespace MinimalOptimalControl

open ThreePasteFin Funcational FnSampleVariationProblem LegendreTransformation HamiltonCanonicalEquations

variable {n : ℕ}

private lemma deriv_fun_add_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x δx : ℝ → E) (ε t : ℝ) (hx : DifferentiableAt ℝ x t)
    (hδx : DifferentiableAt ℝ δx t) :
    deriv (fun s => x s + ε • δx s) t = deriv x t + ε • deriv δx t := by
  change deriv (x + ε • δx) t = _
  exact (hx.hasDerivAt.add (hδx.hasDerivAt.const_smul ε)).deriv

private lemma hasDerivAt_smul_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (t : ℝ) : HasDerivAt (fun h : ℝ => h • v) v t := by
  change HasDerivAt (fun y => id y • v) v t
  simpa only [one_smul] using (hasDerivAt_id t).smul_const v

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (t : ℝ) : HasDerivAt (fun ε : ℝ => a + ε • v) v t := by
  change HasDerivAt ((fun _ : ℝ => a) + fun ε => ε • v) v t
  simpa only [zero_add] using
    (HasDerivAt.add (hasDerivAt_const (x := t) a) (hasDerivAt_smul_vector v t))

private lemma deriv_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) : deriv (fun ε : ℝ => a + ε • v) 0 = v :=
  (hasDerivAt_const_add_smul a v 0).deriv

private lemma hasDerivAt_finSum_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → ℝ → E) (A' : ι → E) (x : ℝ)
    (h : ∀ i, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y => ∑ i, A i y) (∑ i, A' i) x := by
  have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  convert hs using 1
  ext y
  simp

private lemma differentiableAt_finSum_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → ℝ → E) (x : ℝ)
    (h : ∀ i, DifferentiableAt ℝ (A i) x) :
    DifferentiableAt ℝ (fun y => ∑ i, A i y) x := by
  exact (hasDerivAt_finSum_apply A (fun i => deriv (A i) x) x
    (fun i => (h i).hasDerivAt)).differentiableAt

private lemma real_normedSpace_eq :
    NormedAlgebra.toNormedSpace ℝ =
      (@RCLike.toInnerProductSpaceReal ℝ inferInstance).toNormedSpace := by
  apply NormedSpace.ext
  funext r x
  rfl

/-
Minimal optimal control problem (p. 123).
Consider a special case of continuous-time optimal control.
The state x(t):[t0,tf]→Rn and control u(t):[t0,tf]→Rm are continuously differentiable, with no additional pointwise constraints.
(1) The controlled system satisfies the state equation and initial condition.
  x˙(t)=f(x(t),u(t),t), t∈[t0,tf]
  x(t0)= x0
(2) Reach the fixed terminal state x(tf)=xf at the fixed terminal time tf.
(3) Find an optimal control u minimizing the Lagrange-type performance index.
  J(u)=∫ t in [t0,tf],g(x(t),u(t),t) dt

Proof:
Treat the minimal optimal control problem as a functional extremum problem with differential constraints, using x(t) and u(t) as independent variation variables.
The differential constraint must hold for admissible solutions.
 0 = F(x(t),u(t),x˙(t),t) = f(x(t),u(t),t) - x˙(t)
Introduce a continuously differentiable Lagrange multiplier p(t):[t0,tf]→Rn to handle the differential constraint.
Obtain the augmented performance index.
 J_ = ∫ t in [t0,tf], {g(x(t),u(t),t) + p(t)· [f(x(t),u(t),t) - x˙(t)]}
Stationarity of the augmented performance index J_ requires the Euler–Lagrange equations for x(t), u(t), and p(t).
For convenience, introduce the Hamiltonian function.
  H(x,u,p,t) = g(x,u,t) + p·f(x,u,t), where p∈Rn.
Obtain the necessary conditions for the optimal state and costate in the minimal optimal control problem,
  0 = ∂H/∂u​(x(t),u(t),p(t),t)
  x˙(t) = ∂H/∂p​(x(t),u(t),p(t),t)
  p˙(t) = -∂H/∂x​(x(t),u(t),p(t),t)
together with the boundary conditions imposed by the fixed terminal state.
  x(tf) = xf.

Note: the control condition here is stationarity, rather than the global Hamiltonian minimization condition of the Pontryagin minimum principle.
-/

variable {m n : ℕ}

-- ---------------- Hamiltonian canonical equations for the minimal optimal control problem ----------------

noncomputable def xut (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ): ℝ → Fin (n + m + 1) → ℝ :=
  Three_fpasteFin x u (fun t _ => t)

noncomputable def Fnm_g'_xu_at_0 (g : (Fin (n + m + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) :
    (Fin (n + m + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ g (xut x u t)

-- Family of basis vectors for position components.
def Fnm_e_xn_basis (k : Fin n) : Fin (n + m + 1) → ℝ :=
  fun i => if i = ⟨k.val, by omega⟩ then 1 else 0
-- Family of basis vectors for velocity components.
def Fnm_e_um_basis (k : Fin m) : Fin (n + m + 1) → ℝ :=
  fun i => if i = ⟨n + k.val, by omega⟩ then 1 else 0

noncomputable def Fnm_P (g : (Fin (n + m + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) (k : Fin n) : ℝ :=
  (Fnm_g'_xu_at_0 g x u t) (Fnm_e_xn_basis k)

noncomputable def Fnm_Q (g : (Fin (n + m + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) (k : Fin m) : ℝ :=
  (Fnm_g'_xu_at_0 g x u t) (Fnm_e_um_basis k)

def Fnm_EulerLagrange_Equation (g : (Fin (n + m + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) (k1 : Fin n) (k2 : Fin m) : Prop :=
  Fnm_P g x u t k1 - deriv (fun t => Fnm_Q g x u t k2) t = 0


-- Definition: H(x, u, p, t) = g(x, u, t) + p · f(x, u, t).

-- Extract state x (first n coordinates) from vt: Fin (n + m + n + 1) → ℝ.
noncomputable def get_state' (vt : Fin (n + m + n + 1) → ℝ) : Fin n → ℝ :=
  Four_pasteFin_fst vt

-- Extract control u (middle m coordinates) from vt: Fin (n + m + n + 1) → ℝ.
noncomputable def get_control' (vt : Fin (n + m + n + 1) → ℝ) : Fin m → ℝ :=
  Four_pasteFin_snd vt

-- Extract costate p (second block of n coordinates) from vt: Fin (n + m + n + 1) → ℝ.
noncomputable def get_costate' (vt : Fin (n + m + n + 1) → ℝ) : Fin n → ℝ :=
  Four_pasteFin_trd vt

-- Extract time t (last coordinate) from vt: Fin (n + m + n + 1) → ℝ.
noncomputable def get_time' (vt : Fin (n + m + n + 1) → ℝ) : ℝ :=
  (Four_pasteFin_frth vt) ⟨0, by simp⟩

noncomputable def control_hamiltonian_function'
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) -- Dynamics: input (x,u,t), output dx/dt (n coordinates).
  (g : (Fin (n + m + 1) → ℝ) → ℝ)           -- Cost: input (x,u,t), output a real number.
  (z4 : Fin (n + m + n + 1) → ℝ)       -- Full input: (x, u, p, t).
  : ℝ :=
  let x := get_state' z4    -- Extract state x.
  let u := get_control' z4  -- Extract control u.
  let p := get_costate' z4  -- Extract costate p.
  let t := get_time' z4     -- Extract time t.
  let z_xut := Three_pasteFin x u (fun _ => t)
  -- Evaluate the Hamiltonian: g(x,u,t) + p · f(x,u,t).
  g z_xut + dotProduct p (f z_xut)

/-- Construct the four-component vector (x, u, p, t). -/
noncomputable def xupt
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) :
  Fin (n + m + n + 1) → ℝ :=
  Four_pasteFin x u p (fun _ => t)

-- Gradient of the control Hamiltonian H with respect to p.
noncomputable def grad_H_p'
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  -- Define the auxiliary function H_p and compute its gradient.
  let H_p : (Fin n → ℝ) → ℝ := fun p' =>
    let z4 : Fin (n + m + n + 1) → ℝ := xupt x u p' t
    control_hamiltonian_function' f g z4
  grad_in_Fn H_p p

/-- Gradient of the control Hamiltonian H with respect to state x. -/
noncomputable def grad_H_x'
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  let H_x : (Fin n → ℝ) → ℝ := fun x' =>
    let vt : Fin (n + m + n + 1) → ℝ := xupt x' u p t
    control_hamiltonian_function' f g vt
  grad_in_Fn H_x x

-- Gradient of the control Hamiltonian H with respect to control u.
noncomputable def grad_H_u'
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  let H_u : (Fin m → ℝ) → ℝ := fun u' =>
    let vt : Fin (n + m + n + 1) → ℝ := xupt x u' p t
    control_hamiltonian_function' f g vt
  grad_in_Fn H_u u

-- Partial derivative of the control Hamiltonian H with respect to time t.
noncomputable def grad_H_t'
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  let H_t : ℝ → ℝ := fun t' =>
    let vt : Fin (n + m + n + 1) → ℝ := xupt x u p t'
    control_hamiltonian_function' f g vt
  deriv H_t t

-- Treat the costate p : ℝ → Fin n → ℝ as an independent function; the theorem establishes existence under the stated hypotheses.

-- Control stationarity equation: ∂H/∂u = 0.
def control_equation_fixed (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin m) : Prop :=
  grad_H_u' f g (x t) (u t) (p t) t k = 0

-- State equation: ẋ = ∂H/∂p = f(x,u,t).
def state_equation_fixed (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n) : Prop :=
  deriv (fun s => x s k) t = grad_H_p' f g (x t) (u t) (p t) t k

-- Costate equation: ṗ = -∂H/∂x.
def costate_equation_fixed (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n) : Prop :=
  deriv (fun s => p s k) t = -grad_H_x' f g (x t) (u t) (p t) t k

-- Define the Hamiltonian canonical equations.
def hamilton_canonical_equations_fixed
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin n, state_equation_fixed f g x u p t k) ∧
  (∀ k : Fin n, costate_equation_fixed f g x u p t k)

def optimal_control_hamilton_canonical_equations
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  (∀ k : Fin m, control_equation_fixed f g x u p t k) ∧
  (∀ k : Fin n, state_equation_fixed f g x u p t k) ∧
  (∀ k : Fin n, costate_equation_fixed f g x u p t k)

----------------------------------------------------------------------------------------

open Filter Topology MeasureTheory Set Function
open scoped Topology BigOperators

-- Define the performance index.
noncomputable def Fnm_J_u_Lagrange (t0 tf : ℝ) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in t0..tf, g (xut x u t)

-- Define admissible solutions (dynamics and boundary conditions).
def IsAdmissibleSolution (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  (x t0 = x0) ∧ (x tf = xf) ∧
  (∀ t, t0 ≤ t → t ≤ tf → deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)))

-- Variational boundary conditions as a predicate.
def IsVariationBoundry (n m : ℕ) (t0 tf : ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ) : Prop :=
  (δx t0 = 0) ∧ (δx tf = 0) ∧
  (ContDiff ℝ 1 δx) ∧ (ContDiff ℝ 1 δu) ∧ (ContDiff ℝ 1 δp)

-- Define the augmented performance index.
-- J_ = ∫ t in [t0,tf], {g(x(t),u(t),t) + p(t)· [f(x(t),u(t),t) - x˙(t)]}
noncomputable def Fnm_J_aug_fun (t0 tf : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in t0..tf, g (xut x u t) + dotProduct (p t) (f (xut x u t) - deriv x t)

-- Gâteaux variation as a predicate.
noncomputable def HasGateauxVariation
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ) : Prop :=
  Tendsto (λ t : ℝ =>
    (Fnm_J_aug_fun t0 tf f g (x + t • δx) (u + t • δu) (p + t • δp) -
     Fnm_J_aug_fun t0 tf f g x u p) / t)
    (𝓝[≠] 0 ⊓ 𝓟 {t : ℝ | (x + t • δx) t0 = x0 ∧ (x + t • δx) tf = xf})
    (𝓝 0)


------------------------------------------------------------------

-- Lemma: the Hamiltonian gradient with respect to p equals f.
lemma grad_H_p_equals_f
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) :
  grad_H_p' f g x u p t = f (Three_pasteFin x u (fun _ => t)) := by
  let v_xut := Three_pasteFin x u (fun (_ : Fin 1) => t)
  let f_val := f v_xut
  -- Define H_p as a function of p'.
  let H_p := fun p' => control_hamiltonian_function' f g (xupt x u p' t)
  -- Prove H_p(p') = constant + p' · f_val.
  have h_H_eq : H_p = fun p' => g v_xut + dotProduct p' f_val := by
    ext p'
    simp [H_p, control_hamiltonian_function', xupt,
          get_state', get_control', get_costate', get_time']
    simp only [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
               Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
    dsimp
  rw [grad_H_p']
  have h_grad_eq : grad_in_Fn H_p p = grad_in_Fn (fun p' => g v_xut + dotProduct p' f_val) p := by
    rw [h_H_eq]
  rw [h_grad_eq]
  ext k
  rw [grad_in_Fn_add]
  · -- The gradient of the constant g v_xut is zero.
    rw [grad_in_Fn_const]
    have h_comm : (fun p' => dotProduct p' f_val) = (fun p' => dotProduct f_val p') := by
      ext; apply dotProduct_comm
    rw [h_comm, zero_add]
    rw [grad_in_Fn_dotProduct_right]
  -- Differentiability proof.
  · exact differentiableAt_const _
  · -- The map p' ↦ p' · f_val is linear and differentiable everywhere.
    apply Differentiable.differentiableAt
    let L := Fn_dotProductLinear f_val
    have h_eq : (fun p' => p' ⬝ᵥ f_val) = L := by
      ext p'
      -- Unfold the definition: L p' = f_val · p'.
      dsimp [L, Fn_dotProductLinear, dotProduct]
      -- Prove p' · f_val = f_val · p'.
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
    rw [h_eq]
    exact L.differentiable

-- Simplified state equation.
lemma state_equation_simplified
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ)
  (h_diff_x : DifferentiableAt ℝ x t):
  (∀ k : Fin n, state_equation_fixed f g x u p t k) ↔
    deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) := by
  constructor
  · intro h
    ext k
    rw [←deriv_component_eq x t k h_diff_x]
    specialize h k
    unfold state_equation_fixed at h
    rw [h]
    rw [grad_H_p_equals_f]
  · intro h k
    unfold state_equation_fixed
    rw [deriv_component_eq x t k h_diff_x]
    rw [h]
    rw [grad_H_p_equals_f]

-- Lemma: control optimality condition in gradient form.
lemma control_optimality_gradient
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ) :
  (∀ k : Fin m, control_equation_fixed f g (fun _ => x) (fun _ => u) (fun _ => p) t k) ↔
    grad_H_u' f g x u p t = 0 := by
  constructor
  · intro h
    ext k
    exact h k
  · intro h k
    unfold control_equation_fixed
    dsimp
    rw [h]
    rfl

-- Boundary-condition lemma.
theorem admissible_solution_boundary_conditions
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f x u) :
  x t0 = x0 ∧ x tf = xf :=
  ⟨h_admissible.1, h_admissible.2.1⟩

-- Dynamics-equation lemma.
theorem admissible_solution_dynamics
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f x u)
  (t : ℝ) (ht0 : t0 ≤ t) (htf : t ≤ tf) :
  deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) :=
  h_admissible.2.2 t ht0 htf

-------------------------------------------------------------------

-- If x and u are continuous on I, then xut x u is continuous on I.
lemma xut_continuous_on {n m : ℕ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {I : Set ℝ}
    (hx_cont : ContinuousOn x I) (hu_cont : ContinuousOn u I) :
    ContinuousOn (fun t : ℝ => xut x u t) I := by
  unfold xut Three_fpasteFin
  rw [continuousOn_pi]
  intro i
  dsimp [funmap_Three, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
  split_ifs
  · -- Case 1: i < n (state x).
    rw [continuousOn_pi] at hx_cont
    exact hx_cont _
  · -- Case 2: n ≤ i < n + m (control u).
    rw [continuousOn_pi] at hu_cont
    exact hu_cont _
  · -- Case 3: time t.
    exact continuousOn_id

lemma xut_continuous {n m : ℕ} (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
  (hx_cont : Continuous x) (hu_cont : Continuous u) :
  Continuous (fun t => xut x u t) := by
  refine continuous_pi fun i => ?_
  unfold xut Three_fpasteFin funmap_Three
  simp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
  split_ifs with h1 h2
  · exact (continuous_apply ⟨i.val, h2⟩).comp hx_cont
  · let j_val : ℕ := i.val - n
    have hj_val_lt : j_val < m := by omega
    exact (continuous_apply ⟨j_val, hj_val_lt⟩).comp hu_cont
  · exact continuous_id

-- Coordinate projections from Fin (n + m + n + 1) → ℝ are C∞.
lemma eval_at_index_contDiff (i : Fin (n + m + n + 1)) :
    ContDiff ℝ ⊤ (fun (f : Fin (n + m + n + 1) → ℝ) => f i) := by
  let proj : (Fin (n + m + n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact proj.contDiff

-- The composition of Three_pasteFin with extraction maps is C∞.
lemma three_pasteFin_comp_getters_contDiff (n m : ℕ) :
  ContDiff ℝ ⊤ (fun (vt : Fin (n + m + n + 1) → ℝ) =>
    (Three_pasteFin (get_state' vt) (get_control' vt) (fun (_ : Fin 1) => get_time' vt) : Fin (n + m + 1) → ℝ)) := by
  -- Use continuity of Pi types: continuity of each component.
  refine contDiff_pi.mpr fun (i : Fin (n + m + 1)) => ?_
  -- Split into three cases according to the location of i.
  by_cases hi : (i : ℕ) < n + m
  · -- Case 1: i lies in the state or control block.
    by_cases hi' : (i : ℕ) < n
    · -- Subcase 1.1: i lies in the state block (i < n).
      have hj : i.val < n + m + n + 1 := by omega
      let j : Fin (n + m + n + 1) := ⟨i.val, hj⟩
      have h_eq : (fun (vt : Fin (n + m + n + 1) → ℝ) =>
          Three_pasteFin (get_state' vt) (get_control' vt) (fun _ => get_time' vt) i) =
        (fun vt => vt j) := by
        ext vt
        simp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin, get_state',
              Four_pasteFin_fst, hi, hi', j]
      rw [h_eq]
      exact eval_at_index_contDiff j
    · -- Subcase 1.2: i lies in the control block (n ≤ i < n + m).
      have hk : i.val - n < m := by omega
      have hj : n + (i.val - n) < n + m + n + 1 := by omega
      let j : Fin (n + m + n + 1) := ⟨n + (i.val - n), hj⟩
      have h_eq : (fun (vt : Fin (n + m + n + 1) → ℝ) =>
          Three_pasteFin (get_state' vt) (get_control' vt) (fun _ => get_time' vt) i) =
        (fun vt => vt j) := by
        ext vt
        simp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin, get_control',
              Four_pasteFin_snd, hi, hi', j]
      rw [h_eq]
      exact eval_at_index_contDiff j
  · -- Case 2: i lies in the time block (i = n + m).
    have : (i : ℕ) = n + m := by omega
    have hj : n + m + n < n + m + n + 1 := by omega
    let j : Fin (n + m + n + 1) := ⟨n + m + n, hj⟩
    have h_eq : (fun (vt : Fin (n + m + n + 1) → ℝ) =>
        Three_pasteFin (get_state' vt) (get_control' vt) (fun _ => get_time' vt) i) =
      (fun vt => vt j) := by
      ext vt
      simp [Three_pasteFin, Three_pasteFin_fstsnd_trd, get_time',
            Four_pasteFin_frth, this, j]
    rw [h_eq]
    exact eval_at_index_contDiff j


lemma control_hamiltonian_function'_contDiff (n m : ℕ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g) :
  ContDiff ℝ 1 ((fun (x, u, p, t) => control_hamiltonian_function' f g (xupt x u p t)) : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ) := by
  let H : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ :=
    fun (x, u, p, t) => control_hamiltonian_function' f g (xupt x u p t)
  have h_H_smooth : ContDiff ℝ 1 H := by
      unfold H control_hamiltonian_function'
      -- Decompose into g(x,u,t) and p·f(x,u,t).
      refine ContDiff.add ?_ ?_
      have h_g_comp : ContDiff ℝ 1 (g ∘ (fun (xup : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) =>
        Three_pasteFin xup.1 xup.2.1 (fun _ => xup.2.2.2))) := by
          apply ContDiff.comp hg_smooth
          rw [contDiff_pi]
          intro i
          dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          split_ifs
          · -- Case 1: x component (projection xup.1).
            rename_i h_lt_mn h_lt_n
            let L := (ContinuousLinearMap.proj (R := ℝ) ⟨↑i, h_lt_n⟩).comp
                     (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ))
            exact L.contDiff.of_le le_top
          · -- Case 2: u component (projection xup.2.1).
            rename_i h_lt_mn h_not_lt_n
            have h_idx : i.val - n < m := by omega
            let L : ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
              (ContinuousLinearMap.proj (R := ℝ) ⟨i.val - n, h_idx⟩).comp
              ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin n → ℝ) × ℝ)).comp
               (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ)))
            exact L.contDiff.of_le le_top
          · -- Case 3: t component (projection xup.2.2.2).
            exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
      -- Subgoal 1.
      convert h_g_comp using 1
      ext x
      dsimp
      simp only [get_state', get_control', get_time', xupt,
                 Four_pasteFin_fst_eq, Four_pasteFin_snd_eq, Four_pasteFin_frth_eq]
      -- Subgoal 2.
      simp only [get_state', get_control', get_costate', get_time', xupt,
                 Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                 Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
      simp only [dotProduct]
      apply ContDiff.sum
      intro i _
      apply ContDiff.mul
      ·
        let L : ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
           ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin n → ℝ) × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ))))
        exact L.contDiff.of_le le_top
      · -- Define the composite G = f ∘ Φ.
        let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
        refine proj_i.contDiff.comp ?_
        refine hf_smooth.comp ?_
        rw [contDiff_pi]
        intro j
        dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
        split_ifs
        -- Case 1: x.
        · rename_i h_lt_mn h_lt_n
          let L := (ContinuousLinearMap.proj (R := ℝ) ⟨↑j, h_lt_n⟩).comp
                   (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ))
          exact L.contDiff.of_le le_top
        -- Case 2: u.
        · rename_i h_lt_mn h_not_lt_n
          have h_idx : j.val - n < m := by omega
          let L := (ContinuousLinearMap.proj (R := ℝ) ⟨↑j - n, h_idx⟩).comp
                   ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin n → ℝ) × ℝ)).comp
                    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ)))
          exact L.contDiff.of_le le_top
        -- Case 3: t.
        · refine ContDiff.comp contDiff_snd ?_
          refine ContDiff.comp contDiff_snd ?_
          exact contDiff_snd
  exact h_H_smooth

lemma extract_continuous (n m : ℕ) :
  Continuous ((fun vt => (get_state' vt, get_control' vt, get_costate' vt, get_time' vt)) : (Fin (n + m + n + 1) → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) := by
  let extract : (Fin (n + m + n + 1) → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ :=
    fun vt => (get_state' vt, get_control' vt, get_costate' vt, get_time' vt)
  have h_extract_cont : Continuous extract := by
    refine continuous_prodMk.mpr ⟨?_, continuous_prodMk.mpr ⟨?_, continuous_prodMk.mpr ⟨?_, ?_⟩⟩⟩
    · unfold get_state' Four_pasteFin_fst
      refine continuous_pi (fun i => ?_)
      exact continuous_apply _
    · unfold get_control' Four_pasteFin_snd
      refine continuous_pi (fun i => ?_)
      exact continuous_apply _
    · unfold get_costate' Four_pasteFin_trd
      refine continuous_pi (fun i => ?_)
      exact continuous_apply _
    · unfold get_time' Four_pasteFin_frth
      exact continuous_apply _
  exact h_extract_cont

-- Use an analogous argument for continuity of grad_func.
theorem grad_H_x'_func_continuous (n m : ℕ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (k : Fin n) :
  Continuous (fun (vt : Fin (n + m + n + 1) → ℝ) =>
    grad_H_x' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k) := by
  let grad_func : (Fin (n + m + n + 1) → ℝ) → ℝ :=
    fun vt => grad_H_x' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k
  -- Step 1: define extract and establish its continuity.
  let extract : (Fin (n + m + n + 1) → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ :=
    fun vt => (get_state' vt, get_control' vt, get_costate' vt, get_time' vt)
  -- Prove continuity of extract.
  have h_extract_cont : Continuous extract := by
    exact extract_continuous n m
  -- Step 2: define grad_fn and establish its continuity.
  let grad_fn : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ :=
    fun (x, u, p, t) => grad_H_x' f g x u p t k
  -- Prove continuity of grad_fn.
  have h_grad_fn_cont : Continuous grad_fn := by
    unfold grad_fn grad_H_x'
    -- Step 2.1: define the control Hamiltonian.
    let H : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ :=
      fun (x, u, p, t) => control_hamiltonian_function' f g (xupt x u p t)
    -- Step 2.2: prove that H is C¹.
    have h_H_smooth : ContDiff ℝ 1 H := by
      exact control_hamiltonian_function'_contDiff n m f g hf_smooth hg_smooth
    -- Step 2.3: the gradient of a C¹ function on a finite-dimensional space is continuous.
    -- Auxiliary theorem: grad_H_x' equals the Fréchet derivative of H in the first variable evaluated at the k-th basis vector.
    have h_grad_fn_eq : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ),
        grad_H_x' f g x u p t k = (fderiv ℝ (fun (x' : Fin n → ℝ) => H (x', u, p, t)) x) (Pi.single k 1) := by
      intro x u p t
      unfold grad_H_x'
      let H_x : (Fin n → ℝ) → ℝ := fun x' => H (x', u, p, t)
      -- Prove that a gradient component equals the directional derivative.
      have h_grad_fdrive: grad_in_Fn H_x x k = (fderiv ℝ H_x x) (Pi.single k 1) := by
        rfl
      exact h_grad_fdrive
    have h_target_eq : (fun (x, u, p, t) => grad_H_x' f g x u p t k) =
                       (fun (x, u, p, t) => (fderiv ℝ (fun (x' : Fin n → ℝ) => H (x', u, p, t)) x) (Pi.single k 1)) := by
      ext ⟨x, u, p, t⟩
      exact h_grad_fn_eq x u p t
    let F : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ((Fin n → ℝ) →L[ℝ] ℝ) :=
      fun (x, u, p, t) => fderiv ℝ (fun (x' : Fin n → ℝ) => H (x', u, p, t)) x
    have hF_cont : Continuous F := by
      let H_tuple := fun (xup : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) =>
        H (xup.1, xup.2.1, xup.2.2.1, xup.2.2.2)
      have h_H_C1 : ContDiff ℝ 1 H_tuple := by
        convert h_H_smooth using 1
      have h_fderiv_cont : Continuous (fderiv ℝ H_tuple) :=
        h_H_C1.continuous_fderiv one_ne_zero
      let iota : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) :=
        ContinuousLinearMap.inl ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ)
      let post_comp_iota : (((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) ℝ).flip iota
      have h_eq : F = post_comp_iota ∘ (fderiv ℝ H_tuple) := by
        ext x v
        simp [F, H_tuple, post_comp_iota, iota]
        -- Relate the partial and total derivatives using the partial-map definition: fderiv f x v = fderiv (fun x => f(x, y)) x v (schematically).
        let iota_v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ := (v, 0, 0, 0)
        let g_map := fun (x' : Fin n → ℝ) => (x', x.2.1, x.2.2.1, x.2.2.2)
        let inl := ContinuousLinearMap.inl ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ)
        change (fderiv ℝ (H_tuple ∘ g_map) x.1) v = _
        have h_g_deriv : HasFDerivAt g_map inl x.1 := by
          apply HasFDerivAt.prodMk
          · exact hasFDerivAt_id _
          · exact hasFDerivAt_const _ _
        have h_H_diff : DifferentiableAt ℝ H_tuple (g_map x.1) :=
          (h_H_smooth.differentiable one_ne_zero).differentiableAt
        rw [fderiv_comp x.1 h_H_diff h_g_deriv.differentiableAt]
        rw [h_g_deriv.fderiv]
        simp only [inl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        rfl
      rw [h_eq]
      exact post_comp_iota.continuous.comp h_fderiv_cont
    let e_k : Fin n → ℝ := Pi.single k 1
    let eval_fn : ((Fin n → ℝ) →L[ℝ] ℝ) → ℝ := fun L => L e_k
    have h_eval_cont : Continuous eval_fn := continuous_eval_const e_k
    have h_cont_right : Continuous (fun (x, u, p, t) => (fderiv ℝ (fun (x' : Fin n → ℝ) => H (x', u, p, t)) x) (Pi.single k 1)) :=
      h_eval_cont.comp hF_cont
    exact h_cont_right.congr (congr_fun h_target_eq.symm)
  have h_grad_func_eq : grad_func = grad_fn ∘ extract := by
    ext vt
    simp [grad_func, grad_fn, extract]
  show Continuous grad_func
  rw [h_grad_func_eq]
  exact h_grad_fn_cont.comp h_extract_cont


-- The total derivative evaluated along v equals the dot product of the gradient and v.
lemma grad_in_Fn_dotProduct_eq_fderiv (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x h : Fin n → ℝ) :
  fderiv ℝ f x h = dotProduct (grad_in_Fn f x) h := by
  unfold grad_in_Fn
  have hv : h = ∑ i : Fin n, h i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hv]
  simp [dotProduct, Finset.sum_apply, map_sum, map_smul, smul_eq_mul,
    Pi.single_apply, mul_comm]



theorem grad_H_x'_component_eq
  (n m : ℕ) (t : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (k : Fin n) (hk_val_lt : ↑k < n + m + 1):
  grad_H_x' f g (x t) (u t) (p t) t k =
    (fderiv ℝ g (xut x u t)) (Fnm_e_xn_basis k) +
    ∑ i, p t i * (fderiv ℝ f (xut x u t)) (Fnm_e_xn_basis k) i := by
  -- Introduce abbreviated notation.
  set A := xut x u t with hA_def
  set e_k : Fin (n + m + 1) → ℝ := fun i => if i = ⟨k, hk_val_lt⟩ then 1 else 0 with he_k_def
  set x_t := x t with hx_t_def
  set u_t := u t with hu_t_def
  set p_t := p t with hp_t_def
  -- Construct v_k, the k-th basis vector of Fin n → ℝ.
  set v_k : Fin n → ℝ := fun j => if j = k then 1 else 0 with hv_k_def
  -- Define H_x: (Fin n → ℝ) → ℝ.
  let H_x : (Fin n → ℝ) → ℝ := fun x' =>
    let v_xut : Fin (n + m + 1) → ℝ := Three_pasteFin x' u_t (fun _ => t)
    g v_xut + dotProduct p_t (f v_xut)
  let ψ : ℝ → Fin (n + m + 1) → ℝ := fun h =>
      Three_pasteFin (x_t + h • v_k) u_t (fun _ => t)

  -- Key property: a gradient component equals the directional derivative along its basis vector.
  have h_dir_deriv : deriv (fun h : ℝ => H_x (x_t + h • v_k)) 0 = (grad_in_Fn H_x x_t) k := by
    -- Step 1: prove differentiability of H_x at x_t.
    have h_diff_H_x : DifferentiableAt ℝ H_x x_t := by
      unfold H_x
      let T : (Fin n → ℝ) → (Fin (n + m + 1) → ℝ) := fun x' => Three_pasteFin x' u_t (fun _ => t)
      have hT_diff : Differentiable ℝ T := by
        rw [differentiable_pi]
        intro i
        dsimp [T, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
        by_cases h : i.val < n + m
        · -- Case 1: i.val < n + m.
          simp [h]
          by_cases h' : i.val < n
          · -- State component: x' ↦ x' ⟨i.val, h'⟩.
            simp [h']
            exact differentiable_apply (⟨i.val, h'⟩ : Fin n)
          · -- Control component: constant function.
            simp [h']
        · -- Case 2: i.val ≥ n + m (time component).
          simp [h]
      have h1 : DifferentiableAt ℝ (g ∘ T) x_t :=
        (hg_smooth.differentiable one_ne_zero (T x_t)).comp x_t hT_diff.differentiableAt
      have h2 : DifferentiableAt ℝ (fun x' => dotProduct p_t (f (T x'))) x_t := by
        let L : (Fin n → ℝ) →L[ℝ] ℝ :=
          { toFun := fun v => dotProduct p_t v
            map_add' := by
              intro x y
              simp [dotProduct, Finset.sum_add_distrib, mul_add]
            map_smul' := by
              intro c x
              simp [dotProduct, Finset.mul_sum, mul_left_comm]
            cont := by
              refine continuous_finsetSum _ fun i _ => ?_
              exact continuous_const.mul (continuous_apply i) }
        have hL_diff : DifferentiableAt ℝ L (f (T x_t)) := L.differentiableAt
        have hf_comp : DifferentiableAt ℝ (f ∘ T) x_t :=
          (hf_smooth.differentiable one_ne_zero (T x_t)).comp x_t hT_diff.differentiableAt
        have h_comp : DifferentiableAt ℝ (fun x' => L (f (T x'))) x_t :=
          DifferentiableAt.comp x_t hL_diff hf_comp
        have h_eq : (fun x' => L (f (T x'))) = (fun x' => dotProduct p_t (f (T x'))) := by
          ext x''
          simp [L]
        rw [h_eq] at h_comp
        exact h_comp
      -- The sum of differentiable functions is differentiable.
      exact DifferentiableAt.add h1 h2
    -- Step 2: compute the directional derivative as the Fréchet derivative applied to v_k.
    have h_has_deriv : HasDerivAt (fun h : ℝ => H_x (x_t + h • v_k)) (fderiv ℝ H_x x_t v_k) 0 := by
      have h_hasFDeriv : HasFDerivAt H_x (fderiv ℝ H_x x_t) x_t := h_diff_H_x.hasFDerivAt
      let g : ℝ → Fin n → ℝ := fun h => x_t + h • v_k
      have h_inner : HasDerivAt g v_k 0 := by
        dsimp [g]
        exact hasDerivAt_const_add_smul x_t v_k 0
      have g_zero : g 0 = x_t := by
        unfold g
        simp
      have h_hasFDeriv_g0 : HasFDerivAt H_x (fderiv ℝ H_x x_t) (g 0) := by
        simpa [← g_zero] using h_hasFDeriv
      have h_chain : HasDerivAt (H_x ∘ g) ((fderiv ℝ H_x x_t) v_k) 0 :=
        h_hasFDeriv_g0.comp_hasDerivAt 0 h_inner
      change HasDerivAt (H_x ∘ g) ((fderiv ℝ H_x x_t) v_k) 0
      exact h_chain
    -- Step 3: express the derivative using deriv.
    have h_deriv_eq : deriv (fun h : ℝ => H_x (x_t + h • v_k)) 0 = fderiv ℝ H_x x_t v_k := by
      rw [h_has_deriv.deriv]
    -- Step 4: prove fderiv ℝ H_x x_t v_k = (grad_in_Fn H_x x_t) k.
    have h_fderiv_eq : fderiv ℝ H_x x_t v_k = (grad_in_Fn H_x x_t) k := by
      -- Use the gradient–directional derivative relationship.
      have h_key : fderiv ℝ H_x x_t v_k = dotProduct (grad_in_Fn H_x x_t) v_k := by
        exact grad_in_Fn_dotProduct_eq_fderiv n H_x x_t v_k
      calc
        fderiv ℝ H_x x_t v_k = dotProduct (grad_in_Fn H_x x_t) v_k := h_key
        _ = ∑ i, (grad_in_Fn H_x x_t) i * v_k i := rfl
        _ = (grad_in_Fn H_x x_t) k := by
          simp only [v_k]
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ h_ne
            simp [h_ne]
          · simp
    -- Combine the results.
    rw [h_deriv_eq, h_fderiv_eq]
  -- Compute the derivative of H_x(x_t + h v_k).
  have h_calc_deriv : deriv (fun h : ℝ => H_x (x_t + h • v_k)) 0 =
      (fderiv ℝ g A) e_k + ∑ i, p_t i * (fderiv ℝ f A) e_k i := by
    -- Define an auxiliary function.
    let ψ : ℝ → Fin (n + m + 1) → ℝ := fun h =>
      Three_pasteFin (x_t + h • v_k) u_t (fun _ => t)
    -- Note that ψ(h) = A + h • e_k.
    have hψ_eq : ψ = fun h => A + h • e_k := by
      ext h i
      dsimp [ψ, A, xut, Three_fpasteFin, funmap_Three, Three_pasteFin,
             Three_pasteFin_fstsnd_trd, pasteFin, e_k, v_k] at *
      split_ifs with h1 h2
      · simp only [hx_t_def]
      · simp only [Fin.ext_iff] at *
        omega
      · simp only [Fin.ext_iff] at *
        omega
      · rw [mul_zero]
      · simp only [Fin.ext_iff] at *
        omega
      · simp only [hu_t_def]
        simp only [mul_zero, add_zero]
      · simp only [Fin.ext_iff] at *
        omega
      · rw [mul_zero, add_zero]
    -- Compute the derivative of ψ at 0.
    have hψ_deriv : HasDerivAt ψ e_k 0 := by
      rw [hψ_eq]
      apply hasDerivAt_pi.mpr
      intro i
      by_cases hi : i = ⟨k, hk_val_lt⟩
      · simp [hi, e_k]
        apply HasDerivAt.const_add
        exact hasDerivAt_id _
      · simp [hi, e_k]
        exact hasDerivAt_const _ _
    -- Compute the derivative of g ∘ ψ at 0.
    have h_g_comp_deriv : HasDerivAt (g ∘ ψ) ((fderiv ℝ g A) e_k) 0 := by
      have h_g_diff : HasFDerivAt g (fderiv ℝ g A) A :=
        (hg_smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h_psi_0 : ψ 0 = A := by rw [hψ_eq]; simp
      rw [← h_psi_0] at h_g_diff ⊢
      -- Apply the chain rule.
      exact h_g_diff.comp_hasDerivAt 0 hψ_deriv
    -- Compute the derivative of f ∘ ψ at 0.
    have h_f_comp_deriv : HasDerivAt (f ∘ ψ) ((fderiv ℝ f A) e_k) 0 := by
      have h_f_diff : HasFDerivAt f (fderiv ℝ f A) A :=
        (hf_smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h_psi_0 : ψ 0 = A := by rw [hψ_eq]; simp
      rw [← h_psi_0] at h_f_diff ⊢
      exact h_f_diff.comp_hasDerivAt 0 hψ_deriv
    -- Compute the derivative of the dot-product term p_t · (f ∘ ψ) at 0.
    have h_dot_deriv : HasDerivAt (fun h => dotProduct p_t ((f ∘ ψ) h))
        (dotProduct p_t ((fderiv ℝ f A) e_k)) 0 := by
      -- Define the dot product as a linear map.
      let L : (Fin n → ℝ) →L[ℝ] ℝ :=
        { toFun := fun w => dotProduct p_t w
          map_add' := fun x y => by
            simp [dotProduct, Finset.sum_add_distrib, mul_add]
          map_smul' := fun c x => by
            simp [dotProduct, Finset.mul_sum, mul_left_comm]
          cont := by
            refine continuous_finsetSum _ fun i _ => ?_
            exact continuous_const.mul (continuous_apply i) }
      have h_L_diff : HasFDerivAt L L ((f ∘ ψ) 0) := L.hasFDerivAt
      -- Apply the chain rule.
      change HasDerivAt (L ∘ f ∘ ψ) (L ((fderiv ℝ f A) e_k)) 0
      exact h_L_diff.comp_hasDerivAt 0 h_f_comp_deriv
    -- Combine the two terms.
    have h_total_deriv : HasDerivAt (fun (h : ℝ) => H_x (x_t + h • v_k))
        ((fderiv ℝ g A) e_k + dotProduct p_t ((fderiv ℝ f A) e_k)) 0 := by
      dsimp [H_x]
      exact HasDerivAt.add h_g_comp_deriv h_dot_deriv
    rw [h_total_deriv.deriv]
    simp [dotProduct]
  -- Combine both equalities.
  rw [h_calc_deriv] at h_dir_deriv
  -- Show that the state gradient of the Hamiltonian is the gradient of the partial function with u, p, and t held fixed.
  have h_grad_eq : grad_H_x' f g x_t u_t p_t t = grad_in_Fn H_x x_t := by
    unfold grad_H_x'
    dsimp
    let H_standard := fun x' => control_hamiltonian_function' f g (xupt x' u_t p_t t)
    have h_func_eq : H_standard = H_x := by
      ext x'
      dsimp [H_standard, control_hamiltonian_function', xupt]
      simp only [get_state', get_control', get_costate', get_time',
                 Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                 Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
      dsimp [H_x]
    let lhs_fun := fun x' => control_hamiltonian_function' f g (xupt x' u_t p_t t)
    have h_eq : lhs_fun = H_x := by
      ext x'
      dsimp [lhs_fun, control_hamiltonian_function', xupt, H_x]
      simp only [get_state', get_control', get_costate', get_time',
                 Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                 Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
    change grad_in_Fn lhs_fun x_t = grad_in_Fn H_x x_t
    rw [h_eq]
  -- Final result.
  rw [congr_fun h_grad_eq k]
  exact h_dir_deriv.symm

lemma grad_H_x'_component_continuous
    (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
    (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
    (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u) (hp_smooth : ContDiff ℝ 1 p)
    (k : Fin n) :
    Continuous fun t => grad_H_x' f g (x t) (u t) (p t) t k := by
  -- Obtain continuity from ContDiff.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  -- Prove continuity of xut x u.
  have h_xut_cont : Continuous (xut x u) := by
    simpa using xut_continuous x u hx_cont hu_cont
  -- Since f and g are C¹, their Fréchet derivatives are continuous.
  have h_g_fderiv_cont : Continuous (fderiv ℝ g) :=
    hg_smooth.continuous_fderiv one_ne_zero
  have h_f_fderiv_cont : Continuous (fderiv ℝ f) :=
    hf_smooth.continuous_fderiv one_ne_zero
  -- Define the basis vector e_k.
  set e_k : Fin (n + m + 1) → ℝ := fun i => if i = ⟨k, by omega⟩ then 1 else 0 with he_k_def
  -- Prove continuity of evaluation of a continuous linear map at the fixed vector e_k.
  have h_eval_cont_g : Continuous fun (L : (Fin (n + m + 1) → ℝ) →L[ℝ] ℝ) => L e_k := by
    let eval_e_k : ((Fin (n + m + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toFun := fun L => L e_k
        map_add' := by intro L1 L2; simp
        map_smul' := by intro c L; simp
        cont := by continuity }
    exact eval_e_k.continuous
  -- First term: (fderiv ℝ g (xut x u t)) e_k is continuous.
  have h_term1_cont : Continuous fun t => (fderiv ℝ g (xut x u t)) e_k := by
    have h_comp1 : Continuous fun (vt : Fin (n + m + 1) → ℝ) => (fderiv ℝ g vt) e_k :=
      Continuous.comp h_eval_cont_g h_g_fderiv_cont
    exact Continuous.comp h_comp1 h_xut_cont
  have h_eval_cont_f : Continuous fun (L : (Fin (n + m + 1) → ℝ) →L[ℝ] (Fin n → ℝ)) => L e_k := by
    refine continuous_pi ?_
    intro i
    have h_eval_cont_f_i : Continuous fun (L : ((Fin (n + m + 1) → ℝ) →L[ℝ] (Fin n → ℝ))) => (L e_k) i := by
      let φ : ((Fin (n + m + 1) → ℝ) →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
        { toFun := fun L => (L e_k) i
          map_add' := by
            intro L1 L2
            simp
          map_smul' := by
            intro c L
            simp }
      exact φ.continuous_of_finiteDimensional
    continuity
  have h_term2_comp_cont : Continuous fun (vt : Fin (n + m + 1) → ℝ) => (fderiv ℝ f vt) e_k := by
    exact Continuous.comp h_eval_cont_f h_f_fderiv_cont
  have h_term2_cont_i (i : Fin n) : Continuous fun t => (fderiv ℝ f (xut x u t)) e_k i :=
    (continuous_apply i).comp (Continuous.comp h_term2_comp_cont h_xut_cont)
  -- Second term: ∑ i, p t i * (fderiv ℝ f (xut x u t)) e_k i is continuous.
  have h_term2_cont : Continuous fun t => ∑ i, p t i * (fderiv ℝ f (xut x u t)) e_k i := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ (h_term2_cont_i i)
    exact (continuous_apply i).comp hp_cont
  -- Use the expression from grad_H_x'_component_eq.
  have h_expr : ∀ t, grad_H_x' f g (x t) (u t) (p t) t k =
      (fderiv ℝ g (xut x u t)) e_k + ∑ i, p t i * (fderiv ℝ f (xut x u t)) e_k i := by
    intro t
    -- Verify the index bound ↑k < n + m + 1.
    have hk_val_lt : (k : ℕ) < n + m + 1 := by
      omega
    exact grad_H_x'_component_eq n m t f g x u p hf_smooth hg_smooth k hk_val_lt
  -- Sum of the two continuous terms.
  have h_sum_cont : Continuous fun t =>
      (fderiv ℝ g (xut x u t)) e_k + ∑ i, p t i * (fderiv ℝ f (xut x u t)) e_k i :=
    Continuous.add h_term1_cont h_term2_cont
  -- Rewrite the goal using the expression.
  refine h_sum_cont.congr fun t => ?_
  exact (h_expr t).symm

-- Leibniz integral rule (interchange differentiation and integration).
theorem grad_H_x'_deriv_integral_swap (t0 tf : ℝ) (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u) (hp_smooth : ContDiff ℝ 1 p)
  (hδx_smooth : ∀ t, DifferentiableAt ℝ δx t)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (h_time : t0 < tf)
  (k : Fin n) (η : ℝ → ℝ) (hη_smooth : ContDiff ℝ 1 η) (hη_t0 : η t0 = 0) (hη_tf : η tf = 0)
  (hδx_eq : δx = fun s => η s • (fun j => if j = k then (1 : ℝ) else 0))
  (hδu_eq : δu = fun _ => 0) (hδp_eq : δp = fun _ => 0) :
  deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
  ∫ s in t0..tf, (grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s) * η s := by
  unfold Fnm_J_aug_fun
  -- Define the integrand L(ε, s).
  set L : ℝ → ℝ → ℝ := fun ε s =>
    g (xut (x + ε • δx) (u + ε • δu) s) +
    dotProduct ((p + ε • δp) s) (f (xut (x + ε • δx) (u + ε • δu) s) - deriv (x + ε • δx) s)
  -- Define the derivative function F'(ε, s).
  set F' : ℝ → ℝ → ℝ := fun ε s =>
    let x_t := x s
    let u_t := u s
    let p_t := p s
    let δx_t := δx s
    let δu_t := δu s
    let δp_t := δp s
    -- Compute the expression for ∂L/∂ε(ε, s).
    let deriv_g := (fderiv ℝ g (xut (x + ε • δx) (u + ε • δu) s))
      (fun i => if i = ⟨k.val, by omega⟩ then η s else 0)
    let deriv_dot :=
      dotProduct (δp_t) (f (xut (x + ε • δx) (u + ε • δu) s) - deriv (x + ε • δx) s) +
      dotProduct ((p + ε • δp) s)
        ((fderiv ℝ f (xut (x + ε • δx) (u + ε • δu) s))
          (fun i => if i = ⟨k.val, by omega⟩ then η s else 0) - deriv δx s)
    deriv_g + deriv_dot
  -- Verify continuity conditions.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  have hη_cont : Continuous η := hη_smooth.continuous
  -- Continuity of δx, δu, and δp.
  have hδx_cont : Continuous δx := by
    rw [hδx_eq]
    exact Continuous.smul hη_cont continuous_const
  have hδu_cont : Continuous δu := by
    rw [hδu_eq]
    exact continuous_const
  have hδp_cont : Continuous δp := by
    rw [hδp_eq]
    exact continuous_const
  -- Continuity of derivatives.
  have hxdot_cont : Continuous (deriv x) := hx_smooth.continuous_deriv le_rfl
  have hudot_cont : Continuous (deriv u) := hu_smooth.continuous_deriv le_rfl
  have hpdot_cont : Continuous (deriv p) := hp_smooth.continuous_deriv le_rfl
  have hδxdot_cont : Continuous (deriv δx) := by
    rw [hδx_eq]
    have h_eta_deriv_cont : Continuous (deriv η) := hη_smooth.continuous_deriv (le_refl 1)
    let e_k : Fin n → ℝ := fun j => if j = k then 1 else 0
    have h_ek_cont : Continuous (fun (_ : ℝ) => e_k) := continuous_const
    apply Continuous.congr (f := fun s => (deriv η s) • e_k)
    exact h_eta_deriv_cont.smul h_ek_cont
    intro x
    symm
    apply deriv_smul_const
    exact hη_smooth.differentiable one_ne_zero x
  have hδudot_cont : Continuous (deriv δu) := by
    rw [hδu_eq, show deriv (fun (x : ℝ) => (0 : Fin m → ℝ)) = fun _ => (0 : Fin m → ℝ) from by
    ext x i; simp [deriv_const] ]
    exact continuous_const
  have hδpdot_cont : Continuous (deriv δp) := by
    rw [hδp_eq, show deriv (fun (x : ℝ) => (0 : Fin n → ℝ)) = fun _ => (0 : Fin n → ℝ) from by
    ext x i; simp [deriv_const] ]
    exact continuous_const
  -- Continuity of g and f.
  have g_cont : Continuous g := hg_smooth.continuous
  have f_cont : Continuous f := hf_smooth.continuous
  -- Continuity of the Fréchet derivative of g.
  have g_fderiv_cont : Continuous (fderiv ℝ g) := by
    exact hg_smooth.continuous_fderiv one_ne_zero
  -- Continuity of the Fréchet derivative of f.
  have f_fderiv_cont : Continuous (fderiv ℝ f) := by
    exact hf_smooth.continuous_fderiv one_ne_zero
  -- g is differentiable everywhere.
  have g_diff : ∀ z, DifferentiableAt ℝ g z := by
    intro z
    exact hg_smooth.differentiable one_ne_zero z
  -- f is differentiable everywhere.
  have f_diff : ∀ z, DifferentiableAt ℝ f z := by
    intro z
    exact hf_smooth.differentiable one_ne_zero z
  have hx_diff : ∀ t, DifferentiableAt ℝ x t := by
    intro t
    exact hx_smooth.differentiable (by norm_num) t

  -- Verify the time-interval conditions.
  have h_t_le : t0 ≤ tf := by linarith
  -- Show that L 0 is continuous.
  have h_cont_L0 : Continuous (L 0) := by
    unfold L
    -- Prove continuity of s ↦ g(...) + dotProduct(...).
    refine Continuous.add ?_ ?_
    · -- Continuity of the g term.
      have : Continuous (fun s : ℝ => xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) := by
        simp [hδx_eq, hδu_eq]
        exact continuousOn_univ.mp
          (xut_continuous_on hx_cont.continuousOn hu_cont.continuousOn)
      exact g_cont.comp this
    · -- Continuity of the dotProduct term.
      have h_cont1 : Continuous (fun s : ℝ => (p + (0 : ℝ) • δp) s) := by
        simp [hδp_eq]
        exact hp_cont
      have h_cont2 : Continuous (fun s : ℝ => f (xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) - deriv (x + (0 : ℝ) • δx) s) := by
        refine Continuous.sub ?_ ?_
        · -- Continuity of the f term.
          have : Continuous (fun s : ℝ => xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) := by
            simp [hδx_eq, hδu_eq]
            exact continuousOn_univ.mp
              (xut_continuous_on hx_cont.continuousOn hu_cont.continuousOn)
          exact f_cont.comp this
        · -- Continuity of the deriv term.
          simp [hδx_eq]
          exact hxdot_cont
      simp only [dotProduct]
      apply continuous_finsetSum
      intro i _
      apply Continuous.mul
      · exact (continuous_apply i).comp h_cont1
      · exact (continuous_apply i).comp h_cont2
  -- Prove integrability of L(ε, ·) at ε=0.
  have integrable_at0 : IntervalIntegrable (L 0) volume t0 tf :=
    h_cont_L0.intervalIntegrable t0 tf

  -- Use the C¹ assumptions and compact interval to obtain a constant bound C.
  obtain ⟨C, hC_pos, hC_bound⟩ : ∃ (C : ℝ) (hC : 0 ≤ C), ∀ (ε : ℝ) (s : ℝ),
      s ∈ Set.Icc t0 tf → ε ∈ Metric.ball (0 : ℝ) 1 → ‖F' ε s‖ ≤ C := by
    -- Use continuity of F' on the compact parameter-time domain to obtain a bound.
    have h_compact : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf) := by
      exact (isCompact_closedBall (0 : ℝ) 1).prod (isCompact_Icc : IsCompact (Set.Icc t0 tf))
    have h_cont : Continuous (fun (p : ℝ × ℝ) => F' p.1 p.2) := by
      unfold F'
      -- Continuity of the Fréchet derivative of g.
      have hg_fderiv_cont : Continuous (fderiv ℝ g) := by
          exact hg_smooth.continuous_fderiv one_ne_zero
      -- Continuity of the xut term.
      have h_xut_cont : Continuous fun (p : ℝ × ℝ) => xut (x + p.1 • δx) (u + p.1 • δu) p.2 := by
        refine continuous_pi fun i => ?_
        unfold xut Three_fpasteFin funmap_Three
        show Continuous fun (a : ℝ × ℝ) => Three_pasteFin ((x + a.1 • δx) a.2) ((u + a.1 • δu) a.2) (fun _ => a.2) i
        unfold Three_pasteFin Three_pasteFin_fstsnd_trd
        by_cases h : i.val < n + m
        · -- If i.val < n + m.
          unfold pasteFin
          by_cases h' : i.val < n
          · -- If i lies in the x block, show continuity of the perturbed path component.
            simp [h, h']
            apply Continuous.add
            · exact (continuous_apply _).comp (hx_cont.comp continuous_snd)
            · apply Continuous.mul
              · exact continuous_fst
              · exact (continuous_apply _).comp (hδx_cont.comp continuous_snd)
          · -- If i lies in the u block (within n+m), the perturbed path component is continuous.
            simp [h, h']
            apply Continuous.add
            · exact (continuous_apply _).comp (hu_cont.comp continuous_snd)
            · apply Continuous.mul
              · exact continuous_fst
              · exact (continuous_apply _).comp (hδu_cont.comp continuous_snd)
        · -- If i.val ≥ n + m, return the time component a.2.
          have : i.val = n + m := by omega
          have : i = ⟨n + m, by omega⟩ := by
            apply Fin.ext
            exact this
          rw [this]
          simp
          exact continuous_snd
      -- Continuity of the basis-vector term.
      have h_L_cont : Continuous (fun (p : ℝ × ℝ) => fderiv ℝ g (xut (x + p.1 • δx) (u + p.1 • δu) p.2)) :=
        Continuous.comp hg_fderiv_cont h_xut_cont
      let dir_vec := fun p : ℝ × ℝ => (fun i : Fin n => if i = ⟨k.val, by omega⟩ then η p.2 else 0)
      let full_dir_vec := fun p : ℝ × ℝ => (fun i : Fin (n + m + 1) => if i = ⟨k.val, by omega⟩ then η p.2 else 0)
      have h_vec_cont : Continuous full_dir_vec := by
        rw [continuous_pi_iff]
        intro i
        by_cases h : i = ⟨k.val, by omega⟩
        · simp only [full_dir_vec, h, if_true]
          exact hη_cont.comp continuous_snd
        · simp only [full_dir_vec, h, if_false]
          exact continuous_const
      -- Decompose into combinations of continuous functions.
      have h_cont1 : Continuous fun (pair : ℝ × ℝ) =>
          (fderiv ℝ g (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2))
          (fun i => if i = ⟨k.val, by omega⟩ then η pair.2 else 0) := by
        exact Continuous.clm_apply h_L_cont h_vec_cont
      have h_cont2 : Continuous fun (pair : ℝ × ℝ) =>
          dotProduct (δp pair.2) (f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2) := by
        simp [hδp_eq]
        exact continuous_const
      have h_cont3 : Continuous fun (pair : ℝ × ℝ) =>
          dotProduct ((p + pair.1 • δp) pair.2)
            ((fderiv ℝ f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2))
             (fun i => if i = ⟨k.val, by omega⟩ then η pair.2 else 0) - deriv δx pair.2) := by
        -- Since δp is identically zero, p + p.1 • δp = p.
        simp [hδp_eq]
        have hf_fderiv_cont : Continuous (fderiv ℝ f) := by
          exact hf_smooth.continuous_fderiv one_ne_zero
        have h_deriv_δx_cont : Continuous fun (p : ℝ × ℝ) => deriv δx p.2 :=
          hδxdot_cont.comp continuous_snd
        have h_f_part : Continuous fun (p : ℝ × ℝ) =>
            (fderiv ℝ f (xut (x + p.1 • δx) (u + p.1 • δu) p.2))
            (fun i => if i = ⟨k.val, by omega⟩ then η p.2 else 0) :=
          (hf_fderiv_cont.comp h_xut_cont).clm_apply h_vec_cont
        have h_sub : Continuous fun (p : ℝ × ℝ) =>
            (fderiv ℝ f (xut (x + p.1 • δx) (u + p.1 • δu) p.2))
              (fun i => if i = ⟨k.val, by omega⟩ then η p.2 else 0) - deriv δx p.2 :=
          Continuous.sub h_f_part h_deriv_δx_cont
        apply Continuous.sub
        · -- Show continuity of the first term p · Df[...].
          simp only [dotProduct]
          apply continuous_finsetSum
          intro i _
          apply Continuous.mul
          · exact (continuous_apply i).comp (hp_cont.comp continuous_snd)
          · exact (continuous_apply i).comp h_f_part
        · -- Show continuity of the second term p · deriv δx.
          simp only [dotProduct]
          apply continuous_finsetSum
          intro i _
          apply Continuous.mul
          · exact (continuous_apply i).comp (hp_cont.comp continuous_snd)
          · exact (continuous_apply i).comp h_deriv_δx_cont
      exact Continuous.add h_cont1 (Continuous.add h_cont2 h_cont3)
    -- Prove nonemptiness of the compact set.
    have h_nonempty : (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf).Nonempty := by
      refine ⟨(0, t0), ?_⟩
      constructor
      · simp [Metric.mem_closedBall, zero_le_one]
      · dsimp
        constructor
        · exact le_rfl
        · exact h_t_le
    have h_bounded : ∃ C, ∀ p ∈ Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf, ‖F' p.1 p.2‖ ≤ C := by
      have h_cont_g : ContinuousOn (fun (p : ℝ × ℝ) => ‖F' p.1 p.2‖)
        (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf) := by
        exact (Continuous.norm h_cont).continuousOn
      -- A continuous real-valued function attains a maximum on a nonempty compact set.
      obtain ⟨p_max, hp_max, h_max⟩ := h_compact.exists_isMaxOn h_nonempty h_cont_g
      refine ⟨‖F' p_max.1 p_max.2‖, fun p hp => h_max hp⟩
    rcases h_bounded with ⟨C, hC_bound'⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro ε s hs hε
    have h_mem : (ε, s) ∈ Metric.closedBall 0 1 ×ˢ Set.Icc t0 tf := by
      constructor
      · apply Metric.ball_subset_closedBall
        exact hε
      · exact hs
    specialize hC_bound' (ε, s) h_mem
    linarith [le_max_left C 0]

  -- Construct the dominating function M.
  let M : ℝ → ℝ := fun _ => C
  -- Prove integrability of M.
  have M_int : IntervalIntegrable M volume t0 tf := by simp [M]
  -- Establish the Leibniz integral rule at ε=0.
  have has_deriv_at_zero : HasDerivAt (fun ε => ∫ t in t0..tf, L ε t)
      (∫ t in t0..tf, F' 0 t) 0 := by
    -- Define s as the open ball centered at 0 with radius 1.
    let s : Set ℝ := Metric.ball (0 : ℝ) 1
    -- Prove that s is a neighborhood of 0.
    have hs : s ∈ nhds (0 : ℝ) := by
      exact Metric.ball_mem_nhds 0 (by norm_num)
    -- For ε near 0, show that L ε is a.e. strongly measurable.
    have hF_meas : ∀ᶠ (x : ℝ) in nhds 0,
      MeasureTheory.AEStronglyMeasurable (L x) (volume.restrict (Set.uIoc t0 tf)) := by
      have h_mem : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
      filter_upwards [h_mem] with ε hε
      -- First show continuity of x + ε • δx and u + ε • δu.
      have hx_cont_eps : Continuous (x + ε • δx) := by
        exact hx_cont.add (hδx_cont.const_smul ε)
      have hu_cont_eps : Continuous (u + ε • δu) := by
        exact hu_cont.add (hδu_cont.const_smul ε)
      -- Show continuity of L ε, hence strong measurability.
      have h_cont : Continuous (L ε) := by
        unfold L
        refine Continuous.add ?_ ?_
        · -- g (xut (x + ε • δx) (u + ε • δu) s) is continuous.
          refine g_cont.comp ?_
          exact xut_continuous (x + ε • δx) (u + ε • δu) hx_cont_eps hu_cont_eps
        · -- Continuity of the dot-product term.
          simp_rw [dotProduct]
          refine continuous_finsetSum _ fun i _ => ?_
          refine Continuous.mul ?_ ?_
          · -- (p + ε • δp) s is continuous.
            exact (continuous_apply i).comp (hp_cont.add (hδp_cont.const_smul ε))
          · -- (f (xut ...) - deriv (x + ε • δx) s) is continuous.
            have h1 : Continuous fun t => f (xut (x + ε • δx) (u + ε • δu) t) i :=
              (continuous_apply i).comp (f_cont.comp (xut_continuous (x + ε • δx) (u + ε • δu) hx_cont_eps hu_cont_eps))
            have h2 : Continuous fun t => deriv (x + ε • δx) t i := by
              have h_deriv_eq : deriv (x + ε • δx) = deriv x + ε • deriv δx := by
                funext t
                exact deriv_fun_add_const_smul x δx ε t (hx_diff t) (hδx_smooth t)
              rw [h_deriv_eq]
              exact (continuous_apply i).comp (hxdot_cont.add (hδxdot_cont.const_smul ε))
            exact Continuous.sub h1 h2
      exact h_cont.aestronglyMeasurable
    have hF_int : IntervalIntegrable (L 0) volume t0 tf := integrable_at0
    -- Prove a.e. strong measurability of F' 0.
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc t0 tf)) := by
      have hk_val : k.val < n + m + 1 := by
        have : k.val < n := k.2
        omega
      let k' : Fin (n + m + 1) := ⟨k.val, hk_val⟩
      -- Prove continuity of F' 0.
      have h_cont : Continuous (F' 0) := by
        unfold F'
        simp [hδp_eq, hδu_eq]
        refine Continuous.add ?_ ?_
        · -- The deriv_g term.
          have h1 : Continuous (fun s => fderiv ℝ g (xut x u s)) :=
            g_fderiv_cont.comp (xut_continuous x u hx_cont hu_cont)
          have h2 : Continuous (fun s => (fun i => if i = k' then η s else 0)) := by
            refine continuous_pi fun i => ?_
            by_cases h : i = k'
            · subst h; simp; exact hη_cont
            · simp [h]; exact continuous_const
          exact Continuous.clm_apply h1 h2
        · -- The deriv_dot term.
          -- Prove continuity of the first sum.
          have h_sum1_cont : Continuous fun s =>
            ∑ i : Fin n, p s i * (fderiv ℝ f (xut x u s)) (fun i => if i = k' then η s else 0) i := by
            refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_
            refine Continuous.mul ?_ ?_
            · exact (continuous_apply i).comp hp_cont
            · have h1 : Continuous (fun s => fderiv ℝ f (xut x u s)) :=
                f_fderiv_cont.comp (xut_continuous x u hx_cont hu_cont)
              have h2 : Continuous (fun s => (fun i => if i = k' then η s else 0)) := by
                refine continuous_pi fun i => ?_
                by_cases h : i = k'
                · subst h
                  have : (fun s => (fun i => if i = k' then η s else 0) k') = η := by
                    ext s; simp
                  rw [this]
                  exact hη_cont
                · have : (fun s => (fun i => if i = k' then η s else 0) i) = fun _ => 0 := by
                    ext s; simp [h]
                  rw [this]
                  exact continuous_const
              have h3 : Continuous fun s => (fderiv ℝ f (xut x u s)) (fun i => if i = k' then η s else 0) :=
                Continuous.clm_apply h1 h2
              exact (continuous_apply i).comp h3
          -- Prove continuity of the second sum.
          have h_sum2_cont : Continuous fun s => ∑ i : Fin n, p s i * deriv δx s i := by
            refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_
            refine Continuous.mul ?_ ?_
            · exact (continuous_apply i).comp hp_cont
            · exact (continuous_apply i).comp hδxdot_cont
          -- The difference of continuous functions is continuous.
          exact Continuous.sub h_sum1_cont h_sum2_cont
      exact h_cont.aestronglyMeasurable

    have hδ_pos : (0 : ℝ) < 1 := by norm_num
    -- Domination: for almost every t and x ∈ s, ‖F' x t‖ ≤ M t.
    have h_bound : ∀ᵐ (t : ℝ) ∂volume, t ∈ Set.uIoc t0 tf → ∀ x ∈ Metric.ball (0 : ℝ) 1, ‖F' x t‖ ≤ M t := by
      filter_upwards with t ht
      intro x hx
      dsimp [M]
      have h_mem_Icc : t ∈ Set.Icc t0 tf := by
        rw [Set.uIoc_of_le (le_of_lt h_time)] at ht
        exact Set.Ioc_subset_Icc_self ht
      apply hC_bound x t h_mem_Icc hx
    -- Integrability of the dominating function M.
    have bound_integrable : IntervalIntegrable M volume t0 tf := M_int

    -- Prove differentiability of L(ε,t) with respect to ε, with derivative F'(ε,t).
    -- Express the derivative of the augmented objective J(ε) as an integral of the Hamiltonian gradient and variations, for the Euler–Lagrange-type equations.
    have h_diff : ∀ᵐ (t : ℝ) ∂volume, t ∈ Set.uIoc t0 tf → ∀ x_val ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun (ε : ℝ) => L ε t) (F' x_val t) x_val := by
      filter_upwards with t ht
      intro x_val hx_val
      unfold L F'
      -- Step 1: define the auxiliary function and derivative direction.
      have hk_val : k.val < n + m + 1 := by
        have : k.val < n := k.2
        omega
      let k' : Fin (n + m + 1) := ⟨k.val, hk_val⟩
      let v : Fin (n + m + 1) → ℝ := fun i => if i = k' then η t else 0
      -- Define the value at x_val.
      let z0 := xut (x + x_val • δx) (u + x_val • δu) t
      -- Step 2: prove the derivative of the xut term.
      have h_xut_deriv : HasDerivAt (fun ε => xut (x + ε • δx) (u + ε • δu) t) v x_val := by
        -- Use componentwise analysis.
        refine hasDerivAt_pi.mpr fun i => ?_
        unfold xut Three_fpasteFin funmap_Three
        by_cases h_eq : i = k'
        · -- When i = k', the derivative direction is η(t).
          dsimp [v]
          rw [if_pos h_eq]
          dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          split_ifs with h1 h2
          · -- Expand vector addition and scalar multiplication.
            rw [hδx_eq]
            dsimp
            apply HasDerivAt.const_add
            have h_val_eq : i.val = k.val := by rw [h_eq]
            have : (⟨i.val, h2⟩ : Fin n) = k := Fin.ext h_val_eq
            simp only [if_pos this, mul_one]
            change HasDerivAt (fun y => id y * η t) (η t) x_val
            simpa only [one_mul] using (hasDerivAt_id x_val).mul_const (η t)
          -- Branch 1.2: u block (contradiction).
          · have : i.val < n := by
              rw [h_eq]
              dsimp [k']
              exact k.isLt
            omega
          -- Branch 1.3: t block (contradiction).
          · have : i.val < n := by
              rw [h_eq]
              dsimp [k']
              exact k.isLt
            omega
        · -- When i ≠ k', the derivative direction is zero.
          dsimp [v]
          rw [if_neg h_eq]
          dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          split_ifs with h1 h2
          · -- Derivative of the affine perturbation in ε: δx.
            have h_ne : (⟨i.val, h2⟩ : Fin n) ≠ k := by
              intro contra
              apply h_eq
              rw [Fin.ext_iff] at contra ⊢
              dsimp [k']
              exact contra
            simp only [ Pi.smul_apply, hδx_eq]
            simp [h_ne]
            exact hasDerivAt_const _ _
          · -- The control variation is zero, so its derivative is also zero.
            simp only [hδu_eq]
            simp
            exact hasDerivAt_const _ _
          · -- The derivative of a constant function is zero.
            exact hasDerivAt_const _ _
      -- Step 3: prove the derivative of (p + ε • δp) t.
      have h_p_deriv : HasDerivAt (fun ε => (p + ε • δp) t) (δp t) x_val := by
        simp [Pi.add_apply, Pi.smul_apply]
        simpa using (hasDerivAt_id x_val).smul_const (δp t)
      -- Step 4: prove the derivative of deriv (x + ε • δx) t.
      have h_deriv_deriv : HasDerivAt (fun ε => deriv (x + ε • δx) t) (deriv δx t) x_val := by
        -- Use linearity of differentiation.
        have h_fun_eq : (fun ε => deriv (x + ε • δx) t) =
                        (fun ε => deriv x t + (ε : ℝ) • (deriv δx t : Fin n → ℝ)) := by
          ext ε
          have h_vec_deriv : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
            exact deriv_fun_add_const_smul x δx ε t (hx_diff t) (hδx_smooth t)
          rw [h_vec_deriv]
        rw [h_fun_eq]
        exact hasDerivAt_const_add_smul (deriv x t) (deriv δx t) x_val
      -- Step 5: apply the chain rule.
      -- Derivative of the g term.
      have h_g_deriv : HasDerivAt (fun ε => g (xut (x + ε • δx) (u + ε • δu) t))
        ((fderiv ℝ g z0) v) x_val := by
        let hg_diff_at := (hg_smooth.differentiable one_ne_zero).differentiableAt (x := z0)
        let hg_has := hg_diff_at.hasFDerivAt
        exact hg_has.comp_hasDerivAt x_val h_xut_deriv
      -- Derivative of the f term.
      have h_f_deriv : HasDerivAt (fun ε => f (xut (x + ε • δx) (u + ε • δu) t))
        ((fderiv ℝ f z0) v) x_val := by
        let hf_diff_at := (hf_smooth.differentiable one_ne_zero).differentiableAt (x := z0)
        let hf_has := hf_diff_at.hasFDerivAt
        exact hf_has.comp_hasDerivAt x_val h_xut_deriv
      -- Step 6: compute the derivative of the dot product using the product rule.
      let deriv_dot := δp t ⬝ᵥ (f z0 - deriv (x + x_val • δx) t) +
        (p t + x_val • δp t) ⬝ᵥ ((fderiv ℝ f z0) v - deriv δx t)
      have h_dot_deriv : HasDerivAt
        (fun ε => (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) deriv_dot x_val := by
        let term1 := fun (ε : ℝ) => (p + ε • δp) t
        let term2 := fun (ε : ℝ) => f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t
        let d_term1 := δp t
        let d_term2 := (fderiv ℝ f z0) v - deriv δx t
        have h_deriv1 : HasDerivAt term1 d_term1 x_val := h_p_deriv
        have h_deriv2 : HasDerivAt term2 d_term2 x_val :=
          HasDerivAt.sub h_f_deriv h_deriv_deriv
        -- Apply d/dε (a · b) = a' · b + a · b'.
        have h_dot_deriv : HasDerivAt
          (fun ε => term1 ε ⬝ᵥ term2 ε) (d_term1 ⬝ᵥ term2 x_val + term1 x_val ⬝ᵥ d_term2) x_val := by
          simp only [dotProduct]
          rw [← Finset.sum_add_distrib]
          apply hasDerivAt_finSum_apply
          intro i
          apply HasDerivAt.mul
          · let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
            change HasDerivAt (proj ∘ term1) (proj d_term1) x_val
            exact proj.hasFDerivAt.comp_hasDerivAt x_val h_deriv1
          · let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
            change HasDerivAt (proj ∘ term2) (proj d_term2) x_val
            exact proj.hasFDerivAt.comp_hasDerivAt x_val h_deriv2
        exact h_dot_deriv
      -- Step 7: combine the terms to obtain the full derivative.
      let deriv_total := (fderiv ℝ g z0) v + deriv_dot
      have h_total : HasDerivAt (fun ε => L ε t) deriv_total x_val :=
        HasDerivAt.add h_g_deriv h_dot_deriv
      -- Step 8: verify that the expression equals F' x_val t.
      simp_rw [show (p + x_val • δp) t = p t + x_val • δp t by rfl]
      exact h_total
    -- Apply dominated convergence.
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2
  -- Obtain deriv from HasDerivAt.
  have h_deriv_eq : deriv (fun ε : ℝ => ∫ t in t0..tf, L ε t) 0 = ∫ t in t0..tf, F' 0 t := by
    rw [has_deriv_at_zero.deriv]
  rw [h_deriv_eq]

  -- Show that the integral obtained by the chain rule equals the integral in Euler–Lagrange form.
  have h_F'_eq : ∀ t ∈ Set.Icc t0 tf,
    F' 0 t = grad_H_x' f g (x t) (u t) (p t) t k * η t - p t k * deriv η t := by
    intro t ht
    unfold F'
    simp [hδp_eq, hδu_eq]
    have hk_val_lt : k.val < n + m + 1 := by
      have hk_val_lt_n : k.val < n := k.2
      omega
    let k' : Fin (n + m + 1) := ⟨k.val, hk_val_lt⟩
    let e_k : Fin (n + m + 1) → ℝ := fun i => if i = k' then 1 else 0
    have h_dir : (fun i => if i = k' then η t else 0) = η t • e_k := by
      ext i
      simp [e_k, Pi.smul_apply, smul_eq_mul]
    rw [h_dir]
    have h_g_deriv : (fderiv ℝ g (xut x u t)) (η t • e_k) = η t • (fderiv ℝ g (xut x u t)) e_k :=
      (fderiv ℝ g (xut x u t)).map_smul (η t) e_k
    have h_f_deriv : (fderiv ℝ f (xut x u t)) (η t • e_k) = η t • (fderiv ℝ f (xut x u t)) e_k :=
      (fderiv ℝ f (xut x u t)).map_smul (η t) e_k
    rw [h_g_deriv, h_f_deriv]
    have h_deriv_δx : deriv δx t = (deriv η t) • (fun (j : Fin n) => if j = k then (1 : ℝ) else 0) := by
      rw [hδx_eq]
      let e_k : Fin n → ℝ := fun j => if j = k then 1 else 0
      rw [deriv_smul_const]
      exact (hη_smooth.differentiable one_ne_zero).differentiableAt
    simp_rw [dotProduct, Pi.smul_apply, h_deriv_δx, Pi.smul_apply, smul_eq_mul]
    have h_sum1 : ∑ i : Fin n, p t i * (η t * (fderiv ℝ f (xut x u t)) e_k i) =
        η t * ∑ i : Fin n, p t i * (fderiv ℝ f (xut x u t)) e_k i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h_sum2 : ∑ i : Fin n, p t i * (deriv η t * (if i = k then (1 : ℝ) else 0)) = deriv η t * p t k := by
      calc
        ∑ i : Fin n, p t i * (deriv η t * (if i = k then (1 : ℝ) else 0))
        = ∑ i : Fin n, deriv η t * (p t i * (if i = k then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        _ = deriv η t * ∑ i : Fin n, p t i * (if i = k then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
        _ = deriv η t * p t k := by
          simp [ Finset.mem_univ]
    rw [h_sum1, h_sum2]
    have h_left : η t * (fderiv ℝ g (xut x u t)) e_k + (η t * ∑ i : Fin n, p t i * (fderiv ℝ f (xut x u t)) e_k i - deriv η t * p t k) =
                  η t * ((fderiv ℝ g (xut x u t)) e_k + ∑ i : Fin n, p t i * (fderiv ℝ f (xut x u t)) e_k i) - deriv η t * p t k := by
      ring
    rw [h_left]
    -- Invoke the explicit gradient expression theorem.
    have h_grad_eq : grad_H_x' f g (x t) (u t) (p t) t k =
        (fderiv ℝ g (xut x u t)) e_k + ∑ i : Fin n, p t i * (fderiv ℝ f (xut x u t)) e_k i := by
      exact (grad_H_x'_component_eq n m t f g x u p hf_smooth hg_smooth k hk_val_lt)
    rw [h_grad_eq]
    ring
  calc
    ∫ t in t0..tf, F' 0 t
    _ = ∫ t in t0..tf, (grad_H_x' f g (x t) (u t) (p t) t k * η t - p t k * deriv η t) := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le h_t_le] at ht
      exact h_F'_eq t ht
    -- Split the integral.
    _ = (∫ t in t0..tf, grad_H_x' f g (x t) (u t) (p t) t k * η t) -
        (∫ t in t0..tf, p t k * deriv η t) := by
      rw [intervalIntegral.integral_sub]
      · -- Integrability of the first function.
        have h1 : IntervalIntegrable (fun t => grad_H_x' f g (x t) (u t) (p t) t k * η t) volume t0 tf := by
          have h_cont : Continuous (fun t => grad_H_x' f g (x t) (u t) (p t) t k * η t) := by
            have h_cont_grad : Continuous (fun t => grad_H_x' f g (x t) (u t) (p t) t k) := by
              exact grad_H_x'_component_continuous f g x u p hf_smooth hg_smooth hx_smooth hu_smooth hp_smooth k
            exact Continuous.mul h_cont_grad hη_cont
          exact h_cont.intervalIntegrable t0 tf
        exact h1
      · -- Integrability of the second function.
        have h2 : IntervalIntegrable (fun t => p t k * deriv η t) volume t0 tf := by
          have h_cont : Continuous (fun t => p t k * deriv η t) := by
            have h_cont_p : Continuous (fun t => p t k) := (continuous_apply k).comp hp_cont
            have h_cont_deriv_η : Continuous (deriv η) := hη_smooth.continuous_deriv (le_refl 1)
            exact Continuous.mul h_cont_p h_cont_deriv_η
          exact h_cont.intervalIntegrable t0 tf
        exact h2

    -- Apply integration by parts to replace the second term.
    _ = (∫ t in t0..tf, grad_H_x' f g (x t) (u t) (p t) t k * η t) -
        (- ∫ t in t0..tf, deriv (fun s => p s k) t * η t) := by
      congr 1
      have h_integral_by_parts : ∫ t in t0..tf, p t k * deriv η t = -∫ t in t0..tf, deriv (fun s => p s k) t * η t := by
        have h_sum_zero : ∫ t in t0..tf, (deriv (fun s => p s k) t * η t + p t k * deriv η t) = 0 := by
          -- Step 1: combine integrands using the product rule.
          have h_eq : ∀ t, deriv (fun s => p s k) t * η t + p t k * deriv η t = deriv (fun s => p s k * η s) t := by
            intro t
            have hp_smooth_pi : ∀ i, ContDiff ℝ 1 fun s => p s i := contDiff_pi.mp hp_smooth
            have hp_k_smooth : ContDiff ℝ 1 fun s => p s k := hp_smooth_pi k
            have hp_k_diff : DifferentiableAt ℝ (fun s => p s k) t := hp_k_smooth.differentiable one_ne_zero t
            have hη_diff : DifferentiableAt ℝ η t := hη_smooth.differentiable one_ne_zero t
            symm
            change deriv ((fun s => p s k) * η) t = _
            exact (hp_k_diff.hasDerivAt.mul hη_diff.hasDerivAt).deriv
          rw [intervalIntegral.integral_congr fun t _ => h_eq t]
          -- Step 2: apply the fundamental theorem of calculus.
          calc
            ∫ t in t0..tf, deriv (fun s => p s k * η s) t = (fun s => p s k * η s) tf - (fun s => p s k * η s) t0 := by
              -- Apply the fundamental theorem of calculus.
              refine intervalIntegral.integral_deriv_eq_sub ?_ ?_
              · -- Prove differentiability at every point in [t0, tf].
                intro s hs
                have hp_smooth_pi : ∀ i, ContDiff ℝ 1 fun s => p s i := contDiff_pi.mp hp_smooth
                have hp_k_smooth : ContDiff ℝ 1 fun s => p s k := hp_smooth_pi k
                have hp_k_diff : DifferentiableAt ℝ (fun s => p s k) s := hp_k_smooth.differentiable one_ne_zero s
                have hη_diff : DifferentiableAt ℝ η s := hη_smooth.differentiable one_ne_zero s
                exact hp_k_diff.mul hη_diff
              · -- Prove continuity of the derivative on [t0, tf].
                have hp_smooth_pi : ∀ i, ContDiff ℝ 1 fun s => p s i := contDiff_pi.mp hp_smooth
                have hp_k_smooth : ContDiff ℝ 1 fun s => p s k := hp_smooth_pi k
                have h_cont : Continuous (deriv (fun s => p s k * η s)) := by
                  exact (hp_k_smooth.mul hη_smooth).continuous_deriv (le_refl 1)
                exact h_cont.intervalIntegrable t0 tf
            _ = p tf k * η tf - p t0 k * η t0 := rfl
            _ = p tf k * 0 - p t0 k * 0 := by rw [hη_t0, hη_tf]
            _ = 0 := by ring
        have h_int1 : IntervalIntegrable (fun t => deriv (fun s => p s k) t * η t) volume t0 tf := by
          have h_cont1 : Continuous (fun t => deriv (fun s => p s k) t * η t) := by
            have h_cont_deriv : Continuous (deriv (fun s => p s k)) := ((contDiff_pi.mp hp_smooth) k).continuous_deriv (le_refl 1)
            exact Continuous.mul h_cont_deriv hη_cont
          exact h_cont1.intervalIntegrable t0 tf
        have h_int2 : IntervalIntegrable (fun t => p t k * deriv η t) volume t0 tf := by
          have h_cont2 : Continuous (fun t => p t k * deriv η t) := by
            have h_cont_pk : Continuous (fun t => p t k) := (continuous_apply k).comp hp_cont
            have h_cont_deriv_η : Continuous (deriv η) := hη_smooth.continuous_deriv (le_refl 1)
            exact Continuous.mul h_cont_pk h_cont_deriv_η
          exact h_cont2.intervalIntegrable t0 tf
        have h_sum_zero_split : (∫ t in t0..tf, deriv (fun s => p s k) t * η t) + (∫ t in t0..tf, p t k * deriv η t) = 0 := by
          calc
            (∫ t in t0..tf, deriv (fun s => p s k) t * η t) + (∫ t in t0..tf, p t k * deriv η t)
            = ∫ t in t0..tf, (deriv (fun s => p s k) t * η t + p t k * deriv η t) := by
              rw [intervalIntegral.integral_add h_int1 h_int2]
            _ = 0 := by rw [h_sum_zero]
        linarith [h_sum_zero_split]
      rw [h_integral_by_parts]
    _ = ∫ t in t0..tf, (grad_H_x' f g (x t) (u t) (p t) t k + deriv (fun s => p s k) t) * η t := by
      rw [sub_neg_eq_add]
      rw [← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro t _; ring
      · have h_cont : Continuous (fun t => grad_H_x' f g (x t) (u t) (p t) t k * η t) := by
          have h_cont_grad : Continuous (fun t => grad_H_x' f g (x t) (u t) (p t) t k) := by
            exact grad_H_x'_component_continuous f g x u p hf_smooth hg_smooth hx_smooth hu_smooth hp_smooth k
          exact Continuous.mul h_cont_grad hη_cont
        exact h_cont.intervalIntegrable t0 tf
      · have h_int : IntervalIntegrable (fun t => deriv (fun s => p s k) t * η t) volume t0 tf := by
          have h_cont : Continuous (fun t => deriv (fun s => p s k) t * η t) := by
            have hp_smooth_pi : ∀ i, ContDiff ℝ 1 fun s => p s i := contDiff_pi.mp hp_smooth
            have hp_k_smooth : ContDiff ℝ 1 fun s => p s k := hp_smooth_pi k
            have h_cont_deriv : Continuous (deriv (fun s => p s k)) := hp_k_smooth.continuous_deriv (le_refl 1)
            exact Continuous.mul h_cont_deriv hη_cont
          exact h_cont.intervalIntegrable t0 tf
        exact h_int

-- Continuity of the concatenated function xupt.
lemma xupt_continuous (n m : ℕ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
    (hx : Continuous x) (hu : Continuous u) (hp : Continuous p) :
    Continuous (fun t => xupt (x t) (u t) (p t) t) := by
  refine continuous_pi fun i => ?_
  simp only [xupt, Four_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
  rcases i with ⟨i, hi⟩
  have hi' : i < n + m + n + 1 := hi
  by_cases h1 : i < n
  · -- The first n components come from x.
    simp [h1]
    have h_lt1 : i < n + m := by omega
    have h_lt2 : i < n + m + n := by omega
    simp [h_lt1, h_lt2]
    rw [continuous_pi_iff] at hx
    exact hx ⟨i, h1⟩
  · by_cases h2 : i < n + m
    · -- The middle m components come from u.
      have h2' : i - n < m := by
        have : n ≤ i := Nat.le_of_not_lt h1
        omega
      simp [h1, h2]
      have : i - n < m := h2'
      have h_lt : i < n + m + n := by omega
      simp [h_lt]
      rw [continuous_pi_iff] at hu
      exact hu _
    · by_cases h3 : i < n + m + n
      · -- The next n components come from p.
        have h3' : i - (n + m) < n := by
          have : n + m ≤ i := Nat.le_of_not_lt h2
          omega
        simp [ h2, h3]
        have : i - (n + m) < n := h3'
        rw [continuous_pi_iff] at hp
        exact hp _
      · -- The final component comes from t.
        have h4 : i - (n + m + n) < 1 := by
          have : n + m + n ≤ i := Nat.le_of_not_lt h3
          omega
        simp [h3]
        exact continuous_id

-- Prove continuity in time of the Hamiltonian gradient with respect to control u.
theorem grad_H_u'_func_continuous (n m : ℕ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (k : Fin m) :
  Continuous (fun (vt : Fin (n + m + n + 1) → ℝ) =>
    grad_H_u' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k) := by
  -- Define the target function.
  let grad_func : (Fin (n + m + n + 1) → ℝ) → ℝ :=
    fun vt => grad_H_u' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k
  -- Step 1: define the extraction function and prove continuity.
  let extract : (Fin (n + m + n + 1) → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ :=
    fun vt => (get_state' vt, get_control' vt, get_costate' vt, get_time' vt)
  have h_extract_cont : Continuous extract := by
    exact extract_continuous n m
  -- Step 2: define grad_fn and establish its continuity.
  let grad_fn : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ :=
    fun (x, u, p, t) => grad_H_u' f g x u p t k
  have h_grad_fn_cont : Continuous grad_fn := by
    unfold grad_fn grad_H_u'
    -- Define the control Hamiltonian H.
    let H : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ :=
      fun (x, u, p, t) => control_hamiltonian_function' f g (xupt x u p t)
    -- Prove that H is C¹.
    have h_H_smooth : ContDiff ℝ 1 H := by
      exact control_hamiltonian_function'_contDiff n m f g hf_smooth hg_smooth
    -- Express grad_H_u' as a directional derivative.
    have h_grad_fn_eq : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ) (p : Fin n → ℝ) (t : ℝ),
        grad_H_u' f g x u p t k = (fderiv ℝ (fun (u' : Fin m → ℝ) => H (x, u', p, t)) u) (Pi.single k 1) := by
      intro x u p t
      unfold grad_H_u'
      let H_u : (Fin m → ℝ) → ℝ := fun u' => H (x, u', p, t)
      -- Use grad_in_Fn_dotProduct_eq_fderiv to relate gradient components to directional derivatives.
      have h_grad_eq : grad_in_Fn H_u u k = (fderiv ℝ H_u u) (Pi.single k 1) := by
        have h_dot_eq : ∀ (f : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ),
            fderiv ℝ f x v = dotProduct (grad_in_Fn f x) v :=
          grad_in_Fn_dotProduct_eq_fderiv m
        -- In particular, take v = Pi.single k 1.
        have h_specific : (fderiv ℝ H_u u) (Pi.single k 1) = dotProduct (grad_in_Fn H_u u) (Pi.single k 1) :=
          by rw [h_dot_eq H_u u (Pi.single k 1)]
        -- The dot product with this basis vector selects component k.
        have h_dot_single : dotProduct (grad_in_Fn H_u u) (Pi.single k 1) = grad_in_Fn H_u u k := by
          simp [dotProduct, Pi.single_apply]
        rw [h_specific, h_dot_single]
      exact h_grad_eq
    -- Define F mapping (x,u,p,t) to the Fréchet derivative of H with respect to u.
    let F : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ((Fin m → ℝ) →L[ℝ] ℝ) :=
      fun (x, u, p, t) => fderiv ℝ (fun (u' : Fin m → ℝ) => H (x, u', p, t)) u
    -- Prove continuity of F.
    have hF_cont : Continuous F := by
      -- Define H_tuple as H with repackaged arguments.
      let H_tuple : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → ℝ := H
      have h_H_tuple_C1 : ContDiff ℝ 1 H_tuple := h_H_smooth
      -- Since H is C¹, its Fréchet derivative is continuous.
      have h_fderiv_cont : Continuous (fderiv ℝ H_tuple) :=
        h_H_tuple_C1.continuous_fderiv one_ne_zero
      -- Define the embedding of u into the full tuple (x,u,p,t).
      let iota : (Fin m → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) :=
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ((Fin n → ℝ) × ℝ))
      -- Define the composite map yielding the partial derivative in u from the total derivative.
      let post_comp_iota : (((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (Fin m → ℝ) ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) ℝ).flip iota
      have h_eq : F = post_comp_iota ∘ (fderiv ℝ H_tuple) := by
        ext xup v
        simp [F, H_tuple, post_comp_iota, iota]
        -- Apply the chain rule: fderiv (fun u => H_tuple (x, u, p, t)) u = fderiv H_tuple (x, u, p, t) ∘ iota (schematically).
        let g : (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ :=
          fun u' => (xup.1, u', xup.2.2.1, xup.2.2.2)
        have h_g_deriv : HasFDerivAt g iota xup.2.1 := by
          let C := (xup.1, (0 : Fin m → ℝ), xup.2.2.1, xup.2.2.2)
          have h_affine : ∀ u', g u' = iota u' + C := by
            intro u'
            dsimp [g, iota, C]
            simp only [add_zero, zero_add]
          rw [show g = (fun u' => iota u' + C) from funext h_affine]
          change HasFDerivAt (⇑iota + fun _ => C) iota xup.2.1
          simpa only [add_zero] using
            HasFDerivAt.add iota.hasFDerivAt (hasFDerivAt_const (x := xup.2.1) C)
        have h_H_diff : DifferentiableAt ℝ H_tuple (g xup.2.1) :=
          (h_H_smooth.differentiable one_ne_zero).differentiableAt
        change (fderiv ℝ (H_tuple ∘ g) xup.2.1) v = _
        rw [fderiv_comp _ h_H_diff h_g_deriv.differentiableAt]
        rw [h_g_deriv.fderiv]
        simp only [ContinuousLinearMap.comp_apply, iota]
        simp only [ ContinuousLinearMap.inr_apply,
                   ContinuousLinearMap.inl_apply]
        rfl
      rw [h_eq]
      exact post_comp_iota.continuous.comp h_fderiv_cont
    -- Define evaluation at Pi.single k 1.
    let e_k : Fin m → ℝ := Pi.single k 1
    let eval_fn : ((Fin m → ℝ) →L[ℝ] ℝ) → ℝ := fun L => L e_k
    have h_eval_cont : Continuous eval_fn := continuous_eval_const e_k
    -- Compose to obtain grad_fn.
    have h_target_eq : (fun (x, u, p, t) => grad_H_u' f g x u p t k) =
                       eval_fn ∘ F := by
      ext ⟨x, u, p, t⟩
      simp [eval_fn, F, h_grad_fn_eq x u p t]
      dsimp [e_k]
    change Continuous grad_fn
    have h_grad_fn_eq_comp : grad_fn = eval_fn ∘ F := by
      ext x
      rcases x with ⟨x, u, p, t⟩
      simp only [Function.comp_apply]
      dsimp [grad_fn, F, eval_fn]
      rw [h_grad_fn_eq x u p t]
    rw [h_grad_fn_eq_comp]
    exact h_eval_cont.comp hF_cont
  -- Step 3: compose the extraction and gradient functions.
  change Continuous grad_func
  have h_grad_func_eq : grad_func = grad_fn ∘ extract := by
    ext vt
    simp [grad_func, grad_fn, extract]
  rw [h_grad_func_eq]
  exact h_grad_fn_cont.comp h_extract_cont

theorem grad_H_u'_component_continuous (n m : ℕ)
    (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
    (hx_cont : Continuous x) (hu_cont : Continuous u) (hp_cont : Continuous p)
    (k : Fin m) :
    Continuous (fun s => grad_H_u' f g (x s) (u s) (p s) s k) := by
  -- Show that xupt (x s) (u s) (p s) s is continuous in s.
  have h_vec_cont : Continuous (fun s : ℝ => xupt (x s) (u s) (p s) s) :=
    xupt_continuous n m x u p hx_cont hu_cont hp_cont
  -- Prove continuity of the gradient operator G.
  let G : (Fin (n + m + n + 1) → ℝ) → ℝ :=
    fun vt => grad_H_u' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k
  have hG_cont : Continuous G := by
    -- Apply grad_H_u'_func_continuous.
    exact grad_H_u'_func_continuous n m f g hf_smooth hg_smooth k
  -- Show that the target function is the composition of G and xupt.
  have h_eq : (fun s : ℝ => grad_H_u' f g (x s) (u s) (p s) s k) = G ∘ (fun s => xupt (x s) (u s) (p s) s) := by
    ext s
    unfold G
    simp [get_state', get_control', get_costate', get_time', xupt]
    simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
          Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
  rw [h_eq]
  exact hG_cont.comp h_vec_cont

theorem grad_H_u'_component_continuous_on (m n : ℕ) (t0 tf : ℝ)
    (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
    (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
    (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u) (hp_smooth : ContDiff ℝ 1 p)
    (k : Fin m) :
    ContinuousOn (fun s => grad_H_u' f g (x s) (u s) (p s) s k) (Set.Icc t0 tf) := by
  -- Obtain continuity from C¹ regularity.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  have h_cont : Continuous (fun s => grad_H_u' f g (x s) (u s) (p s) s k) :=
    grad_H_u'_component_continuous n m f g hf_smooth hg_smooth x u p hx_cont hu_cont hp_cont k
  -- Continuous functions are continuous on any subset.
  exact h_cont.continuousOn

theorem grad_H_u'_component_eq (n m : ℕ) (t : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (k : Fin m) (hk_val_lt : ↑k < m) :
  grad_H_u' f g (x t) (u t) (p t) t k =
    (fderiv ℝ g (xut x u t)) (Fnm_e_um_basis k) +
    ∑ i, (p t i) * (fderiv ℝ f (xut x u t)) (Fnm_e_um_basis k) i := by
  -- Introduce shorthand notation.
  set A := xut x u t
  set e_k : Fin (n + m + 1) → ℝ := Fnm_e_um_basis k
  set x_t := x t
  set u_t := u t
  set p_t := p t
  set v_k : Fin m → ℝ := fun j => if j = k then 1 else 0
  -- Define the partial Hamiltonian H_u as a function of the control.
  let H_u : (Fin m → ℝ) → ℝ := fun u' =>
    let v := Three_pasteFin x_t u' (fun _ => t)
    g v + dotProduct p_t (f v)
  -- Step 1: prove differentiability of H_u at u_t.
  have h_diff_H_u : DifferentiableAt ℝ H_u u_t := by
    unfold H_u
    let T : (Fin m → ℝ) → (Fin (n + m + 1) → ℝ) := fun u' => Three_pasteFin x_t u' (fun _ => t)
    have hT_diff : Differentiable ℝ T := by
      rw [differentiable_pi]
      intro i
      dsimp [T, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
      by_cases h : i.val < n + m
      · by_cases h' : i.val < n
        · -- State component: constant function.
          simp [h, h']
        · -- Control component: u' ↦ u' ⟨i.val - n, _⟩.
          simp [h, h']
          have hj : ↑i - n < m := by omega
          let L : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨↑i - n, hj⟩
          exact L.differentiable
      · -- Time component: constant.
        simp [h]
    have h1 : DifferentiableAt ℝ (g ∘ T) u_t :=
      (hg_smooth.differentiable one_ne_zero (T u_t)).comp u_t hT_diff.differentiableAt
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    { toFun := fun w => dotProduct p_t w
      map_add' := fun x y => by simp [dotProduct, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x => by simp [dotProduct, Finset.mul_sum, mul_left_comm]
      cont := by
        refine continuous_finsetSum _ fun i _ => ?_
        exact continuous_const.mul (continuous_apply i) }
    have hL_diff : DifferentiableAt ℝ L (f (T u_t)) := L.differentiableAt
    have hf_comp : DifferentiableAt ℝ (f ∘ T) u_t :=
      (hf_smooth.differentiable one_ne_zero (T u_t)).comp u_t hT_diff.differentiableAt
    have h2 : DifferentiableAt ℝ (fun u' => L (f (T u'))) u_t :=
      DifferentiableAt.comp u_t hL_diff hf_comp
    have h_eq : (fun u' => L (f (T u'))) = (fun u' => dotProduct p_t (f (T u'))) := by
      ext; simp [L]
    rw [h_eq] at h2
    exact DifferentiableAt.add h1 h2
  -- Step 2: identify the directional derivative with the gradient component.
  have h_dir_deriv : deriv (fun h : ℝ => H_u (u_t + h • v_k)) (0 : ℝ) = (grad_in_Fn H_u u_t) k := by
    -- Relationship between gradient and directional derivative.
    have h_key : fderiv ℝ H_u u_t v_k = dotProduct (grad_in_Fn H_u u_t) v_k :=
      grad_in_Fn_dotProduct_eq_fderiv m H_u u_t v_k
    calc
      deriv (fun h => H_u (u_t + h • v_k)) (0 : ℝ) = fderiv ℝ H_u u_t v_k := by
        have h_hasFDeriv : HasFDerivAt H_u (fderiv ℝ H_u u_t) u_t :=
          h_diff_H_u.hasFDerivAt
        let φ : ℝ → Fin m → ℝ := fun h => u_t + h • v_k
        have h_φ_deriv : HasDerivAt φ v_k (0 : ℝ) := by
          exact hasDerivAt_const_add_smul u_t v_k 0
        have h_comp : HasDerivAt (H_u ∘ φ) ((fderiv ℝ H_u u_t) v_k) (0 : ℝ) := by
          have h_fd := h_hasFDeriv
          -- Apply the chain rule comp_hasDerivAt.
          have h_φ0 : φ 0 = u_t := by simp [φ]
          have h_fd' : HasFDerivAt H_u (fderiv ℝ H_u u_t) (φ 0) := by
            rw [h_φ0]; exact h_fd
          exact h_fd'.comp_hasDerivAt 0 h_φ_deriv
        exact h_comp.deriv
      _ = dotProduct (grad_in_Fn H_u u_t) v_k := h_key
      _ = (grad_in_Fn H_u u_t) k := by
        simp only [v_k, dotProduct]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ h_ne; simp [h_ne]
        · simp
  -- Step 3: compute the directional derivative explicitly.
  have h_calc_deriv : deriv (fun h => H_u (u_t + h • v_k)) (0 : ℝ) =
      (fderiv ℝ g A) e_k + ∑ i, p_t i * (fderiv ℝ f A) e_k i := by
    -- Define ψ: ℝ → Fin (n+m+1) → ℝ by ψ(h) = Three_pasteFin x_t (u_t + h v_k) t.
    let ψ : ℝ → Fin (n + m + 1) → ℝ := fun h =>
        Three_pasteFin x_t (u_t + h • v_k) (fun _ => t)
    -- Key identity: ψ(h) = A + h • e_k.
    have hψ_eq : ψ = fun h => A + h • e_k := by
      ext h i
      dsimp [ψ, A, xut, Three_fpasteFin, funmap_Three, Three_pasteFin,
             Three_pasteFin_fstsnd_trd, pasteFin, e_k, v_k, Fnm_e_um_basis] at *
      split_ifs with h1 h2
      · simp only [Fin.ext_iff] at *
        omega
      · simp [x_t, mul_zero, add_zero]
      · simp [u_t]
      · simp only [Fin.ext_iff] at *
        omega
      · simp only [Fin.ext_iff] at *
        omega
      · simp [u_t, mul_zero, add_zero]
      · simp only [Fin.ext_iff] at *
        omega
      · rw [mul_zero, add_zero]
    -- Derivative of ψ at 0.
    have hψ_deriv : HasDerivAt ψ e_k 0 := by
      rw [hψ_eq]
      apply hasDerivAt_pi.mpr
      intro i
      by_cases hi : i = ⟨n + k.val, by omega⟩
      · simp [hi, e_k, Fnm_e_um_basis]
        have h_idx : n + k.val < n + m + 1 := by linarith [hk_val_lt]
        let idx : Fin (n + m + 1) := ⟨n + k.val, h_idx⟩
        have h_deriv : HasDerivAt (fun x => A idx + x) 1 0 := by
          have h_eq : (fun x => A idx + x) = (fun x => x + A idx) := by
            ext; simp [add_comm]
          rw [h_eq]
          exact (hasDerivAt_id 0).add_const (A idx)
        exact h_deriv
      · simp [hi, e_k, Fnm_e_um_basis]; exact hasDerivAt_const _ _
    -- Derivative of g ∘ ψ.
    have h_g_comp : HasDerivAt (g ∘ ψ) ((fderiv ℝ g A) e_k) 0 := by
      have h_g_diff : HasFDerivAt g (fderiv ℝ g A) A :=
        (hg_smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h_psi_0 : ψ 0 = A := by rw [hψ_eq]; simp
      rw [← h_psi_0] at h_g_diff
      have h_fderiv_eq : fderiv ℝ g (ψ 0) = fderiv ℝ g A := by rw [h_psi_0]
      have h_g_diff' : HasFDerivAt g (fderiv ℝ g A) (ψ 0) :=
        h_g_diff.congr_fderiv h_fderiv_eq
      -- Apply the chain rule.
      exact h_g_diff'.comp_hasDerivAt 0 hψ_deriv
    -- Derivative of f ∘ ψ.
    have h_f_comp : HasDerivAt (f ∘ ψ) ((fderiv ℝ f A) e_k) 0 := by
      have h_f_diff : HasFDerivAt f (fderiv ℝ f A) A :=
        (hf_smooth.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have h_psi_0 : ψ 0 = A := by rw [hψ_eq]; simp
      rw [← h_psi_0] at h_f_diff
      have h_f_diff' : HasFDerivAt f (fderiv ℝ f A) (ψ 0) := by
        rw [h_psi_0] at h_f_diff
        rw [h_psi_0]
        exact h_f_diff
      -- Apply the chain rule.
      exact h_f_diff'.comp_hasDerivAt 0 hψ_deriv
    -- Derivative of the dot-product term.
    have h_dot_comp : HasDerivAt (fun h => dotProduct p_t ((f ∘ ψ) h))
        (dotProduct p_t ((fderiv ℝ f A) e_k)) 0 := by
      let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      { toFun := fun w => dotProduct p_t w
        map_add' := by simp [dotProduct, Finset.sum_add_distrib, mul_add]
        map_smul' := by simp [dotProduct, Finset.mul_sum, mul_left_comm]
        cont := by
          refine continuous_finsetSum _ fun i _ => ?_
          exact continuous_const.mul (continuous_apply i) }
      have hL_diff : HasFDerivAt L L ((f ∘ ψ) 0) := L.hasFDerivAt
      exact hL_diff.comp_hasDerivAt 0 h_f_comp
    -- Sum of the terms.
    have h_total : HasDerivAt (fun h => H_u (u_t + h • v_k)) ((fderiv ℝ g A) e_k + dotProduct p_t ((fderiv ℝ f A) e_k)) (0 : ℝ) := by
      dsimp [H_u]; exact HasDerivAt.add h_g_comp h_dot_comp
    rw [h_total.deriv]
    simp [dotProduct]
  -- Step 4: connect the two expressions.
  have h_grad_eq : grad_H_u' f g x_t u_t p_t t = grad_in_Fn H_u u_t := by
    unfold grad_H_u'
    let H_std := fun u' => control_hamiltonian_function' f g (xupt x_t u' p_t t)
    have h_eq : H_std = H_u := by
      ext u'
      dsimp [H_std, control_hamiltonian_function', xupt]
      simp [get_state', get_control', get_costate', get_time']
      simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
            Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
      rfl
    rw [←h_eq]
  rw [h_grad_eq]
  rw [←h_dir_deriv, h_calc_deriv]



theorem grad_H_u'_deriv_integral_swap (t0 tf : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u) (hp_smooth : ContDiff ℝ 1 p)
  (hδx_smooth : ∀ t, DifferentiableAt ℝ δx t)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (h_time : t0 < tf)
  (k : Fin m) (ψ : ℝ → ℝ) (hψ_smooth : ContDiff ℝ 1 ψ)
  (hδx_eq : δx = fun _ => 0)
  (hδu_eq : δu = fun s => ψ s • (fun j => if j = k then (1 : ℝ) else 0))
  (hδp_eq : δp = fun _ => 0) :
  deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
  ∫ s in t0..tf, (grad_H_u' f g (x s) (u s) (p s) s k) * ψ s := by
  unfold Fnm_J_aug_fun
  -- Define the integrand L(ε, s).
  set L : ℝ → ℝ → ℝ := fun ε s =>
    g (xut (x + ε • δx) (u + ε • δu) s) +
    dotProduct ((p + ε • δp) s) (f (xut (x + ε • δx) (u + ε • δu) s) - deriv (x + ε • δx) s)
  -- Define the derivative function F'(ε, s).
  set F' : ℝ → ℝ → ℝ := fun ε s =>
    let x_t := x s
    let u_t := u s
    let p_t := p s
    let δx_t := δx s
    let δu_t := δu s
    let δp_t := δp s
    -- Compute the expression for ∂L/∂ε(ε, s).
    let deriv_g := (fderiv ℝ g (xut (x + ε • δx) (u + ε • δu) s))
      (fun i => if i = ⟨n + k.val, by omega⟩ then ψ s else 0)  -- Basis vector of the u block.
    let deriv_dot :=
      dotProduct (δp_t) (f (xut (x + ε • δx) (u + ε • δu) s) - deriv (x + ε • δx) s) +
      dotProduct ((p + ε • δp) s)
        ((fderiv ℝ f (xut (x + ε • δx) (u + ε • δu) s))
          (fun i => if i = ⟨n + k.val, by omega⟩ then ψ s else 0) - deriv δx s)
    deriv_g + deriv_dot
  -- Verify continuity conditions.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hδx_cont : Continuous δx := by
    rw [hδx_eq]
    exact continuous_const
  have hδu_cont : Continuous δu := by
    rw [hδu_eq]
    exact Continuous.smul hψ_cont continuous_const
  have hδp_cont : Continuous δp := by
    rw [hδp_eq]
    exact continuous_const
  -- Prove continuity of the derivative.
  have hxdot_cont : Continuous (deriv x) :=
    hx_smooth.continuous_deriv (le_refl 1)
  have hudot_cont : Continuous (deriv u) :=
    hu_smooth.continuous_deriv (le_refl 1)
  have hpdot_cont : Continuous (deriv p) :=
    hp_smooth.continuous_deriv (le_refl 1)
  have hδxdot_cont : Continuous (deriv δx) := by
    rw [hδx_eq]
    have : deriv (fun _ : ℝ => (0 : Fin n → ℝ)) = fun _ => (0 : Fin n → ℝ) := by
      ext x i; simp [deriv_const]
    rw [this]
    exact continuous_const
  have hψdot_cont : Continuous (deriv ψ) :=
    hψ_smooth.continuous_deriv (le_refl 1)
  -- Continuity of g and f.
  have g_cont : Continuous g := hg_smooth.continuous
  have f_cont : Continuous f := hf_smooth.continuous
  -- Continuity of the Fréchet derivative of g.
  have g_fderiv_cont : Continuous (fderiv ℝ g) := by
    exact hg_smooth.continuous_fderiv one_ne_zero
  -- Continuity of the Fréchet derivative of f.
  have f_fderiv_cont : Continuous (fderiv ℝ f) := by
    exact hf_smooth.continuous_fderiv one_ne_zero
  -- g is differentiable everywhere.
  have g_diff : ∀ z, DifferentiableAt ℝ g z := by
    intro z
    exact hg_smooth.differentiable one_ne_zero z
  -- f is differentiable everywhere.
  have f_diff : ∀ z, DifferentiableAt ℝ f z := by
    intro z
    exact hf_smooth.differentiable one_ne_zero z
  have hx_diff : ∀ t, DifferentiableAt ℝ x t := by
    intro t
    exact hx_smooth.differentiable (by norm_num) t

  -- Verify the time-interval conditions.
  have h_t_le : t0 ≤ tf := by linarith
  -- Show that L 0 is continuous.
  have h_cont_L0 : Continuous (L 0) := by
    unfold L
    -- Prove continuity of s ↦ g(...) + dotProduct(...).
    refine Continuous.add ?_ ?_
    · -- Continuity of the g term.
      have : Continuous (fun s : ℝ => xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) := by
        simp [hδx_eq, hδu_eq]
        exact continuousOn_univ.mp
          (xut_continuous_on hx_cont.continuousOn hu_cont.continuousOn)
      exact g_cont.comp this
    · -- Continuity of the dotProduct term.
      have h_cont1 : Continuous (fun s : ℝ => (p + (0 : ℝ) • δp) s) := by
        simp [hδp_eq]
        exact hp_cont
      have h_cont2 : Continuous (fun s : ℝ => f (xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) - deriv (x + (0 : ℝ) • δx) s) := by
        refine Continuous.sub ?_ ?_
        · -- Continuity of the f term.
          have : Continuous (fun s : ℝ => xut (x + (0 : ℝ) • δx) (u + (0 : ℝ) • δu) s) := by
            simp [hδx_eq, hδu_eq]
            exact continuousOn_univ.mp
              (xut_continuous_on hx_cont.continuousOn hu_cont.continuousOn)
          exact f_cont.comp this
        · -- Continuity of the deriv term.
          simp [hδx_eq]
          exact hxdot_cont
      simp only [dotProduct]
      apply continuous_finsetSum
      intro i _
      apply Continuous.mul
      · exact (continuous_apply i).comp h_cont1
      · exact (continuous_apply i).comp h_cont2
  -- Prove integrability of L(ε, ·) at ε=0.
  have integrable_at0 : IntervalIntegrable (L 0) volume t0 tf :=
    h_cont_L0.intervalIntegrable t0 tf

  -- Establish boundedness of F' on the compact set.
  -- Use the C¹ assumptions and compact interval to obtain a constant bound C.
  obtain ⟨C, hC_pos, hC_bound⟩ : ∃ (C : ℝ) (hC : 0 ≤ C), ∀ (ε : ℝ) (s : ℝ),
      s ∈ Set.Icc t0 tf → ε ∈ Metric.ball (0 : ℝ) 1 → ‖F' ε s‖ ≤ C := by
    -- Use continuity of F' on the compact parameter-time domain to obtain a bound.
    have h_compact : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf) := by
      exact (isCompact_closedBall (0 : ℝ) 1).prod (isCompact_Icc : IsCompact (Set.Icc t0 tf))
    have h_cont : Continuous (fun (p : ℝ × ℝ) => F' p.1 p.2) := by
      unfold F'
      -- Continuity of the Fréchet derivative of g.
      have hg_fderiv_cont : Continuous (fderiv ℝ g) := by
          exact hg_smooth.continuous_fderiv one_ne_zero
      -- Continuity of the xut term.
      have h_xut_cont : Continuous fun (p : ℝ × ℝ) => xut (x + p.1 • δx) (u + p.1 • δu) p.2 := by
        refine continuous_pi fun i => ?_
        unfold xut Three_fpasteFin funmap_Three
        show Continuous fun (a : ℝ × ℝ) => Three_pasteFin ((x + a.1 • δx) a.2) ((u + a.1 • δu) a.2) (fun _ => a.2) i
        unfold Three_pasteFin Three_pasteFin_fstsnd_trd
        by_cases h : i.val < n + m
        · -- If i.val < n + m.
          unfold pasteFin
          by_cases h' : i.val < n
          · -- If i lies in the x block, show continuity of the perturbed path component.
            simp [h, h']
            apply Continuous.add
            · exact (continuous_apply _).comp (hx_cont.comp continuous_snd)
            · apply Continuous.mul
              · exact continuous_fst
              · exact (continuous_apply _).comp (hδx_cont.comp continuous_snd)
          · -- If i lies in the u block (within n+m), the perturbed path component is continuous.
            simp [h, h']
            apply Continuous.add
            · exact (continuous_apply _).comp (hu_cont.comp continuous_snd)
            · apply Continuous.mul
              · exact continuous_fst
              · exact (continuous_apply _).comp (hδu_cont.comp continuous_snd)
        · -- If i.val ≥ n + m, return the time component a.2.
          have : i.val = n + m := by omega
          have : i = ⟨n + m, by omega⟩ := by
            apply Fin.ext
            exact this
          rw [this]
          simp
          exact continuous_snd
      -- Continuity of the basis-vector term.
      have h_L_cont : Continuous (fun (p : ℝ × ℝ) => fderiv ℝ g (xut (x + p.1 • δx) (u + p.1 • δu) p.2)) :=
        Continuous.comp hg_fderiv_cont h_xut_cont
      --let dir_vec := fun p : ℝ × ℝ => (fun i : Fin m => if i = ⟨k.val, by omega⟩ then ψ p.2 else 0)
      --let full_dir_vec := fun (pair : ℝ × ℝ) (i : Fin (n + m + 1)) => if i = ⟨n + k.val, by omega⟩ then ψ pair.2 else 0
      let full_dir_vec : ℝ × ℝ → (Fin (n + m + 1) → ℝ) :=
        fun (pair : ℝ × ℝ) (i : Fin (n + m + 1)) => if i = ⟨n + k.val, by omega⟩ then ψ pair.2 else 0
      have h_vec_cont : Continuous full_dir_vec := by
        rw [continuous_pi_iff]
        intro i
        by_cases h : i = ⟨n + k.val, by omega⟩
        · simp [h, full_dir_vec]
          exact hψ_cont.comp continuous_snd
        · simp [full_dir_vec, h]
          exact continuous_const
      -- Decompose into combinations of continuous functions.
      have h_cont1 : Continuous fun (pair : ℝ × ℝ) =>
          (fderiv ℝ g (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) (full_dir_vec pair) := by
        exact Continuous.clm_apply h_L_cont h_vec_cont
      have h_cont2 : Continuous fun (pair : ℝ × ℝ) =>
          dotProduct (δp pair.2) (f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2) := by
        simp [hδp_eq]
        exact continuous_const
      have h_cont3 : Continuous fun (pair : ℝ × ℝ) =>
          dotProduct ((p + pair.1 • δp) pair.2)
            ((fderiv ℝ f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2))
             (full_dir_vec pair) - deriv δx pair.2) := by
        -- Since δp is identically zero, p + p.1 • δp = p.
        simp [hδp_eq]
        have hf_fderiv_cont : Continuous (fderiv ℝ f) := by
          exact hf_smooth.continuous_fderiv one_ne_zero
        have h_fderiv_f_comp : Continuous (fun (p : ℝ × ℝ) =>
          fderiv ℝ f (xut (x + p.1 • δx) (u + p.1 • δu) p.2)) :=
          hf_fderiv_cont.comp h_xut_cont
        have h_deriv_δx_cont : Continuous fun (p : ℝ × ℝ) => deriv δx p.2 :=
          hδxdot_cont.comp continuous_snd
        have h_f_part : Continuous fun (pair : ℝ × ℝ) =>
          (fderiv ℝ f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) (full_dir_vec pair) :=
          Continuous.clm_apply h_fderiv_f_comp h_vec_cont
        have h_sub_part : Continuous fun (pair : ℝ × ℝ) =>
          (fderiv ℝ f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) (full_dir_vec pair) - deriv δx pair.2 :=
          Continuous.sub h_f_part h_deriv_δx_cont
        apply Continuous.sub
        · -- Show continuity of the first term p · Df[...].
          simp only [dotProduct]
          apply continuous_finsetSum
          intro i _
          apply Continuous.mul
          · exact (continuous_apply i).comp (hp_cont.comp continuous_snd)
          · exact (continuous_apply i).comp h_f_part
        · -- Show continuity of the second term p · deriv δx.
          simp only [dotProduct]
          apply continuous_finsetSum
          intro i _
          apply Continuous.mul
          · exact (continuous_apply i).comp (hp_cont.comp continuous_snd)
          · exact (continuous_apply i).comp h_deriv_δx_cont
      exact Continuous.add h_cont1 (Continuous.add h_cont2 h_cont3)
    -- Prove nonemptiness of the compact set.
    have h_nonempty : (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf).Nonempty := by
      refine ⟨(0, t0), ?_⟩
      constructor
      · simp [Metric.mem_closedBall, zero_le_one]
      · dsimp
        constructor
        · exact le_rfl
        · exact h_t_le
    have h_bounded : ∃ C, ∀ p ∈ Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf, ‖F' p.1 p.2‖ ≤ C := by
      have h_cont_g : ContinuousOn (fun (p : ℝ × ℝ) => ‖F' p.1 p.2‖)
        (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.Icc t0 tf) := by
        exact (Continuous.norm h_cont).continuousOn
      -- A continuous real-valued function attains a maximum on a nonempty compact set.
      obtain ⟨p_max, hp_max, h_max⟩ := h_compact.exists_isMaxOn h_nonempty h_cont_g
      refine ⟨‖F' p_max.1 p_max.2‖, fun p hp => h_max hp⟩
    rcases h_bounded with ⟨C, hC_bound'⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro ε s hs hε
    have h_mem : (ε, s) ∈ Metric.closedBall 0 1 ×ˢ Set.Icc t0 tf := by
      constructor
      · apply Metric.ball_subset_closedBall
        exact hε
      · exact hs
    specialize hC_bound' (ε, s) h_mem
    linarith [le_max_left C 0]

  -- Apply dominated convergence.
  -- Construct the dominating function M.
  let M : ℝ → ℝ := fun _ => C
  -- Prove integrability of M.
  have M_int : IntervalIntegrable M volume t0 tf := by simp [M]
  -- Establish the Leibniz integral rule at ε=0.
  have has_deriv_at_zero : HasDerivAt (fun ε => ∫ t in t0..tf, L ε t)
      (∫ t in t0..tf, F' 0 t) 0 := by
    -- Define s as the open ball centered at 0 with radius 1.
    let s : Set ℝ := Metric.ball (0 : ℝ) 1
    -- Prove that s is a neighborhood of 0.
    have hs : s ∈ nhds (0 : ℝ) := by
      exact Metric.ball_mem_nhds 0 (by norm_num)
    -- For ε near 0, show that L ε is a.e. strongly measurable.
    have hF_meas : ∀ᶠ (x : ℝ) in nhds 0,
      MeasureTheory.AEStronglyMeasurable (L x) (volume.restrict (Set.uIoc t0 tf)) := by
      have h_mem : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
      filter_upwards [h_mem] with ε hε
      -- First show continuity of x + ε • δx and u + ε • δu.
      have hx_cont_eps : Continuous (x + ε • δx) := by
        exact hx_cont.add (hδx_cont.const_smul ε)
      have hu_cont_eps : Continuous (u + ε • δu) := by
        exact hu_cont.add (hδu_cont.const_smul ε)
      -- Show continuity of L ε, hence strong measurability.
      have h_cont : Continuous (L ε) := by
        unfold L
        refine Continuous.add ?_ ?_
        · -- g (xut (x + ε • δx) (u + ε • δu) s) is continuous.
          refine g_cont.comp ?_
          exact xut_continuous (x + ε • δx) (u + ε • δu) hx_cont_eps hu_cont_eps
        · -- Continuity of the dot-product term.
          simp_rw [dotProduct]
          refine continuous_finsetSum _ fun i _ => ?_
          refine Continuous.mul ?_ ?_
          · -- (p + ε • δp) s is continuous.
            exact (continuous_apply i).comp (hp_cont.add (hδp_cont.const_smul ε))
          · -- (f (xut ...) - deriv (x + ε • δx) s) is continuous.
            have h1 : Continuous fun t => f (xut (x + ε • δx) (u + ε • δu) t) i :=
              (continuous_apply i).comp (f_cont.comp (xut_continuous (x + ε • δx) (u + ε • δu) hx_cont_eps hu_cont_eps))
            have h2 : Continuous fun t => deriv (x + ε • δx) t i := by
              have h_deriv_eq : deriv (x + ε • δx) = deriv x + ε • deriv δx := by
                funext t
                exact deriv_fun_add_const_smul x δx ε t (hx_diff t) (hδx_smooth t)
              rw [h_deriv_eq]
              exact (continuous_apply i).comp (hxdot_cont.add (hδxdot_cont.const_smul ε))
            exact Continuous.sub h1 h2
      exact h_cont.aestronglyMeasurable
    have hF_int : IntervalIntegrable (L 0) volume t0 tf := integrable_at0
    -- Prove a.e. strong measurability of F' 0.
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc t0 tf)) := by
      have hk_val : n + k.val < n + m + 1 := by
        have : k.val < m := k.2
        omega
      let k' : Fin (n + m + 1) := ⟨n + k.val, hk_val⟩
      -- Prove continuity of F' 0.
      have h_cont : Continuous (F' 0) := by
        unfold F'
        simp [hδp_eq, hδu_eq]
        refine Continuous.add ?_ ?_
        · -- The deriv_g term.
          have h1 : Continuous (fun s => fderiv ℝ g (xut x u s)) :=
            g_fderiv_cont.comp (xut_continuous x u hx_cont hu_cont)
          have h2 : Continuous (fun s => (fun i => if i = k' then ψ s else 0)) := by
            refine continuous_pi fun i => ?_
            by_cases h : i = k'
            · subst h; simp; exact hψ_cont
            · simp [h]; exact continuous_const
          exact Continuous.clm_apply h1 h2
        · -- The deriv_dot term.
          -- Prove continuity of the first sum.
          have h_sum1_cont : Continuous fun s =>
            ∑ i : Fin n, p s i * (fderiv ℝ f (xut x u s)) (fun i => if i = k' then ψ s else 0) i := by
            refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_
            refine Continuous.mul ?_ ?_
            · exact (continuous_apply i).comp hp_cont
            · have h1 : Continuous (fun s => fderiv ℝ f (xut x u s)) :=
                f_fderiv_cont.comp (xut_continuous x u hx_cont hu_cont)
              have h2 : Continuous (fun s => (fun i => if i = k' then ψ s else 0)) := by
                refine continuous_pi fun i => ?_
                by_cases h : i = k'
                · subst h
                  have : (fun s => (fun i => if i = k' then ψ s else 0) k') = ψ := by
                    ext s; simp
                  rw [this]
                  exact hψ_cont
                · have : (fun s => (fun i => if i = k' then ψ s else 0) i) = fun _ => 0 := by
                    ext s; simp [h]
                  rw [this]
                  exact continuous_const
              have h3 : Continuous fun s => (fderiv ℝ f (xut x u s)) (fun i => if i = k' then ψ s else 0) :=
                Continuous.clm_apply h1 h2
              exact (continuous_apply i).comp h3
          -- Prove continuity of the second sum.
          have h_sum2_cont : Continuous fun s => ∑ i : Fin n, p s i * deriv δx s i := by
            refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_
            refine Continuous.mul ?_ ?_
            · exact (continuous_apply i).comp hp_cont
            · exact (continuous_apply i).comp hδxdot_cont
          -- The difference of continuous functions is continuous.
          exact Continuous.sub h_sum1_cont h_sum2_cont
      exact h_cont.aestronglyMeasurable

    have hδ_pos : (0 : ℝ) < 1 := by norm_num
    -- Domination: for almost every t and x ∈ s, ‖F' x t‖ ≤ M t.
    have h_bound : ∀ᵐ (t : ℝ) ∂volume, t ∈ Set.uIoc t0 tf → ∀ x ∈ Metric.ball (0 : ℝ) 1, ‖F' x t‖ ≤ M t := by
      filter_upwards with t ht
      intro x hx
      dsimp [M]
      have h_mem_Icc : t ∈ Set.Icc t0 tf := by
        rw [Set.uIoc_of_le (le_of_lt h_time)] at ht
        exact Set.Ioc_subset_Icc_self ht
      apply hC_bound x t h_mem_Icc hx
    -- Integrability of the dominating function M.
    have bound_integrable : IntervalIntegrable M volume t0 tf := M_int

    -- Prove differentiability of L(ε,t) with respect to ε, with derivative F'(ε,t).
    -- Express the derivative of the augmented objective J(ε) as an integral of the Hamiltonian gradient and variations, for the Euler–Lagrange-type equations.
    have h_diff : ∀ᵐ (t : ℝ) ∂volume, t ∈ Set.uIoc t0 tf → ∀ x_val ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun (ε : ℝ) => L ε t) (F' x_val t) x_val := by
      filter_upwards with t ht
      intro x_val hx_val
      unfold L F'
      -- Step 1: define the auxiliary function and derivative direction.
      have hk_val : n + k.val < n + m + 1 := by
        have : k.val < m := k.isLt
        omega
      let k' : Fin (n + m + 1) := ⟨n + k.val, hk_val⟩
      let v : Fin (n + m + 1) → ℝ := fun i => if i = k' then ψ t else 0
      -- Define the value at x_val.
      let z0 := xut (x + x_val • δx) (u + x_val • δu) t
      -- Step 2: prove the derivative of the xut term.
      have h_xut_deriv : HasDerivAt (fun ε => xut (x + ε • δx) (u + ε • δu) t) v x_val := by
        -- Use componentwise analysis.
        refine hasDerivAt_pi.mpr fun i => ?_
        unfold xut Three_fpasteFin funmap_Three
        by_cases h_eq : i = k'
        · -- When i = k', the derivative direction is η(t).
          subst h_eq
          dsimp [v]
          simp
          dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          -- Since k' = ⟨n + k.val, ...⟩, identify its location in the concatenated vector.
          have : n ≤ n + k.val := by omega
          have : n + k.val < n + m := by
            have : k.val < m := k.isLt
            omega
          split_ifs with h1 h2
          · -- Case 1: k' < n (contradiction).
            dsimp [k'] at h2
            omega
          · -- Case 2: n ≤ k' < n+m (the relevant branch).
            rw [hδu_eq]
            dsimp
            apply HasDerivAt.const_add
            have h_idx : (⟨k'.val - n, by omega⟩ : Fin m) = k := by
              apply Fin.ext
              dsimp [k']
              omega
            simp only [if_pos h_idx, mul_one]
            change HasDerivAt (fun y => id y * ψ t) (ψ t) x_val
            simpa only [one_mul] using (hasDerivAt_id x_val).mul_const (ψ t)
          · -- Case 3: k' ≥ n+m (contradiction).
            omega
          · dsimp [k'] at h1
            omega
        · -- When i ≠ k', the derivative direction is zero.
          dsimp [v]
          rw [if_neg h_eq]
          dsimp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          split_ifs with h1 h2
          · -- x component, but δx = 0.
            simp [hδx_eq]
            exact hasDerivAt_const _ _
          · -- Check whether the index lies in the u block.
            by_cases h3 : i.val < n + m
            · -- In the u block, but not component k.
              have h_idx : i.val - n < m := by omega
              simp [hδu_eq]
              -- For j ≠ k, the basis-vector component is zero.
              by_cases h4 : (⟨i.val - n, h_idx⟩ : Fin m) = k
              · have : i = k' := by
                  apply Fin.ext
                  dsimp [k']
                  rw [Fin.ext_iff] at h4
                  dsimp at h4 ⊢
                  omega
                contradiction
              · simp [h4]
                exact hasDerivAt_const x_val 0
            · -- Time component.
              contradiction
          · exact hasDerivAt_const _ _
      -- Step 3: prove the derivative of (p + ε • δp) t.
      have h_p_deriv : HasDerivAt (fun ε => (p + ε • δp) t) (δp t) x_val := by
        simp [Pi.add_apply, Pi.smul_apply]
        simpa using (hasDerivAt_id x_val).smul_const (δp t)
      -- Step 4: prove the derivative of deriv (x + ε • δx) t.
      have h_deriv_deriv : HasDerivAt (fun ε => deriv (x + ε • δx) t) (deriv δx t) x_val := by
        -- Use linearity of differentiation.
        have h_fun_eq : (fun ε => deriv (x + ε • δx) t) =
                        (fun ε => deriv x t + (ε : ℝ) • (deriv δx t : Fin n → ℝ)) := by
          ext ε
          have h_vec_deriv : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
            exact deriv_fun_add_const_smul x δx ε t (hx_diff t) (hδx_smooth t)
          rw [h_vec_deriv]
        rw [h_fun_eq]
        exact hasDerivAt_const_add_smul (deriv x t) (deriv δx t) x_val
      -- Step 5: apply the chain rule.
      -- Derivative of the g term.
      have h_g_deriv : HasDerivAt (fun ε => g (xut (x + ε • δx) (u + ε • δu) t))
        ((fderiv ℝ g z0) v) x_val := by
        let hg_diff_at := (hg_smooth.differentiable one_ne_zero).differentiableAt (x := z0)
        let hg_has := hg_diff_at.hasFDerivAt
        exact hg_has.comp_hasDerivAt x_val h_xut_deriv
      -- Derivative of the f term.
      have h_f_deriv : HasDerivAt (fun ε => f (xut (x + ε • δx) (u + ε • δu) t))
        ((fderiv ℝ f z0) v) x_val := by
        let hf_diff_at := (hf_smooth.differentiable one_ne_zero).differentiableAt (x := z0)
        let hf_has := hf_diff_at.hasFDerivAt
        exact hf_has.comp_hasDerivAt x_val h_xut_deriv
      -- Step 6: compute the derivative of the dot product using the product rule.
      let deriv_dot := δp t ⬝ᵥ (f z0 - deriv (x + x_val • δx) t) +
        (p t + x_val • δp t) ⬝ᵥ ((fderiv ℝ f z0) v - deriv δx t)
      have h_dot_deriv : HasDerivAt
        (fun ε => (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) deriv_dot x_val := by
        let term1 := fun (ε : ℝ) => (p + ε • δp) t
        let term2 := fun (ε : ℝ) => f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t
        let d_term1 := δp t
        let d_term2 := (fderiv ℝ f z0) v - deriv δx t
        have h_deriv1 : HasDerivAt term1 d_term1 x_val := h_p_deriv
        have h_deriv2 : HasDerivAt term2 d_term2 x_val :=
          HasDerivAt.sub h_f_deriv h_deriv_deriv
        -- Apply d/dε (a · b) = a' · b + a · b'.
        have h_dot_deriv : HasDerivAt
          (fun ε => term1 ε ⬝ᵥ term2 ε) (d_term1 ⬝ᵥ term2 x_val + term1 x_val ⬝ᵥ d_term2) x_val := by
          simp only [dotProduct]
          rw [← Finset.sum_add_distrib]
          apply hasDerivAt_finSum_apply
          intro i
          apply HasDerivAt.mul
          · let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
            change HasDerivAt (proj ∘ term1) (proj d_term1) x_val
            exact proj.hasFDerivAt.comp_hasDerivAt x_val h_deriv1
          · let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
            change HasDerivAt (proj ∘ term2) (proj d_term2) x_val
            exact proj.hasFDerivAt.comp_hasDerivAt x_val h_deriv2
        exact h_dot_deriv
      -- Step 7: combine the terms to obtain the full derivative.
      let deriv_total := (fderiv ℝ g z0) v + deriv_dot
      have h_total : HasDerivAt (fun ε => L ε t) deriv_total x_val :=
        HasDerivAt.add h_g_deriv h_dot_deriv
      -- Step 8: verify that the expression equals F' x_val t.
      simp_rw [show (p + x_val • δp) t = p t + x_val • δp t by rfl]
      exact h_total
    -- Apply dominated convergence.
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2

  -- Obtain deriv from HasDerivAt.
  have h_deriv_eq : deriv (fun ε : ℝ => ∫ t in t0..tf, L ε t) 0 = ∫ t in t0..tf, F' 0 t := by
    rw [has_deriv_at_zero.deriv]
  rw [h_deriv_eq]

  -- Show F' 0 = grad_H_u' * ψ.
  have h_F'_eq : ∀ t, F' 0 t = grad_H_u' f g (x t) (u t) (p t) t k * ψ t := by
    intro t
    unfold F' grad_H_u'
    simp [hδx_eq, hδu_eq, hδp_eq]
    -- Define the basis vector in the u direction.
    let e_k' : Fin (n + m + 1) → ℝ := fun i =>
      if i = ⟨n + k.val, by
        have hk : k.val < m := k.isLt
        omega⟩ then (1 : ℝ) else 0
    have h_dir : (fun i => if i = ⟨n + k.val, by omega⟩ then ψ t else 0) = ψ t • e_k' := by
      ext i
      simp [e_k', Pi.smul_apply, smul_eq_mul]
    rw [h_dir]
    -- Linearity.
    have h_g_linear : (fderiv ℝ g (xut x u t)) (ψ t • e_k') = ψ t • (fderiv ℝ g (xut x u t)) e_k' :=
      (fderiv ℝ g (xut x u t)).map_smul (ψ t) e_k'
    have h_f_linear : (fderiv ℝ f (xut x u t)) (ψ t • e_k') = ψ t • (fderiv ℝ f (xut x u t)) e_k' :=
      (fderiv ℝ f (xut x u t)).map_smul (ψ t) e_k'
    rw [h_g_linear, h_f_linear]

    let G : (Fin m → ℝ) → ℝ := fun u' =>
      control_hamiltonian_function' f g (xupt (x t) u' (p t) t)
    -- Unfold G.
    have hG_eq : G = fun u' =>
      g (Three_pasteFin (x t) u' (fun _ => t)) + dotProduct (p t) (f (Three_pasteFin (x t) u' (fun _ => t))) := by
      ext u'
      dsimp [G]
      unfold control_hamiltonian_function'
      simp [get_state', get_control', get_costate', get_time', xupt]
      simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
            Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]

        -- Compute the gradient component grad_in_Fn G (u t) k.
    have h_grad_component : grad_in_Fn G (u t) k =
      (fderiv ℝ g (xut x u t)) e_k' + p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := by
      -- Use the gradient definition and directional derivative relationship.
      rw [grad_in_Fn_dotProduct_eq_fderiv]
      -- Compute the directional derivative of G along Pi.single k 1.
      have h_dir_deriv : fderiv ℝ G (u t) (Pi.single k 1) =
        (fderiv ℝ g (xut x u t)) e_k' + p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := by
        rw [hG_eq]
        let F1 : (Fin m → ℝ) → ℝ := fun u' => g (Three_pasteFin (x t) u' (fun _ => t))
        let F2 : (Fin m → ℝ) → ℝ := fun u' => dotProduct (p t) (f (Three_pasteFin (x t) u' (fun _ => t)))
        set T : (Fin m → ℝ) → (Fin (n + m + 1) → ℝ) := fun u' => Three_pasteFin (x t) u' (fun _ => t) with hT_def
        have h_T_eq : T (u t) = xut x u t := by
            dsimp [T, xut, Three_fpasteFin, funmap_Three, Three_pasteFin]
        set L : (Fin m → ℝ) →L[ℝ] (Fin (n + m + 1) → ℝ) :=
          { toFun := fun v i =>
              if h : i.val < n then 0
              else if h' : i.val < n + m then v ⟨i.val - n, by omega⟩
              else 0
            map_add' := by
              intro v w
              ext i
              simp only [Pi.add_apply]
              rcases i with ⟨i, hi⟩
              by_cases h : i < n
              · simp [h]
              · by_cases h' : i < n + m
                · have : i - n < m := by omega
                  simp [h, h']
                · simp [h, h']
            map_smul' := by
              intro c v
              ext i
              simp only [Pi.smul_apply, smul_eq_mul]
              rcases i with ⟨i, hi⟩
              by_cases h : i < n
              · simp [h]
              · by_cases h' : i < n + m
                · have : i - n < m := by omega
                  simp [h, h']
                · simp [h, h']
            cont := by
              refine continuous_pi fun i => ?_
              rcases i with ⟨i, hi⟩
              by_cases h : i < n
              · simp [h]
                exact continuous_const
              · by_cases h' : i < n + m
                · have : i - n < m := by omega
                  simp [h, h']
                  exact continuous_apply _
                · simp [h, h']
                  exact continuous_const }
        with hL_def
        have hT_affine : ∀ v, T (u t + v) = T (u t) + L v := by
            intro v
            ext ⟨i, hi⟩
            simp only [T, L, Pi.add_apply]
            simp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
            by_cases h : i < n
            · simp [h]
            · by_cases h' : i < n + m
              · have : i - n < m := by omega
                simp [h, h']
              · simp [h, h']
        have hT_has_fderiv : HasFDerivAt T L (u t) := by
            let C := Three_pasteFin (x t) (0 : Fin m → ℝ) (fun (_ : Fin 1) => t)
            have h_decomp : ∀ u', T u' = L u' + C := by
              intro u'; ext i
              dsimp [T, L, C, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
              split_ifs <;> simp
            rw [show T = (fun u' => L u' + C) from funext h_decomp]
            change HasFDerivAt (⇑L + fun _ => C) L (u t)
            simpa only [add_zero] using
              HasFDerivAt.add L.hasFDerivAt (hasFDerivAt_const (x := u t) C)
        have hT_fderiv : fderiv ℝ T (u t) = L := hT_has_fderiv.fderiv
        have hL_eval : L (Pi.single k 1) = e_k' := by
            ext ⟨i, hi⟩
            simp only [L, Pi.single, e_k']
            by_cases h : i < n
            · simp [h]
              have h_ne : i ≠ n + k := by omega
              exact h_ne
            · by_cases h' : i < n + m
              · have : i - n < m := by omega
                simp [h, h']
                split_ifs with h3
                · have h_idx : (⟨i - n, this⟩ : Fin m) = k := by
                    apply Fin.ext
                    simp [h3]
                  rw [h_idx]
                  rw [Function.update_self]
                · have h_idx_ne : (⟨i - n, this⟩ : Fin m) ≠ k := by
                    intro contra
                    rw [Fin.ext_iff] at contra
                    have : i = n + k.val := by
                      rw [← contra]
                      rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)]
                    contradiction
                  rw [Function.update_of_ne h_idx_ne]
                  rfl
              · dsimp
                rw [dif_neg h, dif_neg h']
                have h_ne : i ≠ n + k := by
                  have : k.val < m := k.isLt
                  omega
                rw [if_neg]
                ·
                  intro hEq
                  apply h_ne
                  exact congrArg Fin.val hEq
        -- Compute the derivative of F1.
        have h_F1_deriv : fderiv ℝ F1 (u t) (Pi.single k 1) = (fderiv ℝ g (xut x u t)) e_k' := by
          have hF1 : F1 = g ∘ T := rfl
          have hF1_fderiv : fderiv ℝ F1 (u t) = (fderiv ℝ g (T (u t))).comp (fderiv ℝ T (u t)) :=
            fderiv_comp (u t) (g_diff (T (u t))) hT_has_fderiv.differentiableAt
          rw [hT_fderiv] at hF1_fderiv
          have h_eval : (fderiv ℝ F1 (u t)) (Pi.single k 1) = (fderiv ℝ g (T (u t))) (L (Pi.single k 1)) := by
            rw [hF1_fderiv]
            rfl
          rw [h_T_eq, hL_eval] at h_eval
          exact h_eval
        -- Compute the derivative of F2.
        have h_F2_deriv : fderiv ℝ F2 (u t) (Pi.single k 1) = p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := by
          let L1 : (Fin n → ℝ) →L[ℝ] ℝ := Fn_dotProductLinear (p t)
          have hF2_eq : F2 = L1 ∘ f ∘ T := by
            ext u'
            simp [F2, L1, Fn_dotProductLinear, T]
          -- Compute the derivative of F2 at u t.
          have hf_has_fderiv_at : HasFDerivAt f (fderiv ℝ f (T (u t))) (T (u t)) :=
            (f_diff (T (u t))).hasFDerivAt
          have h1 : HasFDerivAt (f ∘ T) ((fderiv ℝ f (T (u t))).comp L) (u t) :=
            HasFDerivAt.comp (u t) hf_has_fderiv_at hT_has_fderiv
          have hL1_has_fderiv_at : HasFDerivAt L1 L1 ((f ∘ T) (u t)) :=
            L1.hasFDerivAt
          have hF2_has_fderiv : HasFDerivAt F2 (L1.comp ((fderiv ℝ f (T (u t))).comp L)) (u t) := by
            rw [hF2_eq]
            exact HasFDerivAt.comp (u t) hL1_has_fderiv_at h1
          calc
            (fderiv ℝ F2 (u t)) (Pi.single k 1) = (L1.comp ((fderiv ℝ f (T (u t))).comp L)) (Pi.single k 1) := by
              rw [hF2_has_fderiv.fderiv]
            _ = L1 (((fderiv ℝ f (T (u t))).comp L) (Pi.single k 1)) := rfl
            _ = L1 ((fderiv ℝ f (T (u t))) (L (Pi.single k 1))) := rfl
            _ = L1 ((fderiv ℝ f (T (u t))) e_k') := by rw [hL_eval]
            _ = L1 ((fderiv ℝ f (xut x u t)) e_k') := by rw [h_T_eq]
            _ = p t ⬝ᵥ ((fderiv ℝ f (xut x u t)) e_k') := by
              simp [L1, Fn_dotProductLinear]

        -- Combine both derivatives.
        have h_target_eq_G : (fun u' => g (Three_pasteFin (x t) u' fun x => t) + p t ⬝ᵥ f (Three_pasteFin (x t) u' fun x => t)) = G := by
          rw [hG_eq]
        rw [h_target_eq_G]
        calc
          fderiv ℝ G (u t) (Pi.single k 1) = fderiv ℝ (F1 + F2) (u t) (Pi.single k 1) := by
            have h_split : G = F1 + F2 := by
              rw [hG_eq]; rfl
            rw [h_split]
          _ = fderiv ℝ (fun x => F1 x + F2 x) (u t) (Pi.single k 1) := rfl
          _ = (fderiv ℝ F1 (u t) + fderiv ℝ F2 (u t)) (Pi.single k 1) := by
            rw [fderiv_fun_add]
            · let Φ := fun (u' : Fin m → ℝ) => Three_pasteFin (x t) u' (fun (_ : Fin 1) => t)
              have h_comp : F1 = g ∘ Φ := rfl
              rw [h_comp]
              apply DifferentiableAt.comp
              · apply hg_smooth.differentiable one_ne_zero |>.differentiableAt
              · rw [differentiableAt_pi]
                intro i
                dsimp [Φ, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
                split_ifs
                · exact differentiableAt_const _
                · -- u' component: linear projection.
                  let proj : (Fin m → ℝ) →L[ℝ] ℝ :=
                  { toFun := fun v => v ⟨i.val - n, by omega⟩,
                    map_add' := by simp, map_smul' := by simp, cont := continuous_apply _ }
                  exact proj.differentiableAt
                · exact differentiableAt_const _
            · let Φ := fun (u' : Fin m → ℝ) => Three_pasteFin (x t) u' (fun (_ : Fin 1) => t)
              let L_dot := fun v => p t ⬝ᵥ v
              have h_comp_eq : F2 = L_dot ∘ f ∘ Φ := rfl
              rw [h_comp_eq]
              apply DifferentiableAt.comp
              · -- The map v ↦ p t ⬝ᵥ v is linear.
                let L_lin := Fn_dotProductLinear (p t)
                have : L_dot = L_lin := by
                  ext v
                  simp [L_dot, L_lin, Fn_dotProductLinear, dotProduct]
                rw [this]
                exact L_lin.differentiableAt
              · apply DifferentiableAt.comp
                · exact hf_smooth.differentiable one_ne_zero |>.differentiableAt
                · rw [differentiableAt_pi]; intro i
                  dsimp [Φ, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
                  split_ifs
                  · exact differentiableAt_const _
                  · let proj : (Fin m → ℝ) →L[ℝ] ℝ :=
                    { toFun := fun v => v ⟨i.val - n, by omega⟩,
                      map_add' := by simp, map_smul' := by simp, cont := continuous_apply _ }
                    exact proj.differentiableAt
                  · exact differentiableAt_const _
          _ = fderiv ℝ F1 (u t) (Pi.single k 1) + fderiv ℝ F2 (u t) (Pi.single k 1) := by
            rw [_root_.add_apply]
          _ = (fderiv ℝ g (xut x u t)) e_k' + p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := by
            rw [h_F1_deriv, h_F2_deriv]

      have h_grad_G : grad_in_Fn G (u t) k = fderiv ℝ G (u t) (Pi.single k 1) := by
        calc
          grad_in_Fn G (u t) k = dotProduct (grad_in_Fn G (u t)) (Pi.single k 1) := by
            simp only [dotProduct, Pi.single_apply]
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ h_ne
              simp [h_ne]
            · simp
          _ = fderiv ℝ G (u t) (Pi.single k 1) := by
            rw [grad_in_Fn_dotProduct_eq_fderiv]
      have h_grad_g : dotProduct (grad_in_Fn g (xut x u t)) e_k' = fderiv ℝ g (xut x u t) e_k' := by
        rw [grad_in_Fn_dotProduct_eq_fderiv]
      calc
        grad_in_Fn G (u t) k = fderiv ℝ G (u t) (Pi.single k 1) := h_grad_G
        _ = (fderiv ℝ g (xut x u t)) e_k' + p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := h_dir_deriv
        _ = (dotProduct (grad_in_Fn g (xut x u t)) e_k') + p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k' := by rw [h_grad_g]

    have h_dot_smul : p t ⬝ᵥ (ψ t • (fderiv ℝ f (xut x u t)) e_k') =
                      ψ t * (p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k') := by
      simp [dotProduct, Pi.smul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h_dot_smul]
    calc
      ψ t • (fderiv ℝ g (xut x u t)) e_k' + ψ t • (p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k')
          = ψ t * (fderiv ℝ g (xut x u t)) e_k' + ψ t * (p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k') := by
            simp only [smul_eq_mul]
      _ = ψ t * ((fderiv ℝ g (xut x u t)) e_k' + (p t ⬝ᵥ (fderiv ℝ f (xut x u t)) e_k')) := by
            ring
      _ = ψ t * (grad_in_Fn G (u t) k) := by rw [h_grad_component]
      _ = ψ t * grad_H_u' f g (x t) (u t) (p t) t k := by rfl
    unfold grad_H_u'
    rw [mul_comm]
  -- Apply the equality inside the integral.
  calc
    ∫ t in t0..tf, F' 0 t
    = ∫ t in t0..tf, grad_H_u' f g (x t) (u t) (p t) t k * ψ t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_of_all _ h_F'_eq] with t ht
      intro _
      exact ht
    _ = ∫ s in t0..tf, grad_H_u' f g (x s) (u s) (p s) s k * ψ s := by rfl

lemma Three_pasteFin_comp_continuous {n m p : ℕ} {α : Type*} [TopologicalSpace α]
  (f : α → Fin n → ℝ) (g : α → Fin m → ℝ) (h : α → Fin p → ℝ)
  (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
  Continuous (fun x => Three_pasteFin (f x) (g x) (h x)) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨i_val, hi_val⟩
  by_cases hi_val_n : i_val < n
  · -- Case 1: i_val < n.
    have hi_val' : i_val < n + m := lt_of_lt_of_le hi_val_n (Nat.le_add_right n m)
    have hi_val'' : i_val < n + m + p := lt_of_lt_of_le hi_val_n (by omega)
    simp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd, hi_val_n, hi_val']
    exact (continuous_apply ⟨i_val, hi_val_n⟩).comp hf
  · by_cases hi_val_nm : i_val < n + m
    · -- Case 2: n ≤ i_val < n + m.
      have hi_val'' : i_val < n + m + p := lt_of_lt_of_le hi_val_nm (by omega)
      have h_sub : i_val - n < m := by omega
      simp [Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd, hi_val_n, hi_val_nm]
      exact (continuous_apply ⟨i_val - n, h_sub⟩).comp hg
    · -- Case 3: i_val ≥ n + m.
      have hi_val'' : i_val < n + m + p := hi_val
      have h_sub : i_val - (n + m) < p := by omega
      simp [Three_pasteFin, Three_pasteFin_fstsnd_trd, hi_val_nm]
      exact (continuous_apply ⟨i_val - (n + m), h_sub⟩).comp hh

theorem deriv_L_at_zero {n m : ℕ}
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ)) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (δv : ℝ → Fin (n + m + 1) → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (hx_smooth : ContDiff ℝ 1 x)
  (hδx_smooth : ContDiff ℝ 1 δx) (hδu_smooth : ContDiff ℝ 1 δu) (hδp_smooth : ContDiff ℝ 1 δp)
  (hδv_eq : ∀ t i, δv t i = if h : (i : ℕ) < n then δx t ⟨i, h⟩ else if h' : (i : ℕ) < n + m then δu t ⟨i - n, by omega⟩ else 0)
  (t : ℝ) :
  deriv (fun (ε: ℝ) => g (xut (x + ε • δx) (u + ε • δu) t) + dotProduct ((p + ε • δp) t) (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) 0 =
  (fderiv ℝ g (xut x u t)) (δv t) + dotProduct (δp t) (f (xut x u t) - deriv x t) +
  dotProduct (p t) ((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t) := by
  have hδx_contdiff : ∀ t, DifferentiableAt ℝ δx t := by
    intro t
    exact hδx_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δu t := by
    intro t
    exact hδu_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δp t := by
    intro t
    exact hδp_smooth.differentiable one_ne_zero |>.differentiableAt
  have h_deriv_add: ∀ (ε: ℝ), deriv (x + ε • δx) = deriv x + ε • deriv δx := by
    intro ε
    ext t k
    have hx_diffat : DifferentiableAt ℝ x t := by
      exact hx_smooth.differentiable one_ne_zero t
    have hx_diff : DifferentiableAt ℝ (fun t' => x t' k) t := by
      let h_x_diff := (hx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
      let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
      let h_proj_diff := proj.differentiableAt (x := x t)
      exact h_proj_diff.comp t h_x_diff
    have hδx_diff : DifferentiableAt ℝ (fun t' => δx t' k) t := by
      let h_dx_diff := (hδx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
      let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
      let h_proj_diff := proj.differentiableAt (x := δx t)
      exact h_proj_diff.comp t h_dx_diff
    have h_vec_eq : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
      exact deriv_fun_add_const_smul x δx ε t hx_diffat (hδx_contdiff t)
    rw [h_vec_eq]
    simp only [Pi.add_apply, Pi.smul_apply]
  have h_deriv_add' : ∀ (ε : ℝ) (t : ℝ), deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
    intro ε t
    rw [h_deriv_add ε, Pi.add_apply, Pi.smul_apply]

  let g_term := fun (ε: ℝ) => g (xut (x + ε • δx) (u + ε • δu) t)
  let p_term := fun (ε: ℝ) => (p + ε • δp) t
  let f_term := fun (ε: ℝ) => f (xut (x + ε • δx) (u + ε • δu) t)
  let xdot_term := fun (ε: ℝ) => deriv (x + ε • δx) t
  have h_L_eq : (fun ε => g_term ε + dotProduct (p_term ε) (f_term ε - xdot_term ε)) =
                 fun ε => g (xut (x + ε • δx) (u + ε • δu) t) + dotProduct ((p + ε • δp) t) (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t) := by
    ext ε
    simp [g_term, p_term, f_term, xdot_term]
  rw [h_L_eq]
  let φ : ℝ → Fin (n + m + 1) → ℝ := fun ε => xut (x + ε • δx) (u + ε • δu) t
  -- Prove an equivalent representation of φ.
  have h_phi_eq : φ = fun ε => xut x u t + ε • δv t := by
    refine funext fun ε => ?_
    refine funext fun i => ?_
    have h_i : (i : ℕ) < n + m + 1 := i.2
    simp_rw [φ, xut, Three_fpasteFin, funmap_Three, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin,
              Pi.add_apply, Pi.smul_apply, hδv_eq t i]
    by_cases hi : (i : ℕ) < n
    · -- First n components: x t + ε • δx t.
      have h1 : (i : ℕ) < n + m := by omega
      simp [hi, h1, Three_pasteFin_fstsnd_trd, pasteFin]
    · by_cases hi' : (i : ℕ) < n + m
      · -- Middle m components: u t + ε • δu t.
        have h2: (i : ℕ) - n < m := by omega
        simp [hi, hi', Three_pasteFin_fstsnd_trd, pasteFin]
      · -- Last component: time t.
        have h3: (i : ℕ) - (n + m) < 1 := by omega
        simp [hi, hi', Three_pasteFin_fstsnd_trd]
  -- Prove differentiability of φ.
  have h_phi_diff : DifferentiableAt ℝ φ (0: ℝ) := by
    rw [h_phi_eq]
    refine DifferentiableAt.add ?_ ?_
    · exact differentiableAt_const (xut x u t)
    · have h_id : DifferentiableAt ℝ (id : ℝ → ℝ) 0 :=
        (hasDerivAt_id (0 : ℝ)).differentiableAt
      exact h_id.smul_const (δv t)
  have h_phi0 : φ 0 = xut x u t := by
    simp [φ]
  have hg_diff : Differentiable ℝ g :=
    hg_smooth.differentiable (by norm_num)
  have hg_diff_at : DifferentiableAt ℝ g (xut x u t) := by
    exact hg_diff.differentiableAt
  have hg_diff_at_phi0 : DifferentiableAt ℝ g (φ 0) := by
    rw [h_phi0]
    exact hg_diff_at
  have hf_diff : Differentiable ℝ f :=
    hf_smooth.differentiable (by norm_num)
  have hf_diff_at : DifferentiableAt ℝ f (xut x u t) := by
    exact hf_diff.differentiableAt
  have hf_diff_at_phi0 : DifferentiableAt ℝ f (φ 0) := by
    rw [h_phi0]
    exact hf_diff_at
  -- Establish the derivative of φ.
  have h_phi_deriv : deriv φ 0 = δv t := by
    rw [h_phi_eq]
    calc
      deriv (fun (ε: ℝ) => xut x u t + ε • δv t) 0 =
          deriv (fun ε => xut x u t) 0 + deriv (fun ε => ε • δv t) 0 := deriv_add
          (differentiableAt_const _) ((hasDerivAt_id 0).differentiableAt.smul_const _)
      _ = 0 + (deriv id (0: ℝ) • δv t + 0 • deriv (fun _ => δv t) (0: ℝ)) := by
        rw [deriv_const]
        rw [deriv_smul_const]
        rw [deriv_id'']
        simp
        exact differentiableAt_id
      _ = (1 : ℝ) • δv t := by simp
      _ = δv t := by simp
  have h_phi_has : HasDerivAt φ (deriv φ 0) 0 := h_phi_diff.hasDerivAt
  -- Establish the derivative.
  have h_g_deriv : deriv g_term 0 = (fderiv ℝ g (xut x u t)) (δv t) := by
    rw [h_phi_deriv] at h_phi_has
    have h_g_has : HasFDerivAt g (fderiv ℝ g (φ 0)) (φ 0) :=
      hg_diff_at_phi0.hasFDerivAt
    have h_comp_has := h_g_has.comp_hasDerivAt 0 h_phi_has
    have h_g_term_eq : g_term = g ∘ φ := rfl
    rw [h_g_term_eq]
    rw [h_comp_has.deriv]
    rw [h_phi0]
  have h_p_deriv : deriv p_term 0 = δp t := by
    simp only [p_term]
    exact deriv_const_add_smul (p t) (δp t)
  have h_f_deriv : deriv f_term 0 = (fderiv ℝ f (xut x u t)) (δv t) := by
    rw [h_phi_deriv] at h_phi_has
    have h_f_has : HasFDerivAt f (fderiv ℝ f (φ 0)) (φ 0) :=
      hf_diff_at_phi0.hasFDerivAt
    have h_comp_has := h_f_has.comp_hasDerivAt 0 h_phi_has
    have h_f_term_eq : f_term = f ∘ φ := rfl
    rw [h_f_term_eq]
    rw [h_comp_has.deriv]
    rw [h_phi0]
  have h_xdot_deriv : deriv xdot_term 0 = deriv δx t := by
    simp only [xdot_term]
    have h_target_eq : (fun (ε: ℝ) => deriv (x + ε • δx) t) = (fun ε => deriv x t + ε • deriv δx t) := by
      funext ε
      exact deriv_fun_add_const_smul x δx ε t
        (hx_smooth.differentiable one_ne_zero).differentiableAt (hδx_contdiff t)
    rw [h_target_eq]
    exact deriv_const_add_smul (deriv x t) (deriv δx t)
  -- Prove differentiability.
  have h_id : DifferentiableAt ℝ (id : ℝ → ℝ) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).differentiableAt
  have h_p_term_diff : DifferentiableAt ℝ p_term 0 := by
    have h_eq : p_term = fun ε => p t + ε • δp t := by
      ext ε
      simp [p_term, Pi.add_apply, Pi.smul_apply]
    rw [h_eq]
    refine DifferentiableAt.add (differentiableAt_const (p t)) ?_
    exact h_id.smul_const (δp t)
  have h_f_term_diff : DifferentiableAt ℝ f_term 0 := by
    exact DifferentiableAt.comp (0 : ℝ) hf_diff_at_phi0 h_phi_diff
  have h_xdot_term_diff : DifferentiableAt ℝ xdot_term 0 := by
    have h_eq : xdot_term = fun ε => deriv x t + ε • deriv δx t := by
      ext ε i
      exact congr_fun (h_deriv_add' ε t) i
    rw [h_eq]
    refine DifferentiableAt.add (differentiableAt_const (deriv x t)) ?_
    exact h_id.smul_const (deriv δx t)
  have h_p_term_has : HasDerivAt p_term (δp t) 0 := by
    rw [← h_p_deriv]
    exact h_p_term_diff.hasDerivAt
  have h_f_term_has : HasDerivAt f_term ((fderiv ℝ f (xut x u t)) (δv t)) 0 := by
    rw [← h_f_deriv]
    exact h_f_term_diff.hasDerivAt
  have h_xdot_term_has : HasDerivAt xdot_term (deriv δx t) 0 := by
    rw [← h_xdot_deriv]
    exact h_xdot_term_diff.hasDerivAt
  have h_b_has : HasDerivAt (fun ε => f_term ε - xdot_term ε) ((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t) 0 :=
    HasDerivAt.sub h_f_term_has h_xdot_term_has
  have h_f_term0 : f_term 0 = f (xut x u t) := by
    simp [f_term]
  have h_xdot_term0 : xdot_term 0 = deriv x t := by
    simp [xdot_term, h_deriv_add' 0 t]
  have h_p_term0 : p_term 0 = p t := by
    simp [p_term]
  change deriv (g_term + fun ε => p_term ε ⬝ᵥ (f_term ε - xdot_term ε)) 0 = _
  rw [deriv_add]
  · -- D(g ∘ X) = Dg * DX
    have h_H_has : HasDerivAt (fun ε => p_term ε ⬝ᵥ (f_term ε - xdot_term ε))
                    (δp t ⬝ᵥ (f (xut x u t) - deriv x t) + p t ⬝ᵥ ((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t)) 0 := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib]
      apply hasDerivAt_finSum_apply
      intro i
      let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
      have h1i : HasDerivAt (fun ε => p_term ε i) (δp t i) 0 := by
        change HasDerivAt (proj ∘ p_term) (proj (δp t)) 0
        exact proj.hasFDerivAt.comp_hasDerivAt 0 h_p_term_has
      have h2i : HasDerivAt (fun ε => (f_term ε - xdot_term ε) i)
          (((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t) i) 0 := by
        change HasDerivAt (proj ∘ fun ε => f_term ε - xdot_term ε)
          (proj ((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t)) 0
        exact proj.hasFDerivAt.comp_hasDerivAt 0 h_b_has
      change HasDerivAt ((fun ε => p_term ε i) *
        fun ε => (f_term ε - xdot_term ε) i) _ 0
      simpa [smul_eq_mul, h_f_term0, h_xdot_term0, h_p_term0, add_comm] using
        HasDerivAt.smul h1i h2i
    have h_dot_deriv : deriv (fun ε => p_term ε ⬝ᵥ (f_term ε - xdot_term ε)) 0 =
      δp t ⬝ᵥ (f (xut x u t) - deriv x t) + p t ⬝ᵥ ((fderiv ℝ f (xut x u t)) (δv t) - deriv δx t) := by
      exact h_H_has.deriv
    rw [h_g_deriv]
    rw [h_dot_deriv]
    ring
  · -- g_term is differentiable.
    exact DifferentiableAt.comp (0 : ℝ) hg_diff_at_phi0 h_phi_diff
  ·
    simp only [dotProduct]
    apply differentiableAt_finSum_apply
    intro i
    apply DifferentiableAt.mul
    · let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
      exact proj.differentiableAt.comp _ h_p_term_diff
    · let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
      apply proj.differentiableAt.comp _
      apply DifferentiableAt.sub
      · exact h_f_term_diff
      · exact h_xdot_term_diff

theorem Fnm_J_aug_fun_differentiable_at_0 (t0 tf : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (h_time : t0 < tf)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u)
  (hp_smooth : ContDiff ℝ 1 p) (hδx_smooth : ContDiff ℝ 1 δx)
  (hδu_smooth : ContDiff ℝ 1 δu) (hδp_smooth : ContDiff ℝ 1 δp) :
    DifferentiableAt ℝ (fun (ε:ℝ) => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 := by
  -- Derive continuity.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  have hδx_cont : Continuous δx := hδx_smooth.continuous
  have hδu_cont : Continuous δu := hδu_smooth.continuous
  have hδp_cont : Continuous δp := hδp_smooth.continuous
  have hf_cont : Continuous f := hf_smooth.continuous
  have hg_cont : Continuous g := hg_smooth.continuous
  -- Obtain continuity of derivatives from C¹ regularity.
  have hderiv_x_cont : Continuous (deriv x) :=
    hx_smooth.continuous_deriv (by norm_num)
  have hderiv_δx_cont : Continuous (deriv δx) :=
    hδx_smooth.continuous_deriv (by norm_num)
  -- Obtain differentiability from C¹ regularity.
  have hδx_contdiff : ∀ t, DifferentiableAt ℝ δx t := by
      intro t
      exact hδx_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δu t := by
      intro t
      exact hδu_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δp t := by
      intro t
      exact hδp_smooth.differentiable one_ne_zero |>.differentiableAt

  have h_deriv_add: ∀ (ε: ℝ), deriv (x + ε • δx) = deriv x + ε • deriv δx := by
      intro ε
      ext t k
      have hx_diffat : DifferentiableAt ℝ x t := by
        exact hx_smooth.differentiable one_ne_zero t
      have hx_diff : DifferentiableAt ℝ (fun t' => x t' k) t := by
        let h_x_diff := (hx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := x t)
        exact h_proj_diff.comp t h_x_diff
      have hδx_diff : DifferentiableAt ℝ (fun t' => δx t' k) t := by
        let h_dx_diff := (hδx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := δx t)
        exact h_proj_diff.comp t h_dx_diff
      have h_vec_eq : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
        exact deriv_fun_add_const_smul x δx ε t hx_diffat (hδx_contdiff t)
      rw [h_vec_eq]
      simp only [Pi.add_apply, Pi.smul_apply]
  have h_deriv_add' : ∀ (ε : ℝ) (t : ℝ), deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
      intro ε t
      rw [h_deriv_add ε, Pi.add_apply, Pi.smul_apply]

  -- Define the integrand.
  set L : ℝ → ℝ → ℝ := fun ε t =>
    g (xut (x + ε • δx) (u + ε • δu) t) +
    (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)
    with hL_def
  -- Extend by zero outside [t0, tf].
  set L' : ℝ → ℝ → ℝ := fun ε t => if t ∈ Set.Icc t0 tf then L ε t else 0 with hL'_def
  -- Define the derivative function.
  set F' : ℝ → ℝ → ℝ := fun ε t => if t ∈ Set.Icc t0 tf then deriv (fun ε' => L ε' t) ε else 0 with hF'_def

  -- 1. Prove measurability of L' ε.
  have h_meas : ∀ ε, Measurable (L' ε) := by
    intro ε
    -- Prove continuity of L ε.
    have h_cont : Continuous (L ε) := by
      unfold L
      -- Prove continuity of each constituent term.
      have h1 : Continuous (x + ε • δx) := by
        exact hx_smooth.continuous.add (hδx_smooth.continuous.const_smul ε)
      have h2 : Continuous (u + ε • δu) := by
        exact hu_smooth.continuous.add (hδu_smooth.continuous.const_smul ε)
      have h3 : Continuous (p + ε • δp) := by
        exact hp_smooth.continuous.add (hδp_smooth.continuous.const_smul ε)
      -- The derivatives of δx, δu, and δp are also continuous.
      have hderiv_x_plus_eps_delta : Continuous (deriv (x + ε • δx)) := by
        have h_deriv_add': deriv (x + ε • δx) = deriv x + ε • deriv δx := by
          exact h_deriv_add ε
        rw [h_deriv_add]
        exact Continuous.add hderiv_x_cont ((continuous_const_smul ε).comp hderiv_δx_cont)
      -- Continuity of xut.
      have hxut_cont : Continuous (xut (x + ε • δx) (u + ε • δu)) := by
        have h_cont_f : Continuous (x + ε • δx) := h1
        have h_cont_g : Continuous (u + ε • δu) := h2
        have h_cont_h : Continuous (fun (t : ℝ) (_ : Fin 1) => t) := continuous_pi fun i => continuous_id
        unfold xut Three_fpasteFin funmap_Three
        exact Three_pasteFin_comp_continuous (x + ε • δx) (u + ε • δu) (fun t _ => t)
          h_cont_f h_cont_g h_cont_h
      -- Continuity of the composition with g.
      have hg_comp : Continuous (fun t => g (xut (x + ε • δx) (u + ε • δu) t)) := by
        exact hg_smooth.continuous.comp hxut_cont
      -- Continuity of the composition with f.
      have hf_comp : Continuous (fun t => f (xut (x + ε • δx) (u + ε • δu) t)) := by
        exact hf_smooth.continuous.comp hxut_cont
      -- Subtraction is continuous.
      have hsub : Continuous (fun t => f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t) :=
        Continuous.sub hf_comp hderiv_x_plus_eps_delta
      -- The dot product is continuous.
      have hdot : Continuous (fun t => (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) := by
        have h_p_comb_cont : Continuous (p + ε • δp) := by
          apply Continuous.add hp_smooth.continuous
          apply Continuous.const_smul hδp_smooth.continuous ε
        simp only [dotProduct]
        apply continuous_finsetSum
        intro i _
        apply Continuous.mul
        · exact (continuous_apply i).comp h_p_comb_cont
        · exact (continuous_apply i).comp hsub
      -- The sum of two continuous functions is continuous.
      exact Continuous.add hg_comp hdot
    refine Measurable.ite ?_ h_cont.measurable measurable_const
    exact measurableSet_Icc

  -- 2. Find a dominating function.
  -- Prove continuity of xut (x + ε • δx) (u + ε • δu) t.
  have h_cont_xut : Continuous (fun (pair : ℝ × ℝ) => xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) := by
    let A : ℝ × ℝ → Fin n → ℝ := fun pair => (x + pair.1 • δx) pair.2
    let B : ℝ × ℝ → Fin m → ℝ := fun pair => (u + pair.1 • δu) pair.2
    let C : ℝ × ℝ → Fin 1 → ℝ := fun pair _ => pair.2
    have hA_cont : Continuous A := by
      unfold A
      have : (fun pair : ℝ × ℝ => (x + pair.1 • δx) pair.2) =
             (fun pair => x pair.2 + pair.1 • δx pair.2) := by
        ext pair
        simp
      rw [this]
      refine Continuous.add (hx_cont.comp continuous_snd) ?_
      refine Continuous.smul continuous_fst (hδx_cont.comp continuous_snd)
    have hB_cont : Continuous B := by
      unfold B
      have : (fun pair : ℝ × ℝ => (u + pair.1 • δu) pair.2) =
             (fun pair => u pair.2 + pair.1 • δu pair.2) := by
        ext pair
        simp
      rw [this]
      refine Continuous.add (hu_cont.comp continuous_snd) ?_
      refine Continuous.smul continuous_fst (hδu_cont.comp continuous_snd)
    have hC_cont : Continuous C := by
      unfold C
      refine continuous_pi fun i => ?_
      exact continuous_snd
    unfold xut Three_fpasteFin funmap_Three
    exact Three_pasteFin_comp_continuous A B C hA_cont hB_cont hC_cont

  -- Prove continuity of (ε, t) ↦ L ε t on ℝ × ℝ.
  have h_cont_L : Continuous (fun (p : ℝ × ℝ) => L p.1 p.2) := by
    unfold L
    -- Decompose L and prove continuity of each term.
    have h_cont_g : Continuous (fun (pair : ℝ × ℝ) => g (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) := by
      exact hg_cont.comp h_cont_xut
    have h_cont_f : Continuous (fun (pair : ℝ × ℝ) => f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) := by
      exact hf_cont.comp h_cont_xut
    have h_cont_deriv : Continuous (fun (pair : ℝ × ℝ) => deriv (x + pair.1 • δx) pair.2) := by
      have : (fun (pair : ℝ × ℝ) => deriv (x + pair.1 • δx) pair.2) =
             (fun (pair : ℝ × ℝ) => deriv x pair.2 + pair.1 • deriv δx pair.2) := by
        ext pair k
        rw [h_deriv_add pair.1, Pi.add_apply, Pi.smul_apply]
      rw [this]
      refine Continuous.add ?_ ?_
      · -- First term: pair ↦ deriv x pair.2.
        exact hderiv_x_cont.comp continuous_snd
      · -- Second term: pair ↦ pair.1 • deriv δx pair.2.
        refine Continuous.smul continuous_fst ?_
        exact hderiv_δx_cont.comp continuous_snd
    have h_cont_sub : Continuous (fun (pair : ℝ × ℝ) => f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2) :=
      Continuous.sub h_cont_f h_cont_deriv
    have h_cont_p : Continuous (fun (pair : ℝ × ℝ) => (p + pair.1 • δp) pair.2) := by
      have : (fun (pair : ℝ × ℝ) => (p + pair.1 • δp) pair.2) =
             (fun (pair : ℝ × ℝ) => p pair.2 + pair.1 • δp pair.2) := by
        ext ⟨ε, t⟩
        simp
      rw [this]
      have h1 : Continuous (fun (pair : ℝ × ℝ) => p pair.2) :=
        hp_cont.comp continuous_snd
      have h2 : Continuous (fun (pair : ℝ × ℝ) => pair.1 • δp pair.2) := by
        refine Continuous.smul continuous_fst ?_
        exact hδp_cont.comp continuous_snd
      exact Continuous.add h1 h2
    have h_cont_dot : Continuous (fun (pair : ℝ × ℝ) => ((p + pair.1 • δp) pair.2) ⬝ᵥ (f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2)) := by
      simp only [dotProduct]
      apply continuous_finsetSum
      intro i _
      apply Continuous.mul
      · exact (continuous_apply i).comp h_cont_p
      · exact (continuous_apply i).comp h_cont_sub
    exact Continuous.add h_cont_g h_cont_dot

  -- Key point: the derivative of L with respect to ε is also continuous.
  have h_cont_L_deriv : Continuous fun (pt : ℝ × ℝ) => deriv (fun ε' => L ε' pt.2) pt.1 := by
      -- Prove continuity using the existing derivative formula.
      let δv : ℝ → Fin (n + m + 1) → ℝ := fun t => Three_pasteFin (δx t) (δu t) (fun _ => (0 : ℝ))
      have h_cont_δv : Continuous δv := by
        unfold δv
        exact Three_pasteFin_comp_continuous δx δu (fun _ _ => (0 : ℝ)) hδx_cont hδu_cont continuous_const
      have h_cont_xut_xu : Continuous (fun t => xut x u t) :=
        xut_continuous x u hx_cont hu_cont
      let expr : ℝ × ℝ → ℝ := fun pt =>
        (fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) +
        dotProduct (δp pt.2) (f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2) +
        dotProduct (p pt.2 + pt.1 • δp pt.2) ((fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2)
      -- Derivative expression from h_deriv_eq.
      have h_deriv_eq : ∀ (pt : ℝ × ℝ), deriv (fun ε' => L ε' pt.2) pt.1 = expr pt := by
        intro pt
        let ε := pt.1
        let t := pt.2
        have hδv_eq : ∀ t i, δv t i = if h : (i : ℕ) < n then δx t ⟨i, h⟩ else if h' : (i : ℕ) < n + m then δu t ⟨i - n, by omega⟩ else 0 := by
          intro t i
          dsimp [δv, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          by_cases hi : (i : ℕ) < n
          · simp [hi]
            intro h_contra
            omega
          · by_cases hi' : (i : ℕ) < n + m
            · have : i.val - n < m := by omega
              simp [hi, hi']
            · simp [hi, hi']
        -- Prove the translation identity: deriv f a = deriv (fun h => f (a + h)) 0.
        have deriv_shift (f : ℝ → ℝ) (a : ℝ) : deriv f a = deriv (fun h => f (a + h)) 0 := by
          rw [show (fun h : ℝ => f (a + h)) = (fun x : ℝ => f (x + a)) by ext h; rw [add_comm]]
          rw [deriv_comp_add_const, zero_add]
        rw [deriv_shift (fun ε' => L ε' t) ε]
        -- Define the translated function.
        have hx_shift_smooth : ContDiff ℝ 1 (fun s => x s + ε • δx s) :=
          hx_smooth.add (hδx_smooth.const_smul ε)
        have hu_shift_smooth : ContDiff ℝ 1 (fun s => u s + ε • δu s) :=
          hu_smooth.add (hδu_smooth.const_smul ε)
        have hp_shift_smooth : ContDiff ℝ 1 (fun s => p s + ε • δp s) :=
          hp_smooth.add (hδp_smooth.const_smul ε)
        -- Apply deriv_L_at_zero.
        have h_deriv_result := deriv_L_at_zero f g
          (fun s => x s + ε • δx s) (fun s => u s + ε • δu s) (fun s => p s + ε • δp s)
          δx δu δp δv hf_smooth hg_smooth hx_shift_smooth hδx_smooth hδu_smooth hδp_smooth hδv_eq t
        have h_L_expand : (fun (h : ℝ) => L (ε + h) t) = fun (h: ℝ) =>
          g (xut ((fun s => x s + ε • δx s) + h • δx) ((fun s => u s + ε • δu s) + h • δu) t) +
          ((fun s => p s + ε • δp s) + h • δp) t ⬝ᵥ
          (f (xut ((fun s => x s + ε • δx s) + h • δx) ((fun s => u s + ε • δu s) + h • δu) t) -
          deriv ((fun s => x s + ε • δx s) + h • δx) t) := by
          ext h
          simp [L, Pi.add_apply, Pi.smul_apply]
          have h_state : x + (ε + h) • δx = (fun s => x s + ε • δx s) + h • δx := by
            ext s
            simp only [Pi.add_apply, Pi.smul_apply, add_smul]
            abel
          have h_control : u + (ε + h) • δu = (fun s => u s + ε • δu s) + h • δu := by
            ext s; simp [add_smul]; abel
          rw [←h_state, ←h_control]
          ring
        rw [h_L_expand]
        unfold expr
        simp only [ε, t]
        exact h_deriv_result
      have h_eq : (fun (pt : ℝ × ℝ) => deriv (fun ε' => L ε' pt.2) pt.1) = expr := by
        ext pt
        exact h_deriv_eq pt
      rw [h_eq]

      -- Prove continuity of each term.
      have h_cont_fderiv_g : Continuous (fderiv ℝ g) :=
        hg_smooth.continuous_fderiv (by norm_num)
      have h_cont_fderiv_f : Continuous (fderiv ℝ f) :=
        hf_smooth.continuous_fderiv (by norm_num)
      -- Prove continuity of Φ(ε,t) = xut (x + ε • δx) (u + ε • δu) t.
      have h_cont_Φ : Continuous (fun (pt : ℝ × ℝ) => xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) :=
        h_cont_xut
      -- First term: (fderiv ℝ g (Φ(ε,t))) (δv t).
      have h_cont_fderiv_g_comp : Continuous (fun (pt : ℝ × ℝ) => fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        h_cont_fderiv_g.comp h_cont_Φ
      have h_cont_term1 : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2)) :=
        Continuous.clm_apply h_cont_fderiv_g_comp (h_cont_δv.comp continuous_snd)
      -- Second term: δp t ⬝ᵥ (f (Φ(ε,t)) - deriv (x + ε • δx) t).
      have h_cont_f_comp : Continuous (fun (pt : ℝ × ℝ) => f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        hf_cont.comp h_cont_Φ
      have h_cont_deriv_x_eps : Continuous (fun (pt : ℝ × ℝ) => deriv (x + pt.1 • δx) pt.2) := by
        have h_eq : (fun (pt : ℝ × ℝ) => deriv (x + pt.1 • δx) pt.2) =
                    (fun (pt : ℝ × ℝ) => deriv x pt.2 + pt.1 • deriv δx pt.2) := by
          ext pt
          rw [h_deriv_add' pt.1 pt.2]
        rw [h_eq]
        refine Continuous.add ?_ ?_
        · exact hderiv_x_cont.comp continuous_snd
        · refine Continuous.smul continuous_fst ?_
          exact hderiv_δx_cont.comp continuous_snd
      have h_cont_sub1 : Continuous (fun (pt : ℝ × ℝ) => f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2) :=
        Continuous.sub h_cont_f_comp h_cont_deriv_x_eps
      have h_cont_term2 : Continuous (fun (pt : ℝ × ℝ) => δp pt.2 ⬝ᵥ (f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2)) := by
        simp only [dotProduct]
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact Continuous.mul ((continuous_apply i).comp (hδp_cont.comp continuous_snd))
          ((continuous_apply i).comp h_cont_sub1)
      -- Third term: (p t + ε • δp t) ⬝ᵥ ((fderiv ℝ f (Φ(ε,t))) (δv t) - deriv δx t).
      -- First prove continuity of (p t + ε • δp t).
      have h_cont_p_comb : Continuous (fun (pt : ℝ × ℝ) => p pt.2 + pt.1 • δp pt.2) := by
        refine Continuous.add ?_ ?_
        · exact hp_cont.comp continuous_snd
        · refine Continuous.smul continuous_fst ?_
          exact hδp_cont.comp continuous_snd
      have h_cont_fderiv_f_comp : Continuous (fun (pt : ℝ × ℝ) => fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        h_cont_fderiv_f.comp h_cont_Φ
      have h_cont_term3_inner : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2)) :=
        Continuous.clm_apply h_cont_fderiv_f_comp (h_cont_δv.comp continuous_snd)
      have h_cont_term3_sub : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2) :=
        Continuous.sub h_cont_term3_inner (hderiv_δx_cont.comp continuous_snd)
      have h_cont_term3 : Continuous (fun (pt : ℝ × ℝ) =>
        (p pt.2 + pt.1 • δp pt.2) ⬝ᵥ ((fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2)) := by
        simp only [dotProduct]
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact Continuous.mul ((continuous_apply i).comp h_cont_p_comb)
          ((continuous_apply i).comp h_cont_term3_sub)
      -- The sum of the three terms is continuous.
      exact Continuous.add (Continuous.add h_cont_term1 h_cont_term2) h_cont_term3
  have h_cont_L_at0_deriv : Continuous fun t => deriv (fun ε => L ε t) 0 :=
    h_cont_L_deriv.comp (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)

  -- Bound for the dominating function.
  have h_bound : ∃ (bound : ℝ → ℝ) (h_bound_int : Integrable bound),
    ∀ᵐ t ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖L' ε t‖ ≤ bound t ∧ ‖F' ε t‖ ≤ bound t := by
    -- Consider the compact set K = [-1, 1] × [t0, tf].
    let K : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc t0 tf
    have hK : IsCompact K := by
      exact isCompact_Icc.prod isCompact_Icc
    -- L is continuous on K, hence bounded.
    have h_cont_L_on : ContinuousOn (fun (p : ℝ × ℝ) => L p.1 p.2) K :=
      h_cont_L.continuousOn
    have hK_nonempty : K.Nonempty := by
      refine ⟨(0, t0), ⟨?_, ?_⟩⟩
      · constructor <;> norm_num
      · exact ⟨by linarith, by linarith⟩
    -- Obtain a bound for L on K.
    rcases hK.exists_isMaxOn hK_nonempty h_cont_L_on with ⟨p_L_max, hp_L_max, h_L_max⟩
    rcases hK.exists_isMinOn hK_nonempty h_cont_L_on with ⟨p_L_min, hp_L_min, h_L_min⟩
    set M1 := max (|L p_L_max.1 p_L_max.2|) (|L p_L_min.1 p_L_min.2|) with hM1_def

    -- The derivative is continuous on K, hence bounded.
    have h_cont_deriv_on : ContinuousOn (fun (p : ℝ × ℝ) => deriv (fun ε' => L ε' p.2) p.1) K :=
      h_cont_L_deriv.continuousOn
    -- Obtain a bound for the derivative F' of L on K.
    rcases hK.exists_isMaxOn hK_nonempty h_cont_deriv_on with ⟨p_deriv_max, hp_deriv_max, h_deriv_max⟩
    rcases hK.exists_isMinOn hK_nonempty h_cont_deriv_on with ⟨p_deriv_min, hp_deriv_min, h_deriv_min⟩
    set M2 := max (|deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1|)
                  (|deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1|) with hM2_def
    -- Choose M as the maximum of the two bounds plus 1.
    set M := max M1 M2 + 1 with hM_def
    -- Define the dominating function.
    set bound : ℝ → ℝ := fun t => M * Set.indicator (Set.Icc t0 tf) (fun _ => 1) t with h_bound_def
    have h_bound_integrable : Integrable bound := by
      have h_compact : IsCompact (Set.Icc t0 tf) := isCompact_Icc
      have h_vol : volume (Set.Icc t0 tf) < ⊤ := h_compact.measure_lt_top
      have h_int_on : IntegrableOn (fun _ => (1 : ℝ)) (Set.Icc t0 tf) volume := by
        exact integrableOn_const
      have h_meas_set : MeasurableSet (Set.Icc t0 tf) := measurableSet_Icc
      have h_indicator : Integrable ((Set.Icc t0 tf).indicator (fun _ => (1 : ℝ))) :=
        (MeasureTheory.integrable_indicator_iff h_meas_set).2 h_int_on
      exact h_indicator.const_mul M
    refine ⟨bound, h_bound_integrable, ?_⟩
    filter_upwards with t
    intro ε hε
    simp only [hL'_def, hF'_def, bound]
    rw [Set.indicator_apply]
    split_ifs with ht
    · -- When t ∈ Set.Icc t0 tf.
      simp only [mul_one]
      have hε' : ε ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
        rw [abs_lt] at hε
        constructor <;> linarith
      have h_pair : (ε, t) ∈ K := ⟨hε', ht⟩
      -- Establish the bound for L.
      have hL_bound : ‖L ε t‖ ≤ M1 := by
        have h_le_max : L ε t ≤ L p_L_max.1 p_L_max.2 := h_L_max h_pair
        have h_le_min : L p_L_min.1 p_L_min.2 ≤ L ε t := h_L_min h_pair
        -- Compute the absolute-value bound.
        have h_abs : |L ε t| ≤ M1 := by
          apply abs_le.mpr
          constructor
          · have h_neg_M2_le_min : -M1 ≤ L p_L_min.1 p_L_min.2 := by
              rw [hM1_def]
              have h1 : -|L p_L_min.1 p_L_min.2| ≤ L p_L_min.1 p_L_min.2 := neg_abs_le _
              have h2 : -(|L p_L_max.1 p_L_max.2| ⊔ |L p_L_min.1 p_L_min.2|) ≤ -|L p_L_min.1 p_L_min.2| := neg_le_neg (le_sup_right)
              exact le_trans h2 h1
            linarith
          · have h_max_le : L p_L_max.1 p_L_max.2 ≤ M1 := by
              rw [hM1_def]
              apply le_trans (le_abs_self _)
              exact le_sup_left
            linarith
        rwa [Real.norm_eq_abs]
      have hL_bound' : ‖L ε t‖ ≤ M := by
        exact le_trans hL_bound (le_trans (le_max_left _ _) (by linarith))
      -- Establish the bound for the derivative.
      have hF_bound : ‖deriv (fun ε' => L ε' t) ε‖ ≤ M2 := by
        have h_le_max : deriv (fun ε' => L ε' t) ε ≤ deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1 :=
          h_deriv_max h_pair
        have h_le_min : deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1 ≤ deriv (fun ε' => L ε' t) ε :=
          h_deriv_min h_pair
        -- Compute the absolute-value bound.
        have h_abs : |deriv (fun ε' => L ε' t) ε| ≤ M2 := by
          apply abs_le.mpr
          constructor
          · have h_bound_min : -M2 ≤ deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1 := by
              rw [hM2_def]
              apply le_trans (neg_le_neg le_sup_right)
              exact neg_abs_le _
            exact le_trans h_bound_min h_le_min
          · have h_bound_max : deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1 ≤ M2 := by
              rw [hM2_def]
              apply le_trans (le_abs_self _)
              exact le_sup_left
            exact le_trans h_le_max h_bound_max
        rwa [Real.norm_eq_abs]
      have hF_bound' : ‖deriv (fun ε' => L ε' t) ε‖ ≤ M := by
        exact le_trans hF_bound (le_trans (le_max_right _ _) (by linarith))
      exact ⟨hL_bound', hF_bound'⟩
    · -- When t ∉ Set.Icc t0 tf.
      simp only [norm_zero, mul_zero, le_refl, true_and]

  -- 3. Extract bound and the associated information from h_bound.
  rcases h_bound with ⟨bound, h_bound_int, h_bound_norm⟩
  have h_bound0_L' : ∀ᵐ (t : ℝ), ‖L' 0 t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    -- Zero lies in the ball.
    have h_zero : (0 : ℝ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    -- Apply the hypothesis.
    exact (ht 0 h_zero).left
  -- Establish the domination condition for F' 0.
  have h_bound0_F' : ∀ᵐ (t : ℝ), ‖F' 0 t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    have h_zero : (0 : ℝ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    exact (ht 0 h_zero).right

  -- Prove the required parameter differentiability near ε=0 for almost every t.
  have h_diff_neigh : ∀ᵐ (t : ℝ) ∂volume,
    ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun ε => L' ε t) (F' ε t) ε := by
    filter_upwards with t
    intro ε hε
    rw [hL'_def, hF'_def]
    by_cases ht : t ∈ Set.Icc t0 tf
    · -- When t ∈ Set.Icc t0 tf.
      simp only [ht, ite_true]
      -- Show that L is differentiable with respect to ε at the chosen ε.
      have h_L_has_deriv : HasDerivAt (fun ε' => L ε' t) (deriv (fun ε' => L ε' t) ε) ε := by
        -- Prove that L is C¹ with respect to ε.
        have h_L_diff: DifferentiableAt ℝ (fun ε' : ℝ => L ε' t) ε := by
          -- Decompose L ε t into combinations of differentiable functions.
          set A := fun ε' : ℝ => xut (x + ε' • δx) (u + ε' • δu) t with hA_def
          set B := fun ε' : ℝ => (p + ε' • δp) t with hB_def
          set C := fun ε' : ℝ => deriv (x + ε' • δx) t with hC_def
          -- Prove differentiability of each constituent.
          have hA_diff : DifferentiableAt ℝ A ε := by
            dsimp [A, xut]
            let F : ℝ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin 1 → ℝ) := fun ε' => ((x + ε' • δx) t, (u + ε' • δu) t, fun _ => t)
            have hF_diff : DifferentiableAt ℝ F ε := by
              refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ ?_)
              · -- First component: (x + ε' • δx) t.
                have : DifferentiableAt ℝ (fun ε' => x t + ε' • δx t) ε := by
                  refine DifferentiableAt.add (differentiableAt_const (x t)) ?_
                  have h_id : DifferentiableAt ℝ (fun ε' : ℝ => ε') ε := differentiableAt_id
                  exact DifferentiableAt.smul_const h_id (δx t)
                exact this
              · -- Second component: (u + ε' • δu) t.
                have : DifferentiableAt ℝ (fun ε' => u t + ε' • δu t) ε := by
                  refine DifferentiableAt.add (differentiableAt_const (u t)) ?_
                  have h_id : DifferentiableAt ℝ (fun ε' : ℝ => ε') ε := differentiableAt_id
                  exact DifferentiableAt.smul_const h_id (δu t)
                exact this
              · -- Third component: constant function.
                exact differentiableAt_const (fun _ => t)
            have h_three_pasteFin_diff : DifferentiableAt ℝ (fun (v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin 1 → ℝ)) => Three_pasteFin v.1 v.2.1 v.2.2) (F ε) := by
              rw [differentiableAt_pi]
              intro i
              dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
              split_ifs
              · -- Project the first block (x).
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨i, ‹_›⟩
                let fst_map := ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ))
                exact (proj_i.comp fst_map).differentiableAt
              · -- Project the second block (u).
                rename_i h_not_lt
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ⟨i - n, by omega⟩
                let fst_snd := (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin 1 → ℝ)).comp
                               (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ)))
                exact (proj_i.comp fst_snd).differentiableAt
              · -- Project the third block (t).
                rename_i h_not_lt_nm
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) ⟨i - (n + m), by omega⟩
                let snd_snd := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin 1 → ℝ)).comp
                               (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ)))
                exact (proj_i.comp snd_snd).differentiableAt
            exact DifferentiableAt.comp ε h_three_pasteFin_diff hF_diff
          have hB_diff : DifferentiableAt ℝ B ε := by
            dsimp [B]
            refine DifferentiableAt.add (differentiableAt_const (p t)) ?_
            exact DifferentiableAt.smul_const differentiableAt_id (δp t)
          have hC_diff : DifferentiableAt ℝ C ε := by
            have h_eq : C = fun ε' => deriv x t + ε' • deriv δx t := by
              ext ε' i
              dsimp [C]
              calc
                deriv (x + ε' • δx) t i = (deriv (x + ε' • δx) t) i := rfl
                _ = (deriv x t + ε' • deriv δx t) i := by rw [h_deriv_add' ε' t]
            rw [h_eq]
            refine DifferentiableAt.add (differentiableAt_const (deriv x t)) ?_
            exact DifferentiableAt.smul_const differentiableAt_id (deriv δx t)
          have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by norm_num)
          have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by norm_num)
          -- L ε t = g(A(ε)) + B(ε) • (f(A(ε)) - C(ε)); prove differentiability of each term.
          have hg_diff : DifferentiableAt ℝ (fun ε' => g (A ε')) ε :=
            hg_diff.differentiableAt.comp ε hA_diff
          have hf_diff : DifferentiableAt ℝ (fun ε' => f (A ε')) ε :=
            hf_diff.differentiableAt.comp ε hA_diff
          have h_sub_diff : DifferentiableAt ℝ (fun ε' => f (A ε') - C ε') ε :=
            DifferentiableAt.sub hf_diff hC_diff
          have h_dot_diff : DifferentiableAt ℝ (fun ε' => B ε' ⬝ᵥ (f (A ε') - C ε')) ε := by
            simp_rw [dotProduct]
            refine differentiableAt_finSum_apply _ ε (fun i => ?_)
            have h1 : DifferentiableAt ℝ (fun ε' => B ε' i) ε := by
              dsimp [B]
              exact differentiableAt_const (p t i) |>.add (differentiableAt_id.mul_const _)
            have h2 : DifferentiableAt ℝ (fun ε' => (f (A ε') - C ε') i) ε := by
              let proj_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
              have h_proj : DifferentiableAt ℝ proj_i (f (A ε) - C ε) :=
                proj_i.differentiable.differentiableAt
              exact DifferentiableAt.comp ε h_proj h_sub_diff
            exact DifferentiableAt.mul h1 h2
          -- L is a sum of differentiable functions.
          exact DifferentiableAt.add hg_diff h_dot_diff
        exact h_L_diff.hasDerivAt
      exact h_L_has_deriv
    · -- When t ∉ Set.Icc t0 tf.
      simp only [ht, ite_false]
      exact hasDerivAt_const ε (0 : ℝ)

  -- Verify the hypotheses for differentiation under the integral.
  have hF_meas' : ∀ᶠ (ε : ℝ) in 𝓝 0, AEStronglyMeasurable (L' ε) volume := by
    filter_upwards with ε
    exact (h_meas ε).aestronglyMeasurable
  have hF_int : Integrable (L' 0) := by
    exact Integrable.mono' h_bound_int (h_meas 0).aestronglyMeasurable h_bound0_L'
  have hF'_aemeas : AEStronglyMeasurable (F' 0) volume := by
    have hF'_meas: Measurable (F' 0) := by
      simp [hF'_def]
      refine Measurable.ite measurableSet_Icc ?_ measurable_const
      apply Continuous.measurable
      exact h_cont_L_at0_deriv
    exact hF'_meas.aestronglyMeasurable
  have h_bound' : ∀ᵐ (t : ℝ), ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F' ε t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    intro ε hε
    exact (ht ε hε).right
  -- Apply dominated differentiation under the integral: hasDerivAt_integral_of_dominated_loc_of_deriv_le.
  have h_has_deriv : HasDerivAt (fun ε => ∫ t, L' ε t) (∫ t, F' 0 t) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 (by norm_num)) hF_meas' hF_int hF'_aemeas h_bound'
      h_bound_int h_diff_neigh).2

  -- Relate the integral of the derivative of L to the derivative of Fnm_J_aug_fun.
  have h_int_L'_eq : (fun ε => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) =
                     (fun ε => ∫ t, L' ε t) := by
    ext ε
    unfold Fnm_J_aug_fun
    calc
      ∫ t in t0..tf, g (xut (x + ε • δx) (u + ε • δu) t) +
        (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)
      = ∫ t in t0..tf, L ε t := by simp [hL_def]
    _ = ∫ t, L' ε t := by
      have h_int_L_eq : ∫ t : ℝ, L' ε t = ∫ t in t0..tf, L ε t := by
        calc
          ∫ t : ℝ, L' ε t = ∫ t : ℝ, (if t ∈ Set.Icc t0 tf then L ε t else 0) := by rw [hL'_def]
          _ = ∫ t : ℝ, Set.indicator (Set.Icc t0 tf) (L ε) t := by
            congr with t
            simp [Set.indicator_apply]
          _ = ∫ t in Set.Icc t0 tf, L ε t := integral_indicator measurableSet_Icc
          _ = ∫ t in t0..tf, L ε t := by
            rw [intervalIntegral.integral_of_le (le_of_lt h_time)]
            rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc t0 tf))]
            let msIcc : MeasurableSet (Set.Icc t0 tf) := measurableSet_Icc
            have h_ae_eq : ∀ᵐ t, t ∈ Set.Ioc t0 tf ↔ t ∈ Set.Icc t0 tf := by
              rw [MeasureTheory.ae_iff]
              have h_bad_eq : {t | ¬(t ∈ Set.Ioc t0 tf ↔ t ∈ Set.Icc t0 tf)} ⊆ {t0} := by
                intro t ht
                simp only [Set.mem_setOf_eq, not_iff, Set.mem_Ioc, Set.mem_Icc] at ht
                have h_t_diff : t ∈ Set.Icc t0 tf ∧ t ∉ Set.Ioc t0 tf := by
                  have h_subset : t ∈ Set.Ioc t0 tf → t ∈ Set.Icc t0 tf :=
                    fun h => Set.Ioc_subset_Icc_self h
                  tauto
                rcases h_t_diff with ⟨h_in_cc, h_not_in_oc⟩
                have h_eq_t : t = t0 := by
                  simp [Set.mem_Ioc, not_and] at h_not_in_oc
                  have h_not_lt : ¬ t0 < t := by
                    intro h_lt
                    have : tf < t := h_not_in_oc h_lt
                    linarith [this, h_in_cc.2]
                  linarith [h_in_cc.1]
                rw [h_eq_t]
                exact Set.mem_singleton t0
              apply measure_mono_null h_bad_eq (measure_singleton t0)
            rw [← integral_indicator msIcc]
            apply integral_congr_ae
            filter_upwards [h_ae_eq] with t ht
            simp [Set.indicator_apply, ht]
      rw [←h_int_L_eq]
  rw [h_int_L'_eq]
  exact h_has_deriv.differentiableAt


-----------------------------------------------------------------------------
-- ---------------- Minimal optimal control under strong additional assumptions ----------------
-- Define an optimal solution.
def IsOptimalSolution (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  IsAdmissibleSolution t0 tf x0 xf f x u ∧
  ∀ (x' : ℝ → Fin n → ℝ) (u' : ℝ → Fin m → ℝ),
    IsAdmissibleSolution t0 tf x0 xf f x' u' →
    Fnm_J_u_Lagrange t0 tf g x' u' ≥ Fnm_J_u_Lagrange t0 tf g x u

-- Prove that the derivative vanishes at a local minimizer.
-- By Fermat's theorem, a function differentiable at a local extremum x0 has derivative zero there.
theorem deriv_eq_zero_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
  (h_min : IsLocalMin f x₀) (h_diff : DifferentiableAt ℝ f x₀) :
  deriv f x₀ = 0 := by
  have h_deriv : HasDerivAt f (deriv f x₀) x₀ :=
    DifferentiableAt.hasDerivAt h_diff
  have h_zero : deriv f x₀ = 0 := by
    by_contra! H
    have : 0 < ‖deriv f x₀‖ := by
      exact norm_pos_iff.mpr H
    have h_zero : deriv f x₀ = 0 := h_min.deriv_eq_zero
    contradiction
  exact h_zero

-- Prove differentiability of the original performance index.
theorem Fnm_J_u_Lagrange_differentiable_at_0
    (t0 tf : ℝ) (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (hg_smooth : ContDiff ℝ 1 g)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ)
    (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u)
    (hδx_smooth : ContDiff ℝ 1 δx)
    (hδu_smooth : ContDiff ℝ 1 δu)
    (h_time : t0 < tf) :
    DifferentiableAt ℝ (fun ε : ℝ => Fnm_J_u_Lagrange t0 tf g (x + ε • δx) (u + ε • δu)) 0 := by
  -- Define the zero function.
  let f_zero : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ) := fun _ => 0
  let p_zero : ℝ → Fin n → ℝ := fun _ => 0
  let δp_zero : ℝ → Fin n → ℝ := fun _ => 0
  -- Prove that these functions are C¹.
  have hf_zero_smooth : ContDiff ℝ 1 f_zero := contDiff_const
  have hp_zero_smooth : ContDiff ℝ 1 p_zero := contDiff_const
  have hδp_zero_smooth : ContDiff ℝ 1 δp_zero := contDiff_const
  -- Apply Fnm_J_aug_fun_differentiable_at_0.
  have h_diff_aug : DifferentiableAt ℝ
      (fun ε : ℝ => Fnm_J_aug_fun t0 tf f_zero g (x + ε • δx) (u + ε • δu) (p_zero + ε • δp_zero)) 0 :=
    Fnm_J_aug_fun_differentiable_at_0 t0 tf f_zero g x u p_zero δx δu δp_zero h_time
      hf_zero_smooth hg_smooth hx_smooth hu_smooth hp_zero_smooth hδx_smooth hδu_smooth hδp_zero_smooth
  -- Show that Fnm_J_aug_fun with f_zero and p_zero equals Fnm_J_u_Lagrange.
  have h_eq : (fun ε : ℝ => Fnm_J_aug_fun t0 tf f_zero g (x + ε • δx) (u + ε • δu) (p_zero + ε • δp_zero)) =
              (fun ε : ℝ => Fnm_J_u_Lagrange t0 tf g (x + ε • δx) (u + ε • δu)) := by
    ext ε
    simp [Fnm_J_aug_fun, Fnm_J_u_Lagrange, f_zero, p_zero, δp_zero, dotProduct, Finset.sum_const_zero]
  rwa [h_eq] at h_diff_aug

theorem exists_costate_vec_for_optimal_solution_dynamics
    (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
    (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
    (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hg_smooth : ContDiff ℝ 1 g)
    (hx_smooth : ContDiff ℝ 1 x)
    (hu_smooth : ContDiff ℝ 1 u)
    (h_time : t0 < tf)
    (h_optimal : IsOptimalSolution t0 tf x0 xf f g x u)
    -- Assume variations preserve the dynamics equation.
    (h_variation_preserves_dynamics : ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (ε : ℝ),
        ContDiff ℝ 1 δx → ContDiff ℝ 1 δu → δx t0 = 0 → δx tf = 0 →
        IsAdmissibleSolution t0 tf x0 xf f (x + ε • δx) (u + ε • δu)) :
    ∃ p, ContDiff ℝ 1 p ∧
      ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
       ContDiff ℝ 1 δx → δx t0 = 0 → δx tf = 0 →
       ContDiff ℝ 1 δu → ContDiff ℝ 1 δp →
       deriv (fun (ε:ℝ) => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0 := by
  -- Construct p(t) = 0.
  let p : ℝ → Fin n → ℝ := fun _ => 0
  have hp_cont : ContDiff ℝ 1 p := contDiff_const
  refine ⟨p, hp_cont, ?_⟩
  intro δx δu δp hδx_cont hδx_t0 hδx_tf hδu_cont hδp_cont
  -- With p=0, the augmented functional reduces to the original performance index.
  have h_simplify : (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp))
      = (fun ε : ℝ => Fnm_J_u_Lagrange t0 tf g (x + ε • δx) (u + ε • δu)) := by
    ext ε
    simp [Fnm_J_aug_fun, Fnm_J_u_Lagrange, p]
    have h_admissible_ε : IsAdmissibleSolution t0 tf x0 xf f (x + ε • δx) (u + ε • δu) :=
      h_variation_preserves_dynamics δx δu ε hδx_cont hδu_cont hδx_t0 hδx_tf
    rcases h_admissible_ε with ⟨h_init, h_term, h_dyn⟩
    have h_dyn_eq : ∀ t, t0 ≤ t → t ≤ tf → f (xut (x + ε • δx) (u + ε • δu) t) = deriv (x + ε • δx) t := by
      intro t ht_lower ht_upper
      exact (h_dyn t ht_lower ht_upper).symm
    calc
      ∫ t in t0..tf, g (xut (x + ε • δx) (u + ε • δu) t) + (ε * δp t ⬝ᵥ f (xut (x + ε • δx) (u + ε • δu) t) - ε * δp t ⬝ᵥ deriv (x + ε • δx) t) =
      ∫ t in t0..tf, g (xut (x + ε • δx) (u + ε • δu) t) + ε * δp t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [dotProduct_sub]
        ring_nf
      _ = ∫ t in t0..tf, g (xut (x + ε • δx) (u + ε • δu) t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have hmin : min t0 tf = t0 := min_eq_left (by linarith)
        have hmax : max t0 tf = tf := max_eq_right (by linarith)
        have : f (xut (x + ε • δx) (u + ε • δu) t) = deriv (x + ε • δx) t :=
          h_dyn_eq t (by linarith [ht.1]) (by linarith [ht.2])
        simp [this]
  rw [h_simplify]
  -- Show that the derivative of the original performance index is zero.
  have h_local_min : IsLocalMin (fun ε : ℝ => Fnm_J_u_Lagrange t0 tf g (x + ε • δx) (u + ε • δu)) 0 := by
    have h_ball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
    refine Filter.mem_of_superset h_ball ?_
    intro ε hε
    have h_abs_ε : ‖ε‖ < 1 := by
      rwa [Metric.mem_ball, dist_zero_right] at hε
    -- Use the hypothesis that variations preserve the dynamics equation.
    have h_admissible_ε := h_variation_preserves_dynamics δx δu ε hδx_cont hδu_cont hδx_t0 hδx_tf
    -- By the optimality condition.
    have h_opt := h_optimal.2 (x + ε • δx) (u + ε • δu) h_admissible_ε
    simpa using h_opt
  -- Use local minimality to establish a zero derivative.
  exact deriv_eq_zero_of_isLocalMin h_local_min
    (Fnm_J_u_Lagrange_differentiable_at_0 t0 tf g hg_smooth x u δx δu hx_smooth hu_smooth hδx_cont hδu_cont h_time)

-- Derive the necessary conditions under the hypothesis that variations preserve the dynamics equation.
theorem simplest_optimal_control_necessary_condition_over_strong_condition
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
  -- Assume f and g are continuously differentiable (C¹).
  (hf_smooth : ContDiff ℝ 1 f)
  (hg_smooth : ContDiff ℝ 1 g)
  -- Given an admissible solution (x, u).
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f x u)
  -- Assume that the state and control trajectories are C¹.
  (hx_smooth : ContDiff ℝ 1 x)
  (hu_smooth : ContDiff ℝ 1 u)
  (h_time : t0 < tf) -- Ensure that the interval is nonempty and nondegenerate.
  -- Assume (x, u) is optimal.
  (h_optimal : IsOptimalSolution t0 tf x0 xf f g x u)
  -- Add the assumption that variations preserve the dynamics equation.
  (h_variation_preserves_dynamics : ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (ε : ℝ),
    ContDiff ℝ 1 δx → ContDiff ℝ 1 δu → δx t0 = 0 → δx tf = 0 →
    IsAdmissibleSolution t0 tf x0 xf f (x + ε • δx) (u + ε • δu)) :
  -- Conclusion: there exists a costate p with zero variation satisfying the Hamiltonian canonical equations.
  ∃ (p : ℝ → Fin n → ℝ),
    ContDiff ℝ 1 p ∧
    (∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
      IsVariationBoundry n m t0 tf δx δu δp →
      HasGateauxVariation f g t0 tf x0 xf x u p δx δu δp) ∧
    (∀ t, t ∈ Set.Icc t0 tf → optimal_control_hamilton_canonical_equations f g x u p t) := by
  -- Proof outline:
  -- 1. Construct the costate p.
  -- 2. Prove that the Gâteaux variation vanishes.
  -- 3. Derive the canonical equations from the zero Gâteaux variation.

  -- Extract boundary conditions and dynamics from h_admissible.
  have hx0 : x t0 = x0 := h_admissible.1
  have hxf : x tf = xf := h_admissible.2.1
  have h_dynamics : ∀ t, t0 ≤ t → t ≤ tf → deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) := h_admissible.2.2

  -- Step 1: construct the costate p.
  -- Use the optimality hypothesis and the multiplier argument to obtain zero variation of the augmented functional under the stated assumptions.
  have h_lagrange : ∃ (p : ℝ → Fin n → ℝ),
    ContDiff ℝ 1 p ∧
    (∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
    ContDiff ℝ 1 δx → δx t0 = 0 → δx tf = 0 → ContDiff ℝ 1 δu → ContDiff ℝ 1 δp →
    deriv (fun ε : ℝ =>
      Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0) := by
    -- Apply the Lagrange multiplier argument to the functional extremum problem.
    exact exists_costate_vec_for_optimal_solution_dynamics t0 tf x0 xf f g x u hg_smooth hx_smooth hu_smooth h_time h_optimal h_variation_preserves_dynamics
  rcases h_lagrange with ⟨p, hp_smooth, h_lagrange_eq⟩

  -- Step 2: prove zero Gâteaux variation.
  have h_gateaux : ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
    IsVariationBoundry n m t0 tf δx δu δp → HasGateauxVariation f g t0 tf x0 xf x u p δx δu δp := by
    intro δx δu δp h_variation
    -- Extract conditions from h_variation.
    have hδx0 : δx t0 = 0 := h_variation.1
    have hδxf : δx tf = 0 := h_variation.2.1
    have hδx_smooth : ContDiff ℝ 1 δx := h_variation.2.2.1
    have hδu_smooth : ContDiff ℝ 1 δu := h_variation.2.2.2.1
    have hδp_smooth : ContDiff ℝ 1 δp := h_variation.2.2.2.2
    have hδx_contdiff : ∀ t, DifferentiableAt ℝ δx t := by
      intro t
      exact hδx_smooth.differentiable one_ne_zero |>.differentiableAt
    have hδu_contdiff : ∀ t, DifferentiableAt ℝ δu t := by
      intro t
      exact hδu_smooth.differentiable one_ne_zero |>.differentiableAt
    have hδp_contdiff : ∀ t, DifferentiableAt ℝ δp t := by
      intro t
      exact hδp_smooth.differentiable one_ne_zero |>.differentiableAt
    -- Use h_lagrange_eq and the properties of the variations.
    have h_cont_δx : ContinuousOn δx (Set.Icc t0 tf) := by
      intro t ht
      exact (hδx_contdiff t).continuousAt.continuousWithinAt
    have h_cont_δu : ContinuousOn δu (Set.Icc t0 tf) := by
      intro t ht
      exact (hδu_contdiff t).continuousAt.continuousWithinAt
    have h_cont_δp : ContinuousOn δp (Set.Icc t0 tf) := by
      intro t ht
      exact (hδp_contdiff t).continuousAt.continuousWithinAt
    have hderiv_x_cont : Continuous (deriv x) := by
      exact hx_smooth.continuous_deriv (le_refl 1)
    have hderiv_δx_cont : Continuous (deriv δx) := by
      exact hδx_smooth.continuous_deriv (le_refl 1)
    have hx_cont : Continuous x := hx_smooth.continuous
    have hu_cont : Continuous u := hu_smooth.continuous
    have hp_cont : Continuous p := hp_smooth.continuous
    have hδx_cont : Continuous δx := hδx_smooth.continuous
    have hδu_cont : Continuous δu := hδu_smooth.continuous
    have hδp_cont : Continuous δp := hδp_smooth.continuous
    have hf_cont : Continuous f := hf_smooth.continuous
    have hg_cont : Continuous g := hg_smooth.continuous

    -- Apply the multiplier condition.
    have h_deriv_zero : deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0 :=
      h_lagrange_eq δx δu δp hδx_smooth hδx0 hδxf hδu_smooth hδp_smooth

    have h_deriv_add: ∀ (ε: ℝ), deriv (x + ε • δx) = deriv x + ε • deriv δx := by
      intro ε
      ext t k
      have hx_diffat : DifferentiableAt ℝ x t := by
        exact hx_smooth.differentiable one_ne_zero t
      have hx_diff : DifferentiableAt ℝ (fun t' => x t' k) t := by
        let h_x_diff := (hx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := x t)
        exact h_proj_diff.comp t h_x_diff
      have hδx_diff : DifferentiableAt ℝ (fun t' => δx t' k) t := by
        let h_dx_diff := (hδx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := δx t)
        exact h_proj_diff.comp t h_dx_diff
      have h_vec_eq : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
        exact deriv_fun_add_const_smul x δx ε t hx_diffat (hδx_contdiff t)
      rw [h_vec_eq]
      simp only [Pi.add_apply, Pi.smul_apply]
    have h_deriv_add' : ∀ (ε : ℝ) (t : ℝ), deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
      intro ε t
      rw [h_deriv_add ε, Pi.add_apply, Pi.smul_apply]

    -- Key lemma Fnm_J_aug_fun_differentiable_at_0: differentiability at ε=0 and the difference-quotient limit.
    -- Use dominated differentiation under the integral to justify exchanging integration and differentiation for the augmented functional.
    have h_diff_at_zero : DifferentiableAt ℝ (fun ε : ℝ =>
      Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 := by
      exact Fnm_J_aug_fun_differentiable_at_0 t0 tf f g x u p δx δu δp h_time
        hf_smooth hg_smooth hx_smooth hu_smooth hp_smooth hδx_smooth hδu_smooth hδp_smooth

    -- Relate the derivative to the limit using differentiability.
    have h_has_deriv_at : HasDerivAt (fun ε : ℝ =>
      Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp))
      (deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0) 0 :=
      h_diff_at_zero.hasDerivAt
    rw [h_deriv_zero] at h_has_deriv_at
    -- Use the limit characterization of HasDerivAt.
    have h_tendsto_slope : Tendsto (fun ε : ℝ =>
      (Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp) -
       Fnm_J_aug_fun t0 tf f g x u p) / ε) (𝓝[≠] 0) (𝓝 0) := by
      rw [hasDerivAt_iff_tendsto] at h_has_deriv_at
      simp only [zero_smul, smul_zero, add_zero, sub_zero] at h_has_deriv_at
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [ div_eq_inv_mul]
      simp only [norm_mul, norm_inv]
      apply h_has_deriv_at.mono_left
      exact nhdsWithin_le_nhds
    -- The boundary conditions hold for every step because δ.δx vanishes at the endpoints.
    have h_boundary_set : {t : ℝ | (x + t • δx) t0 = x0 ∧ (x + t • δx) tf = xf} = Set.univ := by
      ext t
      constructor
      · intro _; trivial
      · intro _
        constructor
        · simp [hx0, hδx0]
        · simp [hxf, hδxf]
    apply Filter.Tendsto.mono_left h_tendsto_slope
    exact inf_le_left

  -- Step 3: derive the canonical equations from zero Gâteaux variation.
  have h_equations : ∀ t ∈ Set.Icc t0 tf,
    optimal_control_hamilton_canonical_equations f g x u p t := by
    intro t ht
    -- 3.1. Control equation.
    have control_eq : ∀ k : Fin m, grad_H_u' f g (x t) (u t) (p t) t k = 0 := by
      intro k
      -- Invoke grad_H_u'_component_continuous_on.
      have h_cont : ContinuousOn (fun s => grad_H_u' f g (x s) (u s) (p s) s k) (Set.Icc t0 tf) :=
        grad_H_u'_component_continuous_on m n t0 tf f g x u p hf_smooth hg_smooth hx_smooth hu_smooth hp_smooth k
      -- Prove ∫ (grad_H_u' ...) * ψ = 0 for every smooth test function ψ in the stated class.
      have h_integral_zero : ∀ (ψ : ℝ → ℝ),
        Continuous ψ → Continuous (deriv ψ) → Differentiable ℝ ψ → (ψ t0 = 0 ∧ ψ tf = 0) →
        ∫ s in t0..tf, (grad_H_u' f g (x s) (u s) (p s) s k) * ψ s = 0 := by
        intro ψ hψ_cont hψ_deriv_cont hψ_diff hψ_bd
        -- Construct δu = ψ(s) * e_k, with e_k the k-th basis vector.
        let e_k : Fin m → ℝ := fun j => if j = k then 1 else 0
        let δu : ℝ → Fin m → ℝ := fun s => ψ s • e_k
        let δx_zero : ℝ → Fin n → ℝ := fun _ => 0
        let δp_zero : ℝ → Fin n → ℝ := fun _ => 0
        have h_psi_smooth : ContDiff ℝ 1 ψ := by
          rw [contDiff_one_iff_deriv]
          exact ⟨hψ_diff, hψ_deriv_cont⟩
        -- Verify the variation boundary conditions.
        have h_variation : IsVariationBoundry n m t0 tf δx_zero δu δp_zero := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [δx_zero]  -- δx_zero t0 = 0
          · simp [δx_zero]  -- δx_zero tf = 0
          · simp [δx_zero, contDiff_const]
          · simp [δu]
            change ContDiff ℝ 1 (ψ • fun _ : ℝ => e_k)
            exact h_psi_smooth.smul contDiff_const
          · simp [δp_zero, contDiff_const]
        -- Apply the Lagrange multiplier condition to obtain a zero derivative.
        have h_deriv_zero : deriv (fun ε : ℝ =>
            Fnm_J_aug_fun t0 tf f g (x + ε • δx_zero) (u + ε • δu) (p + ε • δp_zero)) 0 = 0 :=
          h_lagrange_eq δx_zero δu δp_zero
            (contDiff_const)  -- Verify continuity of the zero state variation.
            (by simp [δx_zero])   -- δx_zero t0 = 0
            (by simp [δx_zero])   -- δx_zero tf = 0
            (by refine h_psi_smooth.smul contDiff_const)   -- Verify continuity of the control variation.
            (contDiff_const)  -- Verify continuity of the zero costate variation.

        -- For this variation the derivative equals ∫ (grad_H_u' ...) * ψ.
        have h_deriv_expr : deriv (fun ε : ℝ =>
            Fnm_J_aug_fun t0 tf f g (x + ε • δx_zero) (u + ε • δu) (p + ε • δp_zero)) 0 =
            ∫ s in t0..tf, grad_H_u' f g (x s) (u s) (p s) s k * ψ s := by
          let δx := fun (_ : ℝ) => (0 : Fin n → ℝ)
          let δp := fun (_ : ℝ) => (0 : Fin n → ℝ)
          have hψ_t0' : ψ t0 = 0 := hψ_bd.1
          have hψ_tf' : ψ tf = 0 := hψ_bd.2
          have hδx_eq' : δx = fun (_ : ℝ) => 0 := rfl
          have hδu_eq' : δu = fun s => ψ s • (fun j => if j = k then (1 : ℝ) else 0) := rfl
          have hδp_eq' : δp = fun (_ : ℝ) => 0 := rfl
          have hψ_smooth' : ContDiff ℝ 1 ψ := by
            rw [contDiff_one_iff_deriv]
            constructor
            · exact hψ_diff
            · exact hψ_deriv_cont
          have hδx_smooth : ∀ t, DifferentiableAt ℝ δx t := by
            intro t
            rw [hδx_eq']
            exact differentiableAt_const _
          -- Invoke grad_H_u'_deriv_integral_swap.
          apply grad_H_u'_deriv_integral_swap t0 tf f g x u p δx δu δp
            hx_smooth hu_smooth hp_smooth hδx_smooth hf_smooth hg_smooth
            h_time k ψ hψ_smooth' hδx_eq' hδu_eq' hδp_eq'
        rw [h_deriv_expr] at h_deriv_zero
        exact h_deriv_zero
      -- Apply the fundamental lemma variation_fundamental_lemma_LT_closed_interval.
      have h_pointwise : ∀ t ∈ Set.Icc t0 tf, grad_H_u' f g (x t) (u t) (p t) t k = 0 :=
        variation_fundamental_lemma_LT_closed_interval t0 tf h_time
          (fun s => grad_H_u' f g (x s) (u s) (p s) s k) h_cont h_integral_zero
      exact h_pointwise t ht
    -- 3.2. Prove the state equation.
    have state_eq : ∀ k : Fin n, state_equation_fixed f g x u p t k := by
      intro k
      have h_vec_eq : deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) :=
        h_dynamics t ht.1 ht.2
      have h_diff_x : DifferentiableAt ℝ x t := by
        exact hx_smooth.differentiable one_ne_zero t
      unfold state_equation_fixed
      calc
        deriv (fun s => x s k) t = (deriv x t) k := by
          exact deriv_component_eq x t k h_diff_x
        _ = (f (Three_pasteFin (x t) (u t) (fun _ => t))) k := by rw [h_vec_eq]
        _ = grad_H_p' f g (x t) (u t) (p t) t k := by rw [grad_H_p_equals_f f g (x t) (u t) (p t) t]
    -- 3.3. Prove the costate equation.
    have costate_eq : ∀ k : Fin n, costate_equation_fixed f g x u p t k := by
      intro k
      set φ : ℝ → ℝ := fun s => grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s with hφ_def
      -- Prove continuity of φ on [t0,tf].
      have hφ_cont : ContinuousOn φ (Set.Icc t0 tf) := by
        --rw [hφ_def]
        --apply ContinuousOn.add
        refine ContinuousOn.add ?_ ?_
        · -- Continuity of the grad_H_x' term.
          have h_grad_cont : ContinuousOn (fun s => grad_H_x' f g (x s) (u s) (p s) s k) (Set.Icc t0 tf) := by
            -- Define the intermediate function Ψ: s ↦ (sol.x s, sol.u s, p s, s).
            let Ψ : ℝ → Fin (n + m + n + 1) → ℝ := fun s => xupt (x s) (u s) (p s) s
            -- Prove continuity of Ψ on [t0,tf].
            have hΨ_cont : ContinuousOn Ψ (Set.Icc t0 tf) := by
              intro s hs
              refine ContinuousAt.continuousWithinAt ?_
              unfold Ψ xupt Four_pasteFin
              -- Prove continuity of the four-component concatenation function.
              -- First prove continuity of each component at s.
              have hx_cont_at : ContinuousAt x s :=
                hx_smooth.continuous.continuousAt
              have hu_cont_at : ContinuousAt u s :=
                hu_smooth.continuous.continuousAt
              have hp_cont_at : ContinuousAt p s :=
                hp_smooth.continuous.continuousAt
              have ht_cont : ContinuousAt id s := continuous_id.continuousAt
              rw [continuousAt_pi]
              intro i
              dsimp [Three_pasteFin_fstsnd_trd, pasteFin]
              split_ifs
              · -- Branch 1: i < n (state x).
                rw [continuousAt_pi] at hx_cont_at
                exact hx_cont_at _
              · -- Branch 2: n ≤ i < n + m (control u).
                rw [continuousAt_pi] at hu_cont_at
                exact hu_cont_at _
              · -- Branch 3: n + m ≤ i < n + m + n (costate p).
                rw [continuousAt_pi] at hp_cont_at
                exact hp_cont_at _
              · -- Branch 4: i ≥ ... (time t).
                exact continuousAt_id
            -- Define the functional form of grad_H_x'.
            let grad_func : (Fin (n + m + n + 1) → ℝ) → ℝ :=
              fun vt => grad_H_x' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k
            -- Use the C¹ assumptions on f and g to establish continuity of grad_H_x' via the gradient-continuity result.
            have h_grad_func_cont : Continuous grad_func := by
              exact grad_H_x'_func_continuous n m f g hf_smooth hg_smooth k
            -- Show that the target function equals the composite function.
            convert h_grad_func_cont.comp_continuousOn hΨ_cont
            dsimp [grad_func, Ψ, xupt]
            simp [get_state', get_control', get_costate', get_time']
            simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                  Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
          exact h_grad_cont
        · -- Continuity of the deriv(p k) term.
          have h_deriv_p_cont : ContinuousOn (fun s => deriv (fun τ => p τ k) s) (Set.Icc t0 tf) := by
            -- Since p is C¹, its derivative is continuous.
            have h_diff_pk : ContDiff ℝ 1 (fun s => p s k) := by
              let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
              exact proj.contDiff.comp hp_smooth
            rw [contDiff_one_iff_deriv] at h_diff_pk
            exact h_diff_pk.2.continuousOn
          exact h_deriv_p_cont
      -- Step 2: for every C¹ test function η with η(t0)=η(tf)=0, prove ∫_{t0}^{tf} φ(s)η(s) ds = 0.
      have h_integral_zero : ∀ (η : ℝ → ℝ),
        Continuous η → Continuous (deriv η) → Differentiable ℝ η → (η t0 = 0 ∧ η tf = 0) →
        ∫ s in t0..tf, φ s * η s = 0 := by
        intro η hη_cont hη_deriv_cont hη_diff hη_bd
        -- Construct the variation δx = η(s) * e_k.
        let δx : ℝ → Fin n → ℝ := fun s => η s • (fun j => if j = k then (1 : ℝ) else 0)
        have hδx_contdiff : ContDiff ℝ 1 δx := by
          have h_eta_smooth : ContDiff ℝ 1 η := by
            rw [contDiff_one_iff_deriv]
            exact ⟨hη_diff, hη_deriv_cont⟩
          apply ContDiff.smul h_eta_smooth contDiff_const
        have hδx0 : δx t0 = 0 := by
          simp [δx, hη_bd.1]
        have hδxf : δx tf = 0 := by
          simp [δx, hη_bd.2]
        -- Set δu and δp to zero.
        let δu : ℝ → Fin m → ℝ := fun _ => 0
        let δp : ℝ → Fin n → ℝ := fun _ => 0
        have hδu_contdiff : ContDiff ℝ 1 δu := contDiff_const
        have hδp_contdiff : ContDiff ℝ 1 δp := contDiff_const
        -- Apply the Lagrange multiplier condition.
        have h_deriv_zero : deriv (fun ε : ℝ =>
          Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0 :=
          h_lagrange_eq δx δu δp hδx_contdiff hδx0 hδxf hδu_contdiff hδp_contdiff
        -- Key step: identify the differentiated integrand with the Euler–Lagrange-type expression.
        have h_calc : deriv (fun ε : ℝ =>
          Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
          ∫ s in t0..tf, φ s * η s := by
          have hη_t0' : η t0 = 0 := hη_bd.1
          have hη_tf' : η tf = 0 := hη_bd.2
          have hδx_eq' : δx = fun s => η s • (fun j => if j = k then (1 : ℝ) else 0) := rfl
          have hδu_eq' : δu = fun _ => 0 := rfl
          have hδp_eq' : δp = fun _ => 0 := rfl
          have hη_smooth' : ContDiff ℝ 1 η := by
            rw [contDiff_one_iff_deriv]
            constructor
            · exact hη_diff
            · exact hη_deriv_cont
          have hδx_smooth : ∀ t, DifferentiableAt ℝ δx t := by
            intro t
            rw [hδx_eq']
            apply DifferentiableAt.smul_const
            exact hη_smooth'.differentiable one_ne_zero t
          have H := grad_H_x'_deriv_integral_swap t0 tf f g x u p δx δu δp
                    hx_smooth hu_smooth hp_smooth
                    hδx_smooth hf_smooth hg_smooth h_time
                    k η hη_smooth' hη_t0' hη_tf' hδx_eq' hδu_eq' hδp_eq'
          rw [H] at h_deriv_zero
          have h_right_eq : (∫ s in t0..tf, (grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s) * η s) =
                             ∫ s in t0..tf, φ s * η s := by
            simp_rw [hφ_def]
          calc
            deriv (fun ε => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
            ∫ s in t0..tf, (grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s) * η s := H
            _ = ∫ s in t0..tf, φ s * η s := h_right_eq
        rw [h_calc] at h_deriv_zero
        exact h_deriv_zero
      -- Apply the fundamental lemma of the calculus of variations.
      have hφ_zero : ∀ s ∈ Set.Icc t0 tf, φ s = 0 :=
        variation_fundamental_lemma_LT_closed_interval t0 tf h_time φ hφ_cont h_integral_zero
      -- In particular, at point t.
      have hφ_t : φ t = 0 := hφ_zero t ht
      show deriv (fun s => p s k) t = -grad_H_x' f g (x t) (u t) (p t) t k
      dsimp [φ] at hφ_t
      linarith [hφ_t]
    exact ⟨control_eq, state_eq, costate_eq⟩
  -- Return the result.
  refine ⟨p, hp_smooth, h_gateaux, h_equations⟩

-------------------------------------------------------------------------------------------------------------------------
-- ---------------- Minimal optimal control under zero Gâteaux variation ----------------
-------------------------------------------------------------------------------------------------------------------------

/-- A zero Gâteaux variation implies the derivative condition for the specified variation. -/
theorem gateaux_eq_zero_implies_deriv_eq_zero
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f x u)
  (h_boundary : IsVariationBoundry n m t0 tf δx δu δp)
  (h_gateaux : HasGateauxVariation f g t0 tf x0 xf x u p δx δu δp) :
  deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0 := by
  -- Extract the endpoint conditions on δx.
  rcases h_boundary with ⟨hδx0, hδxf, hδx_cont, hδu_cont, hδp_cont⟩
  -- Extract the endpoint values of x.
  rcases h_admissible with ⟨hx0, hxf, h_dynamics⟩
  set F : ℝ → ℝ := fun ε => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp) with hF_def
  -- The set of steps preserving the endpoint conditions is all of ℝ.
  have h_set_eq_univ : {t : ℝ | (x + t • δx) t0 = x0 ∧ (x + t • δx) tf = xf} = Set.univ := by
    ext t
    constructor
    · intro _; trivial
    · intro _
      constructor
      · simp [hx0, hδx0]
      · simp [hxf, hδxf]
  unfold HasGateauxVariation at h_gateaux
  simp_rw [h_set_eq_univ] at h_gateaux
  have h_filter_eq : (𝓝[≠] (0 : ℝ)) ⊓ 𝓟 (Set.univ : Set ℝ) = 𝓝[≠] (0 : ℝ) := by
    simp
  rw [h_filter_eq] at h_gateaux
  have h_gateaux_F : Tendsto (fun t : ℝ => (F t - F 0) / t) (𝓝[≠] 0) (𝓝 0) := by
    simpa [F, hF_def] using h_gateaux
  have h_has_deriv_at : HasDerivAt F 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have : slope F 0 = fun x => (x - 0)⁻¹ • (F x - F 0) := rfl
    rw [this]
    simp_rw [sub_zero]
    have : (fun x : ℝ => x⁻¹ • (F x - F 0)) = (fun x : ℝ => (F x - F 0) / x) := by
      ext x
      rw [div_eq_mul_inv, mul_comm]
      rfl
    rw [this]
    exact h_gateaux_F
  exact h_has_deriv_at.deriv


-- Use stationarity to prove the necessary conditions for the minimal optimal control problem.
theorem simplest_optimal_control_problem_gateaux_eq_zero
  (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
  (h_time : t0 < tf) -- Ensure that the interval is nonempty and nondegenerate.
  -- Smoothness assumptions.
  (hf_smooth : ContDiff ℝ 1 f)
  (hg_smooth : ContDiff ℝ 1 g)
  -- The state and control trajectories are C¹.
  (hx_smooth : ContDiff ℝ 1 x)
  (hu_smooth : ContDiff ℝ 1 u)
  -- Given an admissible solution (x, u) satisfying dynamics and boundary conditions.
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f x u)
  /- -- Core hypothesis: a costate p exists for which all allowed variations of the augmented performance index have zero derivative.
  (h_lagrange_multiplier_exists :
    ∃ (p : ℝ → Fin n → ℝ),
      ContDiff ℝ 1 p ∧
      ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
        IsVariationBoundry n m t0 tf δx δu δp →
        deriv (fun (ε:ℝ) => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0) -/
  -- The first variation of the augmented performance index vanishes in every admissible direction.
  (h_stationary : ∃ (p : ℝ → Fin n → ℝ), ContDiff ℝ 1 p ∧
    ∀ (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ),
      IsVariationBoundry n m t0 tf δx δu δp →
      HasGateauxVariation f g t0 tf x0 xf x u p δx δu δp) :
  -- Conclusion: there exists a costate function p satisfying the conditions.
  ∃ (p : ℝ → Fin n → ℝ),
    ContDiff ℝ 1 p ∧
    (∀ t, t ∈ Set.Icc t0 tf → optimal_control_hamilton_canonical_equations f g x u p t) := by
  -- Step 1: obtain a costate p and its stationarity condition (zero Gâteaux variation).
  -- Use the given stationarity condition to obtain a multiplier p for which the augmented functional has zero variation.
  rcases h_stationary with ⟨p, hp_smooth, h_gateaux⟩
  refine ⟨p, hp_smooth, ?_⟩
  -- Obtain the time-interval conditions.
  intro t ht
  -- Extract state endpoint conditions and dynamics.
  have hx0 : x t0 = x0 := h_admissible.1
  have hxf : x tf = xf := h_admissible.2.1
  have h_dynamics : ∀ t, t0 ≤ t → t ≤ tf → deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) := h_admissible.2.2

  -- Step 2: derive the canonical equations from zero Gâteaux variation.
  have h_equations : ∀ t ∈ Set.Icc t0 tf,
    optimal_control_hamilton_canonical_equations f g x u p t := by
    intro t ht
    -- 3.1. Control equation.
    have control_eq : ∀ k : Fin m, grad_H_u' f g (x t) (u t) (p t) t k = 0 := by
      intro k
      -- Invoke grad_H_u'_component_continuous_on.
      have h_cont : ContinuousOn (fun s => grad_H_u' f g (x s) (u s) (p s) s k) (Set.Icc t0 tf) :=
        grad_H_u'_component_continuous_on m n t0 tf f g x u p hf_smooth hg_smooth hx_smooth hu_smooth hp_smooth k
      -- Prove ∫ (grad_H_u' ...) * ψ = 0 for every smooth test function ψ in the stated class.
      have h_integral_zero : ∀ (ψ : ℝ → ℝ),
        Continuous ψ → Continuous (deriv ψ) → Differentiable ℝ ψ → (ψ t0 = 0 ∧ ψ tf = 0) →
        ∫ s in t0..tf, (grad_H_u' f g (x s) (u s) (p s) s k) * ψ s = 0 := by
        intro ψ hψ_cont hψ_deriv_cont hψ_diff hψ_bd
        -- Construct δu = ψ(s) * e_k, with e_k the k-th basis vector.
        let e_k : Fin m → ℝ := fun j => if j = k then 1 else 0
        let δu : ℝ → Fin m → ℝ := fun s => ψ s • e_k
        let δx_zero : ℝ → Fin n → ℝ := fun _ => 0
        let δp_zero : ℝ → Fin n → ℝ := fun _ => 0
        have h_psi_smooth : ContDiff ℝ 1 ψ := by
          rw [contDiff_one_iff_deriv]
          exact ⟨hψ_diff, hψ_deriv_cont⟩
        -- Verify the variation boundary conditions.
        have h_variation : IsVariationBoundry n m t0 tf δx_zero δu δp_zero := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [δx_zero]  -- δx_zero t0 = 0
          · simp [δx_zero]  -- δx_zero tf = 0
          · simp [δx_zero, contDiff_const]
          · simp [δu]
            change ContDiff ℝ 1 (ψ • fun _ : ℝ => e_k)
            exact h_psi_smooth.smul contDiff_const
          · simp [δp_zero, contDiff_const]
        -- Use stationarity (zero Gâteaux variation) to obtain a zero derivative.
        have h_deriv_zero : deriv (fun ε : ℝ => Fnm_J_aug_fun t0 tf f g (x + ε • δx_zero) (u + ε • δu) (p + ε • δp_zero)) 0 = 0 := by
          have h_gateaux_instance := h_gateaux δx_zero δu δp_zero h_variation
          exact gateaux_eq_zero_implies_deriv_eq_zero f g t0 tf x0 xf x u p δx_zero δu δp_zero
            h_admissible h_variation h_gateaux_instance

        -- For this variation the derivative equals ∫ (grad_H_u' ...) * ψ.
        have h_deriv_expr : deriv (fun ε : ℝ =>
            Fnm_J_aug_fun t0 tf f g (x + ε • δx_zero) (u + ε • δu) (p + ε • δp_zero)) 0 =
            ∫ s in t0..tf, grad_H_u' f g (x s) (u s) (p s) s k * ψ s := by
          let δx := fun (_ : ℝ) => (0 : Fin n → ℝ)
          let δp := fun (_ : ℝ) => (0 : Fin n → ℝ)
          have hψ_t0' : ψ t0 = 0 := hψ_bd.1
          have hψ_tf' : ψ tf = 0 := hψ_bd.2
          have hδx_eq' : δx = fun (_ : ℝ) => 0 := rfl
          have hδu_eq' : δu = fun s => ψ s • (fun j => if j = k then (1 : ℝ) else 0) := rfl
          have hδp_eq' : δp = fun (_ : ℝ) => 0 := rfl
          have hψ_smooth' : ContDiff ℝ 1 ψ := by
            rw [contDiff_one_iff_deriv]
            constructor
            · exact hψ_diff
            · exact hψ_deriv_cont
          have hδx_smooth : ∀ t, DifferentiableAt ℝ δx t := by
            intro t
            rw [hδx_eq']
            exact differentiableAt_const _
          -- Invoke grad_H_u'_deriv_integral_swap.
          apply grad_H_u'_deriv_integral_swap t0 tf f g x u p δx δu δp
            hx_smooth hu_smooth hp_smooth hδx_smooth hf_smooth hg_smooth
            h_time k ψ hψ_smooth' hδx_eq' hδu_eq' hδp_eq'
        rw [h_deriv_expr] at h_deriv_zero
        exact h_deriv_zero
      -- Apply the fundamental lemma variation_fundamental_lemma_LT_closed_interval.
      have h_pointwise : ∀ t ∈ Set.Icc t0 tf, grad_H_u' f g (x t) (u t) (p t) t k = 0 :=
        variation_fundamental_lemma_LT_closed_interval t0 tf h_time
          (fun s => grad_H_u' f g (x s) (u s) (p s) s k) h_cont h_integral_zero
      exact h_pointwise t ht
    -- 3.2. Prove the state equation.
    have state_eq : ∀ k : Fin n, state_equation_fixed f g x u p t k := by
      intro k
      have h_vec_eq : deriv x t = f (Three_pasteFin (x t) (u t) (fun _ => t)) :=
        h_dynamics t ht.1 ht.2
      have h_diff_x : DifferentiableAt ℝ x t := by
        exact hx_smooth.differentiable one_ne_zero t
      unfold state_equation_fixed
      calc
        deriv (fun s => x s k) t = (deriv x t) k := by
          exact deriv_component_eq x t k h_diff_x
        _ = (f (Three_pasteFin (x t) (u t) (fun _ => t))) k := by rw [h_vec_eq]
        _ = grad_H_p' f g (x t) (u t) (p t) t k := by rw [grad_H_p_equals_f f g (x t) (u t) (p t) t]
    -- 3.3. Prove the costate equation.
    have costate_eq : ∀ k : Fin n, costate_equation_fixed f g x u p t k := by
      intro k
      set φ : ℝ → ℝ := fun s => grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s with hφ_def
      -- Prove continuity of φ on [t0,tf].
      have hφ_cont : ContinuousOn φ (Set.Icc t0 tf) := by
        --rw [hφ_def]
        --apply ContinuousOn.add
        refine ContinuousOn.add ?_ ?_
        · -- Continuity of the grad_H_x' term.
          have h_grad_cont : ContinuousOn (fun s => grad_H_x' f g (x s) (u s) (p s) s k) (Set.Icc t0 tf) := by
            -- Define the intermediate function Ψ: s ↦ (sol.x s, sol.u s, p s, s).
            let Ψ : ℝ → Fin (n + m + n + 1) → ℝ := fun s => xupt (x s) (u s) (p s) s
            -- Prove continuity of Ψ on [t0,tf].
            have hΨ_cont : ContinuousOn Ψ (Set.Icc t0 tf) := by
              intro s hs
              refine ContinuousAt.continuousWithinAt ?_
              unfold Ψ xupt Four_pasteFin
              -- Prove continuity of the four-component concatenation function.
              -- First prove continuity of each component at s.
              have hx_cont_at : ContinuousAt x s :=
                hx_smooth.continuous.continuousAt
              have hu_cont_at : ContinuousAt u s :=
                hu_smooth.continuous.continuousAt
              have hp_cont_at : ContinuousAt p s :=
                hp_smooth.continuous.continuousAt
              have ht_cont : ContinuousAt id s := continuous_id.continuousAt
              rw [continuousAt_pi]
              intro i
              dsimp [Three_pasteFin_fstsnd_trd, pasteFin]
              split_ifs
              · -- Branch 1: i < n (state x).
                rw [continuousAt_pi] at hx_cont_at
                exact hx_cont_at _
              · -- Branch 2: n ≤ i < n + m (control u).
                rw [continuousAt_pi] at hu_cont_at
                exact hu_cont_at _
              · -- Branch 3: n + m ≤ i < n + m + n (costate p).
                rw [continuousAt_pi] at hp_cont_at
                exact hp_cont_at _
              · -- Branch 4: i ≥ ... (time t).
                exact continuousAt_id
            -- Define the functional form of grad_H_x'.
            let grad_func : (Fin (n + m + n + 1) → ℝ) → ℝ :=
              fun vt => grad_H_x' f g (get_state' vt) (get_control' vt) (get_costate' vt) (get_time' vt) k
            -- Use the C¹ assumptions on f and g to establish continuity of grad_H_x' via the gradient-continuity result.
            have h_grad_func_cont : Continuous grad_func := by
              exact grad_H_x'_func_continuous n m f g hf_smooth hg_smooth k
            -- Show that the target function equals the composite function.
            convert h_grad_func_cont.comp_continuousOn hΨ_cont
            dsimp [grad_func, Ψ, xupt]
            simp [get_state', get_control', get_costate', get_time']
            simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                  Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
          exact h_grad_cont
        · -- Continuity of the deriv(p k) term.
          have h_deriv_p_cont : ContinuousOn (fun s => deriv (fun τ => p τ k) s) (Set.Icc t0 tf) := by
            -- Since p is C¹, its derivative is continuous.
            have h_diff_pk : ContDiff ℝ 1 (fun s => p s k) := by
              let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
              exact proj.contDiff.comp hp_smooth
            rw [contDiff_one_iff_deriv] at h_diff_pk
            exact h_diff_pk.2.continuousOn
          exact h_deriv_p_cont
      -- Step 2: for every C¹ test function η with η(t0)=η(tf)=0, prove ∫_{t0}^{tf} φ(s)η(s) ds = 0.
      have h_integral_zero : ∀ (η : ℝ → ℝ),
        Continuous η → Continuous (deriv η) → Differentiable ℝ η → (η t0 = 0 ∧ η tf = 0) →
        ∫ s in t0..tf, φ s * η s = 0 := by
        intro η hη_cont hη_deriv_cont hη_diff hη_bd
        -- Construct the variation δx = η(s) * e_k.
        let δx : ℝ → Fin n → ℝ := fun s => η s • (fun j => if j = k then (1 : ℝ) else 0)
        have hδx_contdiff : ContDiff ℝ 1 δx := by
          have h_eta_smooth : ContDiff ℝ 1 η := by
            rw [contDiff_one_iff_deriv]
            exact ⟨hη_diff, hη_deriv_cont⟩
          apply ContDiff.smul h_eta_smooth contDiff_const
        have hδx0 : δx t0 = 0 := by
          simp [δx, hη_bd.1]
        have hδxf : δx tf = 0 := by
          simp [δx, hη_bd.2]
        -- Set δu and δp to zero.
        let δu : ℝ → Fin m → ℝ := fun _ => 0
        let δp : ℝ → Fin n → ℝ := fun _ => 0
        have hδu_contdiff : ContDiff ℝ 1 δu := contDiff_const
        have hδp_contdiff : ContDiff ℝ 1 δp := contDiff_const
        -- Apply the stationarity condition.
        have h_deriv_zero : deriv (fun ε : ℝ =>
          Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 = 0 := by
          -- 1. Construct the proof of the variation boundary conditions.
          have h_variation : IsVariationBoundry n m t0 tf δx δu δp := by
            exact ⟨hδx0, hδxf, hδx_contdiff, hδu_contdiff, hδp_contdiff⟩
          -- 2. Specialize the universally quantified hypothesis.
          have h_gateaux_instance : HasGateauxVariation f g t0 tf x0 xf x u p δx δu δp :=
            h_gateaux δx δu δp h_variation
          exact gateaux_eq_zero_implies_deriv_eq_zero f g t0 tf x0 xf x u p δx δu δp
            h_admissible h_variation h_gateaux_instance
        -- Key step: identify the differentiated integrand with the Euler–Lagrange-type expression.
        have h_calc : deriv (fun ε : ℝ =>
          Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
          ∫ s in t0..tf, φ s * η s := by
          have hη_t0' : η t0 = 0 := hη_bd.1
          have hη_tf' : η tf = 0 := hη_bd.2
          have hδx_eq' : δx = fun s => η s • (fun j => if j = k then (1 : ℝ) else 0) := rfl
          have hδu_eq' : δu = fun _ => 0 := rfl
          have hδp_eq' : δp = fun _ => 0 := rfl
          have hη_smooth' : ContDiff ℝ 1 η := by
            rw [contDiff_one_iff_deriv]
            constructor
            · exact hη_diff
            · exact hη_deriv_cont
          have hδx_smooth : ∀ t, DifferentiableAt ℝ δx t := by
            intro t
            rw [hδx_eq']
            apply DifferentiableAt.smul_const
            exact hη_smooth'.differentiable one_ne_zero t
          have H := grad_H_x'_deriv_integral_swap t0 tf f g x u p δx δu δp
                    hx_smooth hu_smooth hp_smooth
                    hδx_smooth hf_smooth hg_smooth h_time
                    k η hη_smooth' hη_t0' hη_tf' hδx_eq' hδu_eq' hδp_eq'
          rw [H] at h_deriv_zero
          have h_right_eq : (∫ s in t0..tf, (grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s) * η s) =
                             ∫ s in t0..tf, φ s * η s := by
            simp_rw [hφ_def]
          calc
            deriv (fun ε => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) 0 =
            ∫ s in t0..tf, (grad_H_x' f g (x s) (u s) (p s) s k + deriv (fun τ => p τ k) s) * η s := H
            _ = ∫ s in t0..tf, φ s * η s := h_right_eq
        rw [h_calc] at h_deriv_zero
        exact h_deriv_zero
      -- Apply the fundamental lemma of the calculus of variations.
      have hφ_zero : ∀ s ∈ Set.Icc t0 tf, φ s = 0 :=
        variation_fundamental_lemma_LT_closed_interval t0 tf h_time φ hφ_cont h_integral_zero
      -- In particular, at point t.
      have hφ_t : φ t = 0 := hφ_zero t ht
      show deriv (fun s => p s k) t = -grad_H_x' f g (x t) (u t) (p t) t k
      dsimp [φ] at hφ_t
      linarith [hφ_t]
    exact ⟨control_eq, state_eq, costate_eq⟩
  -- Return the result.
  exact h_equations t ht

end MinimalOptimalControl



namespace PaperAdjointHelpers

open ThreePasteFin Funcational FnSampleVariationProblem
open LegendreTransformation HamiltonCanonicalEquations MinimalOptimalControl
open Nat Real Set MeasureTheory Filter Function List Metric
open scoped Real Filter Topology

variable {m n : ℕ}

noncomputable section

attribute [local instance] Classical.propDecidable
local notation "Ι" => Set.uIoc
set_option maxHeartbeats 6000000000


/-- Piecewise C¹ regularity for state and costate trajectories. A finite strictly increasing partition covers [a,b];
the function is continuous on the closed interval, and differentiable with continuous derivative between consecutive partition points.
The finite partition set has measure zero, giving a.e. differentiability; with integrability, recover the integral dynamics. -/
def PiecewiseC1On (f : ℝ → (Fin n → ℝ)) (a b : ℝ) : Prop :=
  ∃ (ts : List ℝ),
    ts.Pairwise (· < ·) ∧                 -- Partition points are strictly increasing.
    ts.head? = some a ∧                 -- Initial point is a.
    ts.getLast? = some b ∧              -- Terminal point is b.
    ContinuousOn f (Icc a b) ∧          -- Include a global continuity condition.
    ∀ i : Fin (ts.length - 1),          -- For each subinterval.
      let t₁ := ts.get ⟨i.val, by have := i.isLt; simp_all; omega⟩
      let t₂ := ts.get ⟨i.val + 1, by have := i.isLt; simp_all; omega⟩
      DifferentiableOn ℝ f (Ioo t₁ t₂) ∧
      ContinuousOn (deriv f) (Ioo t₁ t₂)


/- Piecewise continuity of the control. On each open subinterval the control agrees with a continuous extension to the corresponding closed interval.
Arbitrary values are allowed at the finitely many partition points; the definition does not require u(b) to equal the left trace.
Used for needle-control concatenation, a.e. continuity, and integrability of continuous cost compositions. -/
def PiecewiseContinuousOn
    (f : ℝ → (Fin n → ℝ)) (a b : ℝ) : Prop :=
  ∃ (ts : List ℝ),
    ts.Pairwise (fun x y => x < y) ∧
    ts.head? = some a ∧
    ts.getLast? = some b ∧
    ∀ i : Fin (ts.length - 1),
      let t₁ := ts.get ⟨i.val, by have := i.isLt; simp_all; omega⟩
      let t₂ := ts.get ⟨i.val + 1, by have := i.isLt; simp_all; omega⟩
      -- ContinuousOn f (Ioo t₁ t₂)        -- Continuous on each open subinterval.
      -- There exists a finite partition such that the function is continuous on each open subinterval, represented by a continuous extension, allowing jumps at partition points.
      -- Endpoint qualification: finitely many discontinuities of the first kind are allowed, with finite one-sided limits.
      ∃ (g : ℝ → (Fin n → ℝ)), ContinuousOn g (Icc t₁ t₂) ∧ Set.EqOn f g (Ioo t₁ t₂)


/- Linear part of the Hamiltonian state gradient in the costate variable; the state gradient of the running cost is the affine constant term. -/
theorem grad_H_x'_linear_part
    (f : (Fin (n + m + 1) → ℝ) → Fin n → ℝ)
    (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (t : ℝ)
    (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g) :
    IsLinearMap ℝ (fun p : Fin n → ℝ =>
      grad_H_x' f g x u p t - grad_H_x' f g x u 0 t) := by
  constructor
  · intro p q
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    have hk : (k : ℕ) < n + m + 1 := by omega
    have hpq := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => p + q) hf_smooth hg_smooth k hk
    have hp := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => p) hf_smooth hg_smooth k hk
    have hq := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => q) hf_smooth hg_smooth k hk
    have hzero := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => 0) hf_smooth hg_smooth k hk
    rw [hpq, hp, hq, hzero]
    simp only [Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    ring
  · intro c p
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply]
    have hk : (k : ℕ) < n + m + 1 := by omega
    have hcp := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => c • p) hf_smooth hg_smooth k hk
    have hp := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => p) hf_smooth hg_smooth k hk
    have hzero := grad_H_x'_component_eq n m t f g (fun _ => x) (fun _ => u)
      (fun _ => 0) hf_smooth hg_smooth k hk
    rw [hcp, hp, hzero]
    simp only [Pi.smul_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, smul_eq_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring


/-- For C¹ f and g, the Hamiltonian state gradient is continuous as a function of the concatenated variables; used for the linear adjoint ODE. -/
theorem grad_H_x'_continuous (n m : ℕ)
  (f : (Fin (n + m + 1) → ℝ) → Fin n → ℝ) (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g) :
  Continuous fun x =>
    match (motive := (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ → Fin n → ℝ) x with
    | (x, u, p, t) => grad_H_x' f g x u p t := by
  -- Define the Hamiltonian H.
  let X := (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ
  let H (args : X) : ℝ :=
    control_hamiltonian_function' f g (xupt args.1 args.2.1 args.2.2.1 args.2.2.2)
  have hH_smooth : ContDiff ℝ 1 H :=
    control_hamiltonian_function'_contDiff n m f g hf_smooth hg_smooth
  have hfderiv_cont : Continuous (fun args => fderiv ℝ H args) :=
    ContDiff.continuous_fderiv hH_smooth one_ne_zero
  apply continuous_pi
  intro k
  let v (args : X) : X := ((fun j => if j = k then 1 else 0), 0, 0, 0)
  have hv_cont : Continuous v :=
    Continuous.prodMk (continuous_pi fun _ => continuous_const)
      (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_const))

  -- Key identity: component k of grad_H_x' equals the derivative evaluated at v.
  have h_eq : ∀ args, grad_H_x' f g args.1 args.2.1 args.2.2.1 args.2.2.2 k = fderiv ℝ H args (v args) := by
    intro args
    let x := args.1
    let u := args.2.1
    let p := args.2.2.1
    let t := args.2.2.2
    let x_const : ℝ → Fin n → ℝ := fun _ => x
    let u_const : ℝ → Fin m → ℝ := fun _ => u
    let p_const : ℝ → Fin n → ℝ := fun _ => p
    let three : Fin (n + m + 1) → ℝ := Three_pasteFin x u (fun _ : Fin 1 => t)
    have hk_lt : (k : ℕ) < n + m + 1 := by omega
    have h_left := grad_H_x'_component_eq n m t f g x_const u_const (fun _ => p) hf_smooth hg_smooth k hk_lt
    have h_xut_eq : xut x_const u_const t = three := rfl
    rw [h_xut_eq] at h_left
    let e_k_vec : Fin (n + m + 1) → ℝ := fun i => if i = ⟨k.val, hk_lt⟩ then 1 else 0
    let L : (Fin n → ℝ) → (Fin (n + m + 1) → ℝ) :=
      fun x i => if h : i.val < n then x ⟨i.val, h⟩ else 0
    have h_linear : IsLinearMap ℝ L := by
      constructor
      · intro x y
        ext i
        dsimp [L]
        split_ifs with h <;> simp
      · intro c x
        ext i
        dsimp [L]
        split_ifs with h <;> simp
    let L_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + m + 1) → ℝ) :=
    { toFun := L
      map_add' := h_linear.1
      map_smul' := h_linear.2 }
    have h_L_cont : Continuous L := by exact L_lin.continuous_of_finiteDimensional
    -- Construct the continuous linear map A : (Fin n → ℝ) →L[ℝ] (Fin (n+m+1) → ℝ).
    let A : (Fin n → ℝ) →L[ℝ] (Fin (n+m+1) → ℝ) :=
    { toFun := fun x' i => if h : (i : ℕ) < n then x' ⟨i, h⟩ else 0
      map_add' := by
        intros x1 x2
        ext i
        dsimp
        split_ifs <;> simp
      map_smul' := by
        intros c x
        ext i
        dsimp
        split_ifs <;> simp
      cont := h_L_cont }
    let c : Fin (n+m+1) → ℝ := Three_pasteFin 0 u (fun _ => t)
    -- Prove L(x') = A x' + c.
    have h_L_eq : (fun x' => Three_pasteFin x' u (fun _ => t)) = (fun x' => A x' + c) := by
      ext x' i
      dsimp [A]
      have hi : (i : ℕ) < n ∨ (i : ℕ) ≥ n := by omega
      cases hi with
      | inl hlt =>
        rw [Three_pasteFin,Three_pasteFin_fstsnd_trd]
        have h₁ : ↑i < n + m := by omega
        simp [h₁]
        simp only [pasteFin]
        simp [hlt]
        have hc : c i = 0 := by
          dsimp [c, Three_pasteFin,Three_pasteFin_fstsnd_trd]
          simp [h₁]
          rw [pasteFin]
          simp [hlt]
        rw [hc]
      | inr hge =>
        rw [Three_pasteFin, Three_pasteFin_fstsnd_trd]
        have h_not_lt_n : ¬(i.val < n) := by omega
        simp [h_not_lt_n]
        by_cases h_lt_nm : i.val < n + m
        · -- Case i < n+m.
          simp [h_lt_nm]
          rw [pasteFin]
          have h_right : c i = u ⟨i - n, by omega⟩ := by
            dsimp [c, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
            simp [h_lt_nm]
            simp [h_not_lt_n]
          rw [h_right]
          simp [h_not_lt_n]
        · -- Case i ≥ n+m.
          simp [h_lt_nm]
          unfold c
          rw [Three_pasteFin, Three_pasteFin_fstsnd_trd]
          simp [h_lt_nm]
    have h_fderiv_F : ∀ v, fderiv ℝ (fun x' => @Three_pasteFin ℝ n m 1 x' u (fun _ => t)) x v =
      @Three_pasteFin ℝ n m 1 v (fun _ : Fin m => 0) (fun _ : Fin 1 => 0) := by
      intro v
      rw [h_L_eq]
      have h_diff_A : DifferentiableAt ℝ A x := by exact A.differentiableAt
      have h_diff_const : DifferentiableAt ℝ (fun _ => c) x := by exact differentiableAt_const c
      change (fderiv ℝ ((A : (Fin n → ℝ) → (Fin (n + m + 1) → ℝ)) + fun _ => c) x) v = _
      rw [fderiv_add h_diff_A h_diff_const]
      have h_const : fderiv ℝ (fun _ : Fin n → ℝ => c) x = 0 := by
        change fderiv ℝ (Function.const (Fin n → ℝ) c) x = 0
        rw [fderiv_const]
        rfl
      rw [h_const, add_zero]
      have h_fderiv_A : fderiv ℝ A x = A := A.fderiv
      rw [h_fderiv_A]
      ext i
      dsimp [A, Three_pasteFin]
      split_ifs with h
      · -- When i.val < n.
        simp [Three_pasteFin_fstsnd_trd]
        have h₁ : ↑i < n + m := by omega
        simp [h₁]
        simp [pasteFin, h]
      · -- When i.val ≥ n.
        simp [Three_pasteFin_fstsnd_trd]
        intro h₁
        rw [pasteFin]
        simp [h]
    have h_embed : @Three_pasteFin ℝ n m 1 (fun j => if j = k then 1 else 0) (fun _ => 0) (fun _ => 0) = e_k_vec := by
      ext i
      dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, e_k_vec]
      by_cases h : i.val < n
      · have h₁ : ↑i < n + m := by omega
        simp [h₁]
        simp [pasteFin, h]
        have h_eq1 : (⟨i.val, h⟩ = k) ↔ i.val = k.val := Fin.ext_iff
        have h_eq2 : (i = ⟨k.val, hk_lt⟩) ↔ i.val = k.val := Fin.ext_iff
        exact if_congr (h_eq1.trans h_eq2.symm) rfl rfl
      · have h_i_ge_n : ¬(i.val < n) := h
        cases' lt_or_ge i.val (n + m) with h_lt_nm h_ge_nm
        · -- i < n+m
          simp [h_lt_nm]
          have h_i_ge_n : i.val ≥ n := by omega
          rw [pasteFin]
          have h_ne : i ≠ ⟨k.val, hk_lt⟩ := by
            intro heq
            rw [heq] at h
            exact h (by simp)
          simp [h, h_ne]
        · -- i ≥ n+m
          have h_not_lt_nm : ¬(↑i < n + m) := not_lt_of_ge h_ge_nm
          simp [h_not_lt_nm]
          have h_ne : i ≠ ⟨k.val, hk_lt⟩ := by
            intro heq
            have : i.val = k.val := by rw [heq]
            have : i.val < n := by rw [this]; exact k.isLt
            linarith
          exact h_ne
    have h_fderiv : fderiv ℝ H args (v args) =
                    (fderiv ℝ g three) (fderiv ℝ (fun x' => Three_pasteFin x' u (fun _ => t)) x (fun j => if j = k then 1 else 0))
                    + dotProduct p ((fderiv ℝ f three) (fderiv ℝ (fun x' => Three_pasteFin x' u (fun _ => t)) x (fun j => if j = k then 1 else 0))) := by
      let F (x' : Fin n → ℝ) : Fin (n + m + 1) → ℝ := Three_pasteFin x' u (fun _ => t)
      let v_x : Fin n → ℝ := fun j => if j = k then 1 else 0
      have hF_eq : F = fun x' => A x' + c := h_L_eq
      have hF_diff : DifferentiableAt ℝ F x := by
        rw [hF_eq]
        exact (A.differentiableAt).add (differentiableAt_const c)
      have hg_diff : DifferentiableAt ℝ g three := by
        exact (hg_smooth.differentiable (by simp)).differentiableAt
      have hf_diff : DifferentiableAt ℝ f three := by
        exact (hf_smooth.differentiable (by simp)).differentiableAt
      have h_gF : DifferentiableAt ℝ (g ∘ F) x := hg_diff.comp x hF_diff
      have h_fF : DifferentiableAt ℝ (f ∘ F) x := hf_diff.comp x hF_diff
      have h_fderiv_gF : fderiv ℝ (g ∘ F) x = (fderiv ℝ g three).comp (fderiv ℝ F x) := by
        exact fderiv_comp x hg_diff hF_diff
      have h_fderiv_fF : fderiv ℝ (f ∘ F) x = (fderiv ℝ f three).comp (fderiv ℝ F x) := by
        exact fderiv_comp x hf_diff hF_diff

      have h_dot_cont : Continuous (fun w : Fin n → ℝ => dotProduct p w) := by
        apply continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
      let L : (Fin n → ℝ) →L[ℝ] ℝ :=
        { toFun := fun w => dotProduct p w
          map_add' := by
            simp [dotProduct]
            simp [Finset.sum_add_distrib, mul_add]
          map_smul' := by
            simp [dotProduct, Finset.mul_sum, mul_comm]
            simp [mul_assoc]
          cont := h_dot_cont }
      have hL_diff : DifferentiableAt ℝ L (f (F x)) := L.differentiableAt
      have h_comp : DifferentiableAt ℝ (L ∘ (f ∘ F)) x := DifferentiableAt.comp x hL_diff h_fF
      have h_eq : (fun x' => dotProduct p (f (F x'))) = L ∘ (f ∘ F) := rfl
      have h_diff_dot : DifferentiableAt ℝ (fun x' => dotProduct p (f (F x'))) x := by
        have h_dot_lin : IsLinearMap ℝ (fun w => dotProduct p w) := by
          constructor <;> simp [dotProduct, mul_add, Finset.sum_add_distrib]
          simp [Finset.mul_sum]
          simp [mul_comm, mul_assoc]
        rwa [←h_eq] at h_comp
      have h_fderiv_L : fderiv ℝ L (f (F x)) = L := by rw [ContinuousLinearMap.fderiv]
      have h_comp := fderiv_comp x hL_diff h_fF
      have h_fderiv_dot : fderiv ℝ (fun x' => dotProduct p (f (F x'))) x =
                          fun v => dotProduct p ((fderiv ℝ (f ∘ F) x) v) := by
        rw [h_eq, h_comp]
        ext v
        rw [ContinuousLinearMap.comp_apply]
        have h_arg_eq : ((f ∘ F) x) = f (F x) := rfl
        rw [h_arg_eq] at ⊢
        rw [h_fderiv_L]
        rfl
      have h_fderiv_sum : fderiv ℝ (fun x' => g (F x') + dotProduct p (f (F x'))) x =
                          fderiv ℝ (g ∘ F) x + fderiv ℝ (fun x' => dotProduct p (f (F x'))) x := by
        exact fderiv_add h_gF h_diff_dot
      have h_final : fderiv ℝ (fun x' => g (F x') + dotProduct p (f (F x'))) x =
                      fun v => (fderiv ℝ g three) (fderiv ℝ F x v) + dotProduct p ((fderiv ℝ f three) (fderiv ℝ F x v)) := by
        ext v
        rw [h_fderiv_sum, h_fderiv_gF]
        rw [_root_.add_apply]
        rw [h_fderiv_dot]
        rw [h_fderiv_fF]
        simp [ContinuousLinearMap.comp_apply]
      have h_H_def : H args = g three + dotProduct p (f three) := by
        unfold H control_hamiltonian_function' xupt
        dsimp [get_state', get_control', get_costate', get_time']
        simp [three]
        simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
              Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
        rfl
      have h_H_eq : H args = g (F x) + dotProduct p (f (F x)) := by
        unfold H; dsimp [F]
        exact h_H_def
      have h_der : fderiv ℝ H args (v args) = fderiv ℝ (fun x' => g (F x') + dotProduct p (f (F x'))) x v_x := by
        let ψ (x' : Fin n → ℝ) : X := (x', u, p, t)
        have hψ_diff : DifferentiableAt ℝ ψ x := DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const (u, p, t))
        have h_fderiv_ψ : ∀ v, fderiv ℝ ψ x v = (v, 0, 0, 0) := by
          intro v
          simp [ψ]
          let L : (Fin n → ℝ) →L[ℝ] X :=
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
            (ContinuousLinearMap.prod (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ)
              (ContinuousLinearMap.prod (0 : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (0 : (Fin n → ℝ) →L[ℝ] ℝ)))
          have h : HasFDerivAt ψ L x := by
            apply HasFDerivAt.prodMk
            · exact hasFDerivAt_id x
            · apply HasFDerivAt.prodMk
              · exact hasFDerivAt_const u x
              · apply HasFDerivAt.prodMk
                · exact hasFDerivAt_const p x
                · exact hasFDerivAt_const t x
          have h_fderiv : fderiv ℝ ψ x = L := h.fderiv
          rw [h_fderiv]
          simp only [L]
          rw [ContinuousLinearMap.prod_apply]
          rw [ContinuousLinearMap.id_apply]
          rw [ContinuousLinearMap.prod_apply]
          rw [zero_apply]
          rw [ContinuousLinearMap.prod_apply]
          rw [zero_apply, zero_apply]
        have hH_diff_at : DifferentiableAt ℝ H args := by
          have hH_diff : Differentiable ℝ H := hH_smooth.differentiable one_ne_zero
          have hH_diff_at : DifferentiableAt ℝ H args := hH_diff args
          exact hH_diff_at
        have h_comp := fderiv_comp x hH_diff_at hψ_diff
        have h_eq1 : fderiv ℝ H args (v args) = fderiv ℝ (H ∘ ψ) x v_x := by
          rw [h_comp, ContinuousLinearMap.comp_apply, h_fderiv_ψ v_x]
        have h_Hψ : H ∘ ψ = fun x' => g (F x') + p ⬝ᵥ f (F x') := by
          ext x'
          simp [H, ψ, F]
          rw [control_hamiltonian_function', xupt]
          dsimp [get_state', get_control', get_costate', get_time']
          simp [Four_pasteFin_fst_eq, Four_pasteFin_snd_eq,
                Four_pasteFin_trd_eq, Four_pasteFin_frth_eq]
        rw [h_eq1, h_Hψ]
      rw [h_der]
      rw [h_final]
    rw [h_fderiv_F (fun j => if j = k then 1 else 0), h_embed] at h_fderiv
    simp only [dotProduct] at h_fderiv
    exact h_left.trans h_fderiv.symm
  rw [funext h_eq]
  have h_eval_cont : Continuous (fun p : (X →L[ℝ] ℝ) × X => p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨f, x⟩
    have h3 : ContinuousAt f x := f.continuous.continuousAt
    have h1 : ContinuousAt (fun (p : (X →L[ℝ] ℝ) × X) => p.1) ⟨f, x⟩ := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun (p : (X →L[ℝ] ℝ) × X) => p.2) ⟨f, x⟩ := continuous_snd.continuousAt
    have h_comp: ContinuousAt (fun (p : (X →L[ℝ] ℝ) × X) => (p.1, p.2)) (f, x) :=
      ContinuousAt.prodMk (continuous_fst.continuousAt) (continuous_snd.continuousAt)
    have eval_comp: ContinuousAt (fun (p : (X →L[ℝ] ℝ) × X) => p.1 p.2) (f, x) := f_eval_cont f x
    exact eval_comp
  exact h_eval_cont.comp (Continuous.prodMk hfderiv_cont hv_cont)


/- Choose a continuous closed-interval extension of the control on each segment of the common state-control partition.
Agreement is required only within the open segment, not at the original partition-point values. -/
lemma exists_continuous_on_prolongement_interval_ab {m : ℕ} (k : ℕ)
  (t0 tf_opt a b : ℝ) (ts_x ts_u : List ℝ) (u_opt : ℝ → Fin m → ℝ)
  (h_nonempty_u : ts_u ≠ []) (h_sorted_u : List.Pairwise (· < ·) ts_u)
  (h_head_u : ts_u.head? = some t0) (h_last_u : ts_u.getLast? = some tf_opt)
  (h_len_u_pos : 0 < ts_u.length)
  (h_cont_on_u : ∀ (i : Fin (ts_u.length - 1)),
    ∃ g, ContinuousOn g (Icc (ts_u.get ⟨i, by omega⟩) (ts_u.get ⟨i+1, by omega⟩)) ∧
    EqOn u_opt g (Ioo (ts_u.get ⟨i, by omega⟩) (ts_u.get ⟨i+1, by omega⟩)))
  (ts : List ℝ) (ts_def : ts = ((ts_x ++ ts_u).mergeSort fun x y => decide (x ≤ y)).dedup)
  (h_ts_sorted : List.Pairwise (· < ·) ts) (h_ts_head : ts.head? = some t0)
  (h_nonempty : ts ≠ []) (h_last_val : ts.getLast h_nonempty = tf_opt)
  (hk : k < ts.length) (hk1 : k + 1 < ts.length)
  (a_def : a = ts.get ⟨k, hk⟩) (b_def : b = ts.get ⟨k+1, hk1⟩) (hab : a < b) :
  ∃ g: ℝ → Fin m → ℝ, ContinuousOn g (Icc a b) ∧ EqOn u_opt g (Ioo a b) := by

          have h_u_sorted : ∀ i j, i < j → ts_u.get i < ts_u.get j :=
            List.pairwise_iff_get (R := (· < ·)) (l := ts_u) |>.mp h_sorted_u
          have h_ts_lt : ∀ i j : Fin ts.length, i < j → ts.get i < ts.get j :=
            (List.pairwise_iff_get (R := (· < ·)) (l := ts)).mp h_ts_sorted
          -- Prove a ∈ Icc t0 tf_opt.
          have h_a_in_Icc : a ∈ Icc t0 tf_opt := by
            have h_t0_le_a : t0 ≤ a := by
              have h_head_eq : ts.head (by exact h_nonempty) = t0 := by
                have h := List.head?_eq_some_head h_nonempty
                rw [h_ts_head] at h
                exact Option.some_inj.mp h.symm
              have hi0 : 0 < ts.length := by omega
              have h0_val : ts.get ⟨0, hi0⟩ = t0 := by
                have h_get : ts[0]? = some (ts.get ⟨0, hi0⟩) := List.getElem?_eq_getElem hi0
                have h_head : ts[0]? = some t0 := by rw [← List.head?_eq_getElem?, h_ts_head]
                rw [h_head] at h_get
                exact Option.some_inj.mp h_get.symm
              by_cases hk0 : k = 0
              · rw [a_def, ←h0_val]
                subst hk0
                exact le_refl (ts.get ⟨0, hi0⟩)
              · have h_pos : 0 < k := Nat.pos_of_ne_zero hk0
                have := h_ts_lt ⟨0, hi0⟩ ⟨k, by omega⟩ h_pos
                rw [h0_val] at this
                rw [← a_def] at this
                exact le_of_lt this
            have h_a_le_tf : a ≤ tf_opt := by
              have hk_lt_last : k < ts.length - 1 := by omega
              let last_idx : Fin ts.length := ⟨ts.length - 1, by omega⟩
              have h_lt : a < ts.get last_idx := by
                rw [a_def]
                exact h_ts_lt ⟨k, hk⟩ last_idx hk_lt_last
              have h_last_idx_eq : ts.get last_idx = tf_opt := by
                rw [← h_last_val]
                exact (List.getLast_eq_getElem h_nonempty).symm
              rw [h_last_idx_eq] at h_lt
              exact le_of_lt h_lt
            exact ⟨h_t0_le_a, h_a_le_tf⟩
          -- Show that an index i exists whose interval contains a.
          have h_exists_index : ∃ i : Fin (ts_u.length - 1),
            let i₁ : Fin ts_u.length := ⟨i.val, by omega⟩
            let i₂ : Fin ts_u.length := ⟨i.val + 1, by omega⟩
            ts_u.get i₁ ≤ a ∧ a < ts_u.get i₂ := by
            have h_t0_le_a : t0 ≤ a := h_a_in_Icc.1
            have h_a_lt_tf : a < tf_opt := by
              by_contra h
              have h_eq : a = tf_opt := le_antisymm h_a_in_Icc.2 (not_lt.mp h)
              have : b > a := hab
              rw [h_eq] at this
              have h_b_le_last : b ≤ ts.getLast h_nonempty := by
                have hb : b ∈ ts := by
                  rw [b_def]
                  exact List.get_mem ts ⟨k + 1, hk1⟩
                have h_last_ge : ∀ x ∈ ts, x ≤ tf_opt := by
                  intro x hx
                  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
                  have h_last_idx : Fin ts.length := ⟨ts.length - 1, by omega⟩
                  have h_i_le_last : i.val ≤ ts.length - 1 := by omega
                  rcases lt_or_eq_of_le h_i_le_last with (h_lt | h_eq)
                  · let last_idx : Fin ts.length := ⟨ts.length - 1, by omega⟩
                    have h_last_idx_eq : ts.get last_idx = ts.getLast h_nonempty := by
                      rw [List.getLast_eq_getElem h_nonempty]
                      apply congr_arg (ts.get)
                      exact Fin.eq_of_val_eq rfl
                    have h_lt_val := h_ts_lt i last_idx h_lt
                    rw [h_last_idx_eq, h_last_val] at h_lt_val
                    rw [hi] at h_lt_val
                    exact le_of_lt h_lt_val
                  · have h_i_last : i = ⟨ts.length - 1, by omega⟩ := Fin.eq_of_val_eq h_eq
                    rw [h_i_last] at hi
                    rw [←hi, ←h_last_val]
                    rw [List.getLast_eq_getElem h_nonempty]
                    exact le_rfl
                have hb_le_tf := h_last_ge b hb
                rw [←h_last_val] at hb_le_tf
                exact hb_le_tf
              rw [h_last_val] at h_b_le_last
              exact not_lt.mpr h_b_le_last this
            have h_u0 : ts_u.get ⟨0, by omega⟩ = t0 := by
              have h0 := h_head_u
              have h_get0 : ts_u[0]? = some (ts_u.get ⟨0, h_len_u_pos⟩) := List.getElem?_eq_getElem h_len_u_pos
              rw [← List.head?_eq_getElem?] at h_get0
              rw [h0] at h_get0
              exact Option.some_inj.mp h_get0.symm
            have h_ulast : ts_u.get ⟨ts_u.length - 1, by omega⟩ = tf_opt := by
              have h_last := h_last_u
              let last_idx : Fin ts_u.length := ⟨ts_u.length - 1, by omega⟩
              have h_last_get : ts_u.get last_idx = ts_u.getLast h_nonempty_u :=
                (List.getLast_eq_getElem h_nonempty_u).symm
              rw [h_last_get, ← Option.some_inj,
                ← List.getLast?_eq_some_getLast h_nonempty_u, h_last_u]
            by_contra h
            push Not at h
            -- h : ∀ i < ts_u.length - 1, ts_u.get i ≤ a → ts_u.get (i+1) ≤ a
            have h_all : ∀ n (hn : n < ts_u.length), ts_u.get ⟨n, hn⟩ ≤ a := by
              intro n hn
              induction n with
              | zero => rw [h_u0]; exact h_t0_le_a
              | succ n ih =>
                have h1 : n < ts_u.length - 1 := by omega
                have h' := h ⟨n, h1⟩
                simp only at h'
                rw [not_and_or] at h'
                have hn_le : ts_u.get ⟨n, by omega⟩ ≤ a := ih (by omega)
                replace h' : ts_u.get ⟨n + 1, hn⟩ ≤ a ∨ (ts_u.get ⟨n, by omega⟩ > a) := by
                  have h_not_lt : ¬(a < ts_u.get ⟨n + 1, hn⟩) := by
                    intro h
                    rcases h' with (h1 | h2)
                    · exact h1 hn_le
                    · exact h2 h
                  exact Or.inl (not_lt.mp h_not_lt)
                cases' h' with h'' h''
                · exact h''
                · exfalso
                  linarith [hn_le, h'']
            specialize h_all (ts_u.length - 1) (by omega)
            rw [h_ulast] at h_all
            exact not_le.mpr h_a_lt_tf h_all
          obtain ⟨i, hi_left, hi_right⟩ := h_exists_index
          set i₁ : Fin ts_u.length := ⟨i.val, by omega⟩
          set i₂ : Fin ts_u.length := ⟨i.val + 1, by omega⟩
          -- Prove that b also lies in that interval, i.e., b ≤ ts_u.get i₂.
          have h_b_le : b ≤ ts_u.get i₂ := by
            by_contra h_contra
            have h_lt : ts_u.get i₂ < b := not_le.mp h_contra
            have h_mem : ts_u.get i₂ ∈ ts := by
              have h_mem_u : ts_u.get i₂ ∈ ts_u := List.get_mem ts_u i₂
              have h_mem_append : ts_u.get i₂ ∈ ts_x ++ ts_u :=
                List.mem_append.mpr (Or.inr h_mem_u)
              have h_mem_merge : ts_u.get i₂ ∈ (ts_x ++ ts_u).mergeSort (· ≤ ·) :=
                (List.mem_mergeSort (le := (· ≤ ·)) (l := ts_x ++ ts_u) (a := ts_u.get i₂)).mpr h_mem_append
              have h_mem_ts : ts_u.get i₂ ∈ ((ts_x ++ ts_u).mergeSort (· ≤ ·)).dedup :=
                (List.mem_dedup).mpr h_mem_merge
              rw [ts_def]
              exact h_mem_ts
            -- Otherwise it would lie strictly between a and b.
            have h_contra : a < ts_u.get i₂ ∧ ts_u.get i₂ < b := ⟨hi_right, h_lt⟩
            -- Since a and b are adjacent points of ts, no point of ts lies between them.
            have h_adj : ∀ c ∈ ts, ¬ (a < c ∧ c < b) := by
              intro c hc h
              obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
              rw [a_def, b_def] at h
              by_cases hjk : j.val < k
              · have := h_ts_lt j ⟨k, by omega⟩ hjk
                rw [hj] at this
                linarith [this, h.1]
              · by_cases hjk' : j.val > k + 1
                · have := h_ts_lt ⟨k + 1, by omega⟩ j hjk'
                  rw [hj] at this
                  linarith [this, h.2]
                · have h_range : k ≤ j.val ∧ j.val ≤ k + 1 := ⟨le_of_not_gt hjk, le_of_not_gt hjk'⟩
                  by_cases heq : j.val = k
                  · subst heq
                    rw [hj] at h
                    exact lt_irrefl c h.1
                  · have : j.val = k + 1 := by omega
                    have h_eq : c = b := by
                      rw [←hj]
                      have h_j_val : j.val = k + 1 := this
                      have h_j_eq : j = ⟨k + 1, by omega⟩ := Fin.eq_of_val_eq h_j_val
                      rw [h_j_eq]
                      rw [b_def]
                    rw [h_eq] at h
                    rw [←b_def] at h
                    exact lt_irrefl b h.2
            exact h_adj (ts_u.get i₂) h_mem h_contra
          -- Both a and b lie in [ts_u.get i₁, ts_u.get i₂].
          have h_ab_in : a ∈ Icc (ts_u.get i₁) (ts_u.get i₂) ∧
                         b ∈ Icc (ts_u.get i₁) (ts_u.get i₂) :=
            ⟨⟨hi_left, hi_right.le⟩, ⟨hi_left.trans (le_of_lt hab), h_b_le⟩⟩
          -- Obtain the corresponding function g from h_cont_on_u.
          obtain ⟨g, hg_cont, hg_eq⟩ := h_cont_on_u i
          -- Restrict it to [a,b] to obtain the desired result.
          exact ⟨g,
                 hg_cont.mono (Icc_subset_Icc h_ab_in.1.1 h_ab_in.2.2),
                 fun t ht => hg_eq ⟨hi_left.trans_lt ht.1, ht.2.trans_le h_b_le⟩⟩


/--
Given an arbitrary terminal value η, construct a piecewise C¹ costate p and prove p(tf)=η and the adjoint equation in the specified sense.
Require only C¹ f and g, a piecewise C¹ state, a piecewise continuous control, and t0<tf.
 -/
lemma exists_adjoint_with_terminal_value (n m : ℕ)
    (f : (Fin (n + m + 1) → ℝ) → Fin n → ℝ)
    (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (t0 tf : ℝ) (x_opt : ℝ → Fin n → ℝ) (u_opt : ℝ → Fin m → ℝ)
    (h_pw_c1_x : PiecewiseC1On x_opt t0 tf)
    (h_pw_cont_u : PiecewiseContinuousOn u_opt t0 tf)
    (h_time : t0 < tf) (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
    (terminalValue : Fin n → ℝ) :
    ∃ p : ℝ → Fin n → ℝ, PiecewiseC1On p t0 tf ∧
      (∀ᵐ t, t ∈ Icc t0 tf →
        deriv p t = -grad_H_x' f g (x_opt t) (u_opt t) (p t) t) ∧
      p tf = terminalValue := by
  -- 1. Right-hand side of the adjoint equation.
  let costate_rhs (t : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
    - grad_H_x' f g (x_opt t) (u_opt t) p t

  -- 2. Supply an arbitrary terminal value; no optimality or free-endpoint transversality condition is used.
  let p_tf : Fin n → ℝ := terminalValue

  -- 3. Use ODE existence and uniqueness to solve the adjoint equation with terminal data.
  -- 3.1. Obtain the common partition list ts from piecewise regularity.
  have h_pw_c1_x' : PiecewiseC1On x_opt t0 tf := h_pw_c1_x
  have h_pw_cont_u' : PiecewiseContinuousOn u_opt t0 tf := h_pw_cont_u
  rcases h_pw_c1_x with ⟨(ts_x : List ℝ), h_sorted_x, h_head_x, h_last_x, h_cont_closed_xopt, h_c1_on_x⟩
  rcases h_pw_cont_u with ⟨(ts_u : List ℝ), h_sorted_u, h_head_u, h_last_u, h_cont_on_u⟩
  obtain ⟨ts, ts_def⟩ : ∃ l : List ℝ, l = (((ts_x ++ ts_u) : List ℝ).mergeSort (· ≤ ·)).dedup := ⟨_, rfl⟩
  -- 3.2. Establish the properties of the partition list ts.
  -- Prove that ts is strictly increasing.
  have h_ts_sorted : ts.Pairwise (fun (x y : ℝ) => x < y) := by
    -- Auxiliary lemma: sorted by ≤ and without duplicates implies sorted by <.
    have sorted_lt_of_le_nodup : ∀ {l : List ℝ}, l.Pairwise (fun (x y : ℝ) => x ≤ y) → l.Nodup → l.Pairwise (fun (x y : ℝ) => x < y) := by
      intro l h_le h_nodup
      induction l with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        rw [List.pairwise_cons] at h_le ⊢
        rw [List.nodup_cons] at h_nodup
        constructor
        · -- Prove x < y for every element y of xs.
          intro y hy
          have x_le_y := h_le.1 y hy
          have x_ne_y  : x ≠ y := fun h => h_nodup.1 (h ▸ hy)
          exact @lt_of_le_of_ne ℝ _ x y x_le_y x_ne_y
        · -- Use induction to show that the tail xs is also sorted by <.
          exact ih h_le.2 h_nodup.2
    apply sorted_lt_of_le_nodup
    · -- Subgoal 1: ts is sorted by ≤.
      have h_merge : List.Pairwise (fun (a b : ℝ) => decide (a ≤ b) = true) ((ts_x ++ ts_u : List ℝ).mergeSort (fun (x y : ℝ) => x ≤ y)) := by
        apply List.pairwise_mergeSort
        · -- Transitivity.
          intro a b c (hab : decide (a ≤ b) = true) (hbc : decide (b ≤ c) = true)
          have hab' : a ≤ b := @of_decide_eq_true (a ≤ b) _ hab
          have hbc' : b ≤ c := @of_decide_eq_true (b ≤ c) _ hbc
          have hac' : a ≤ c := @le_trans ℝ _ a b c hab' hbc'
          exact @decide_eq_true (a ≤ c) _ hac'
        · -- Totality of the order.
          intro (a : ℝ) (b : ℝ)
          rw [Bool.or_eq_true]
          rcases le_total a b with h | h
          · exact Or.inl (@decide_eq_true (a ≤ b) _ h)
          · exact Or.inr (@decide_eq_true (b ≤ a) _ h)
      have h_merge_sorted : List.Pairwise (fun (x y : ℝ) => x ≤ y) ((ts_x ++ ts_u).mergeSort (fun (x y : ℝ) => x ≤ y)) := by
        refine List.Pairwise.imp ?_ h_merge
        intro (a : ℝ) (b : ℝ) (h : decide (a ≤ b) = true)
        exact @of_decide_eq_true (a ≤ b) _ h
      have h_sub : ts <+ ((ts_x ++ ts_u : List ℝ).mergeSort (fun (x y : ℝ) => x ≤ y)) := by
        rw [ts_def]
        exact @List.dedup_sublist ℝ _ ((ts_x ++ ts_u : List ℝ).mergeSort (fun (x y : ℝ) => x ≤ y))
      exact h_merge_sorted.sublist h_sub
    · -- Subgoal 2: ts has no duplicates.
      rw [ts_def]
      exact @List.nodup_dedup ℝ _ ((ts_x ++ ts_u : List ℝ).mergeSort (fun (x y : ℝ) => x ≤ y))

  -- Since t0 belongs to ts_x, it belongs to the merged list.
  have h_t0_mem : List.Mem t0 ts := by
    rw [ts_def]
    apply (List.mem_dedup (a := t0)).mpr
    rw [List.mem_mergeSort]
    apply List.mem_append_left
    cases ts_x with
    | nil =>
      simp at h_head_x
    | cons a l =>
      have h_eq : t0 = a := by
        simp at h_head_x
        exact h_head_x.symm
      rw [h_eq]
      exact List.mem_cons_self

  have h_nonempty : ts ≠ [] := by
    intro h
    rw [h] at h_t0_mem
    exact List.not_mem_nil h_t0_mem
  have h_neg : ts ≠ ([] : List ℝ) := by exact h_nonempty
  have h_nonempty_x : ts_x ≠ [] := by
    intro h; rw [h] at h_head_x; simp at h_head_x
  have h_nonempty_u : ts_u ≠ [] := by
    intro h; rw [h] at h_head_u; simp at h_head_u
  have h_len_x_pos : (0 : ℕ) < ts_x.length := List.length_pos_of_ne_nil h_nonempty_x
  have h_len_u_pos : (0 : ℕ) < ts_u.length := List.length_pos_of_ne_nil h_nonempty_u

  -- Show that the first element of ts equals the initial time t0.
  have h_ts_head : ts.head? = some t0 := by
    -- Show that t0 is the minimum element of ts.
    have h_min : ∀ (x : ℝ), List.Mem x (ts : List ℝ) → t0 ≤ x := by
      let cmp (x y : ℝ) := decide (x ≤ y)
      have h0_x : ts_x.get ⟨(0 : ℕ), h_len_x_pos⟩ = t0 := by
        cases ts_x with
        | nil => contradiction
        | cons a l =>
          have : some a = some t0 := h_head_x
          injection this with h_eq
      have h0_u : ts_u.get ⟨(0 : ℕ), h_len_u_pos⟩ = t0 := by
        cases ts_u with
        | nil => contradiction
        | cons a l =>
          have : some a = some t0 := h_head_u
          injection this with h_eq
      intro x hx
      have h_mem_merge : List.Mem (x : ℝ) ((ts_x ++ ts_u : List ℝ).mergeSort cmp) := by
        have hx' := hx
        rw [ts_def] at hx'
        exact (List.mem_dedup (α := ℝ)).mp hx'
      have h_mem_orig : List.Mem (x : ℝ) (ts_x ++ ts_u : List ℝ) := by
        exact List.mem_mergeSort.mp h_mem_merge
      have h_mem_append := List.mem_append.mp h_mem_orig
      rcases h_mem_append with (h_in_x | h_in_u)
      · -- x ∈ ts_x
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 h_in_x
        have h_i: (0 : ℕ) ≤ i.val := Nat.zero_le i.val
        rcases lt_or_eq_of_le h_i with (h_lt | h_eq)
        · -- 0 < i.val
          have h_lt_fin : (⟨(0 : ℕ), h_len_x_pos⟩ : Fin ts_x.length) < i :=
            Fin.mk_lt_mk.mpr h_lt
          have h1:= List.pairwise_iff_get.mp h_sorted_x
          specialize h1 ⟨(0 : ℕ), h_len_x_pos⟩ i h_lt_fin
          simp at h1
          have h_lt : t0 < ts_x.get i := (congrArg (fun y => y < ts_x.get i) h0_x).mp h1
          exact @le_of_lt ℝ _ t0 (ts_x.get i) h_lt
        · -- i.val = 0
          have i_eq_zero : i = ⟨(0 : ℕ), h_len_x_pos⟩ := Fin.eq_of_val_eq h_eq.symm
          subst i
          rw [h0_x]
      · -- x ∈ ts_u
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 h_in_u
        have : (0 : ℕ) ≤ i.val := Nat.zero_le i.val
        rcases lt_or_eq_of_le this with (h_lt | h_eq)
        · -- 0 < i.val
          have h_lt_fin : (⟨(0 : ℕ), h_len_u_pos⟩ : Fin ts_u.length) < i :=
            Fin.mk_lt_mk.mpr h_lt
          have h1:= List.pairwise_iff_get.mp h_sorted_u
          specialize h1 ⟨(0 : ℕ), h_len_u_pos⟩ i h_lt_fin
          have h_lt : t0 < ts_u.get i := (congrArg (fun y => y < ts_u.get i) h0_u).mp h1
          exact @le_of_lt ℝ _ t0 (ts_u.get i) h_lt
        · -- i.val = 0
          have i_eq_zero : i = ⟨(0 : ℕ), h_len_u_pos⟩ := Fin.eq_of_val_eq h_eq.symm
          subst i
          rw [h0_u]
    cases h_ts : ts with
    | nil => contradiction
    | cons a l =>
      have h_a_le_t0 : a ≤ t0 := by
        have : List.Mem (t0 : ℝ) (ts : List ℝ) := h_t0_mem
        have h_t0_mem' : List.Mem (t0 : ℝ) ((a :: l) : List ℝ) := by
          rw [h_ts] at this
          exact this
        replace h_t0_mem' := List.mem_cons.mp h_t0_mem'
        rcases h_t0_mem' with (h_eq | h_t0_in_l)
        · exact le_of_eq h_eq.symm
        · have h_a_in_ts : List.Mem a ts := by
            rw [h_ts]; exact List.Mem.head l
          have h_t0_le_a := h_min a h_a_in_ts
          have h_a_lt_t0 : a < t0 := by
            have h_t0_in_l : List.Mem t0 l := by assumption
            obtain ⟨i, hi, h_eq⟩ := List.mem_iff_get.1 h_t0_in_l
            have h_len : (0 : ℕ) < ts.length := by
              rw [h_ts]
              show (0 : ℕ) < (l.length + (1 : ℕ))
              apply Nat.succ_pos
            have h_len' : (i : ℕ) + (1 : ℕ) < ts.length := by
              rw [h_ts]
              show (i : ℕ) + (1 : ℕ) < l.length + (1 : ℕ)
              apply Nat.succ_lt_succ
              exact i.isLt
            rw [h_ts] at h_ts_sorted
            have h_pairwise : ∀ (i j : Fin (a :: l).length), i < j → (a :: l).get i < (a :: l).get j :=
              List.pairwise_iff_get.mp h_ts_sorted
            have h_len0 : (0 : ℕ) < (a :: l).length := by rw [← h_ts]; exact h_len
            have h_len1 : i.val + (1 : ℕ) < (a :: l).length := by rw [← h_ts]; exact h_len'
            have h_lt_idx : (⟨(0 : ℕ), h_len0⟩ : Fin (a :: l).length) < ⟨i.val + (1 : ℕ), h_len1⟩ :=
              Fin.mk_lt_mk.mpr (by omega)
            have h_lt := h_pairwise ⟨(0 : ℕ), h_len0⟩ ⟨i.val + (1 : ℕ), h_len1⟩ h_lt_idx
            exact h_lt
          exact @le_of_lt ℝ _ _ _ h_a_lt_t0
      have h_t0_le_a : t0 ≤ a := h_min a (by rw [h_ts]; exact List.Mem.head l)
      have : a = t0 := @le_antisymm ℝ _ a t0 h_a_le_t0 h_t0_le_a
      subst a
      rfl

  -- The last element of ts equals the terminal time tf_opt.
  have h_ts_last : ts.getLast? = some tf := by
    -- Prove tf_opt ∈ ts_x.
    have h_last_val_x := List.getLast?_eq_some_getLast h_nonempty_x
    rw [h_last_x] at h_last_val_x
    injection h_last_val_x with h_eq_x
    have h_tf_in_x : List.Mem tf ts_x := h_eq_x ▸ List.getLast_mem h_nonempty_x
    -- Prove tf_opt ∈ ts_u.
    have h_last_val_u := List.getLast?_eq_some_getLast h_nonempty_u
    rw [h_last_u] at h_last_val_u
    injection h_last_val_u with h_eq_u
    have h_tf_in_u : List.Mem tf ts_u := h_eq_u ▸ List.getLast_mem h_nonempty_u
    -- Prove membership of tf_opt in the merged list.
    have h_tf_in_append : List.Mem tf (ts_x ++ ts_u) := List.mem_append_left _ h_tf_in_x
    have h_tf_in_merge : List.Mem tf ((ts_x ++ ts_u).mergeSort (fun (x y : ℝ) => x ≤ y)) :=
        (List.mem_mergeSort (le := (fun (x y : ℝ) => x ≤ y)) (l := ts_x ++ ts_u) (a := tf)).mpr h_tf_in_append
    -- Show that tf_opt is the maximum element of the merged list.
    have h_tf_max_merge : ∀ (y : ℝ), List.Mem y ((ts_x ++ ts_u).mergeSort (fun (x y : ℝ) => x ≤ y)) → y ≤ tf := by
      intro y hy
      have hy_orig : List.Mem y (ts_x ++ ts_u) := (List.mem_mergeSort (le := (fun (x y : ℝ) => x ≤ y)) (l := ts_x ++ ts_u) (a := y)).mp hy
      have hy_append := List.mem_append.mp hy_orig
      rcases hy_append with (h_in_x | h_in_u)
      · -- y ∈ ts_x
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 h_in_x
        let last_x : Fin ts_x.length := ⟨ts_x.length - (1 : ℕ), by omega⟩
        have h_last_x_eq : ts_x.get last_x = tf := by
          have h := List.getLast?_eq_some_getLast (by exact List.length_pos_iff_ne_nil.mp h_len_x_pos)
          rw [h_last_x] at h
          injection h with h_eq
          have h_last_eq : ts_x.get last_x = ts_x.getLast h_nonempty_x :=
            (List.getLast_eq_getElem h_nonempty_x).symm
          rw [h_last_eq, h_eq]
        have : i.val ≤ ts_x.length - (1 : ℕ) := by have := i.isLt; omega
        rcases lt_or_eq_of_le this with (h_lt | h_eq)
        · have h_lt_fin : i < last_x := Fin.mk_lt_mk.mpr h_lt
          have h1 := List.pairwise_iff_get.mp h_sorted_x
          specialize h1 i last_x h_lt_fin
          rw [←h_last_x_eq]
          exact @le_of_lt ℝ _ _ _ h1
        · have i_eq_last : i = last_x := Fin.eq_of_val_eq h_eq
          rw [i_eq_last, h_last_x_eq]
      · -- The case y ∈ ts_u is analogous.
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 h_in_u
        let last_u : Fin ts_u.length := ⟨ts_u.length - (1 : ℕ), by omega⟩
        have h_last_u_eq : ts_u.get last_u = tf := by
          have h := List.getLast?_eq_some_getLast (by exact List.length_pos_iff_ne_nil.mp h_len_u_pos)
          rw [h_last_u] at h
          injection h with h_eq
          have h_last_eq : ts_u.get last_u = ts_u.getLast h_nonempty_u :=
            (List.getLast_eq_getElem h_nonempty_u).symm
          rw [h_last_eq, h_eq]
        have : i.val ≤ ts_u.length - (1 : ℕ) := by omega
        rcases lt_or_eq_of_le this with (h_lt | h_eq)
        · have h1 := List.pairwise_iff_get.mp h_sorted_u
          specialize h1 i last_u h_lt
          rw [←h_last_u_eq]
          exact @le_of_lt ℝ _ _ _ h1
        · have i_eq_last : i = last_u := Fin.eq_of_val_eq h_eq
          rw [i_eq_last, h_last_u_eq]
    -- tf_opt also belongs to ts.
    have h_tf_in_ts : List.Mem tf ts := by
      rw [ts_def]
      exact (List.mem_dedup (α := ℝ)).mpr h_tf_in_merge
    -- Since ts is strictly increasing, its last element is its maximum, which is tf_opt.
    obtain ⟨a, l', h_ts_eq⟩ := List.exists_cons_of_ne_nil h_nonempty
    have h_last_val : ts.getLast h_nonempty = tf := by
      have h_le : ts.getLast h_nonempty ≤ tf := by
        apply h_tf_max_merge
        apply (List.mem_dedup (α := ℝ)).mp
        rw [← ts_def]
        exact List.getLast_mem h_nonempty
      have h_len_pos : (0 : ℕ) < ts.length := by
        rw [h_ts_eq]
        apply Nat.succ_pos
      have h_ge : tf ≤ ts.getLast h_nonempty := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 h_tf_in_ts
        let last_idx : Fin ts.length := ⟨ts.length - (1 : ℕ), by omega⟩
        have h_i_le_last : i.val ≤ ts.length - (1 : ℕ) := by have := i.isLt; omega
        rcases lt_or_eq_of_le h_i_le_last with (h_lt | h_eq)
        · have h_lt_fin : i < last_idx := Fin.mk_lt_mk.mpr h_lt
          have h1:= List.pairwise_iff_get.mp h_ts_sorted
          specialize h1 i last_idx h_lt_fin
          have h_last_eq : ts.get last_idx = ts.getLast h_nonempty :=
            (List.getLast_eq_getElem h_nonempty).symm
          rw [←h_last_eq]
          exact @le_of_lt ℝ _ _ _ h1
        · have h_last_eq : ts.get i = ts.getLast h_nonempty := by
            rw [List.getLast_eq_getElem h_nonempty]
            congr
            apply Fin.eq_of_val_eq
            rw [h_eq]
          rw [h_last_eq]
      exact @le_antisymm ℝ _ _ _ h_le h_ge
    rw [← h_last_val]
    exact List.getLast?_eq_some_getLast h_nonempty

  -- Show that ts contains at least two distinct time points.
  have h_ts_len_ge_2 : ts.length ≥ (2 : ℕ) := by
    show ts.length ≥ 2
    contrapose! h_time
    have h_len : ts.length = (1 : ℕ) := by
      have h_pos : (0 : ℕ) < ts.length := List.length_pos_iff.mpr h_nonempty
      exact Nat.eq_of_le_of_lt_succ h_pos h_time
    rcases List.length_eq_one_iff.mp h_len with ⟨x, h_eq⟩
    have h_t0 : t0 = x := by
      rw [h_eq] at h_ts_head
      exact Option.some_inj.mp h_ts_head.symm
    have h_tf : tf = x := by
      rw [h_eq] at h_ts_last
      simp at h_ts_last
      exact h_ts_last.symm
    rw [h_t0, h_tf]

  -- 3.3. Construct p:R→(Fin n→R) satisfying piecewise regularity, the adjoint equation a.e., and the terminal condition.
  have h_exists_p : ∃ (p : ℝ → (Fin n → ℝ)),
    PiecewiseC1On p t0 tf ∧
    (∀ (t : ℝ), (t0 ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → deriv p t = costate_rhs t (p t)) ∧
    (p tf = p_tf) := by

    -- Define the number of subintervals.
    set N := ts.length - (1 : ℕ) with N_def
    have h_N_ge_1 : N ≥ (1 : ℕ) := by omega
    set a := ts.get ⟨N, by omega⟩ with a_def

    -- Auxiliary claim: for every k ≤ N, a function p on [ts[k], tf_opt] satisfies the adjoint equation and p(tf_opt)=p_tf.
    have h_exists_suffix : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ p : ℝ → (Fin n → ℝ),
      (∀ (t : ℝ), (ts.get ⟨k, by omega⟩ ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t)) ∧
      ContinuousOn p (Set.Icc (α := ℝ) (ts.get ⟨k, by omega⟩) tf) ∧
      p tf = p_tf := by

      have h_last_val : ts.getLast h_nonempty = tf := by
          have := List.getLast?_eq_some_getLast h_nonempty
          rw [h_ts_last] at this
          injection this with h_eq
          exact h_eq.symm
      -- 1. Construct p:R→(Fin n→R) on [tN,tf], where tN = ts.get⟨N,…⟩ is the last partition point.
      have h_base : ∃ p : ℝ → (Fin n → ℝ),
        (∀ (t : ℝ), (ts.get ⟨N, by omega⟩ ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t)) ∧
        ContinuousOn p (Set.Icc (α := ℝ) (ts.get ⟨N, by omega⟩) tf) ∧
        p tf = p_tf := by
        set a := ts.get ⟨N, by omega⟩ with a_def
        have h_idx_eq : (⟨N, by have := h_N_ge_1; omega⟩ : Fin ts.length) = ⟨ts.length - (1 : ℕ), by omega⟩ :=
          Fin.eq_of_val_eq rfl
        have h_a_eq_last : a = ts.getLast h_nonempty := by
          rw [a_def, h_idx_eq, List.getLast_eq_getElem h_nonempty]
          rfl
        have h_a_eq_tf : a = tf := by rw [h_a_eq_last, h_last_val]
        let p (t : ℝ) : Fin n → ℝ := p_tf + (t - tf) • costate_rhs tf p_tf
        have h_p_tf : p tf = p_tf := by simp [p]
        have h_der_in_t : ∀ (t : ℝ), (a ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t) := by
          intro t ht h_t_no_ts
          have : t = tf := by
            rw [h_a_eq_tf] at ht
            exact @le_antisymm ℝ _ t tf ht.2 ht.1
          subst t
          have h_id : DifferentiableAt ℝ id tf :=
            differentiableAt_id (𝕜 := ℝ) (x := tf)
          have h_sub : DifferentiableAt ℝ (fun t => t - tf) tf := h_id.sub_const tf
          have h_smul : DifferentiableAt ℝ (fun t => (t - tf) • (costate_rhs tf p_tf : Fin n → ℝ)) tf :=
            DifferentiableAt.smul_const (𝕜 := ℝ) h_sub (costate_rhs tf p_tf : Fin n → ℝ)
          have h_const : DifferentiableAt ℝ (fun t => (p_tf : Fin n → ℝ)) tf :=
            differentiableAt_const (𝕜 := ℝ) (E := ℝ) (F := Fin n → ℝ) (x := tf) p_tf
          have h_diff : DifferentiableAt ℝ p tf := by
            exact h_const.add (𝕜 := ℝ) h_smul
          have h_der_eq : deriv p tf = costate_rhs tf p_tf := by
            have h_der_linear : deriv (fun t => (t - tf) • costate_rhs tf p_tf) tf = costate_rhs tf p_tf := by
              have h_sub : DifferentiableAt ℝ (fun t => t - tf) tf :=
                (differentiableAt_id (𝕜 := ℝ) (x := tf)).sub_const tf
              have h_der_sub : deriv (fun t => t - tf) tf = (1 : ℝ) := by
                rw [deriv_sub_const (𝕜 := ℝ) (c := tf)]
                simp
              rw [deriv_smul_const h_sub (costate_rhs tf p_tf), h_der_sub]
              simp
            have h_der_const : deriv (fun t => p_tf) tf = (0 : Fin n → ℝ) := by exact deriv_const tf p_tf
            rw [show p = fun t => p_tf + (t - tf) • (costate_rhs tf p_tf) by ext t; simp [p]]
            calc
              deriv (fun t => p_tf + (t - tf) • costate_rhs tf p_tf) tf = deriv (fun t => p_tf) tf + deriv (fun t => (t - tf) • (costate_rhs tf p_tf)) tf :=
                deriv_add (𝕜 := ℝ) (F := Fin n → ℝ) h_const h_smul
              _ = (0 : Fin n → ℝ) + (costate_rhs tf p_tf) := by
                rw [h_der_const, h_der_linear]
              _ = (costate_rhs tf p_tf) := by simp
          rw [←h_p_tf] at h_der_eq
          exact ⟨h_diff, h_der_eq⟩
        have h_cont : @ContinuousOn ℝ (Fin n → ℝ) _ _ p (Set.Icc (α := ℝ) a tf) := by
          apply ContinuousOn.add (X := ℝ) (M := Fin n → ℝ)
          exact continuousOn_const (α := ℝ) (β := Fin n → ℝ)
          let s := Set.Icc (α := ℝ) a tf
          apply ContinuousOn.smul (Y := ℝ) (M := ℝ) (X := Fin n → ℝ)
          · -- Prove continuity of the scalar term (x - tf_opt).
            apply ContinuousOn.sub (X := ℝ) (G := ℝ)
            · exact continuousOn_id (α := ℝ) (s := s)
            · exact continuousOn_const (α := ℝ) (β := ℝ) (s := s)
          · exact continuousOn_const (α := ℝ) (β := Fin n → ℝ) (s := s)
        exact ⟨p, h_der_in_t, h_cont, h_p_tf⟩

      -- 2. Backward induction: assume the result for k+1 and prove it for k.
      have h_step : ∀ (k : ℕ) (hk : k < N),
        (∃ p : ℝ → (Fin n → ℝ),
          (∀ (t : ℝ), (ts.get ⟨k + (1 : ℕ), by omega⟩ ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ p t ∧
            deriv p t = costate_rhs t (p t)) ∧ ContinuousOn p (Set.Icc (α := ℝ) (ts.get ⟨k + (1 : ℕ), by omega⟩) tf) ∧ p tf = p_tf) →
        ∃ p : ℝ → (Fin n → ℝ),
          (∀ (t : ℝ), (ts.get ⟨k, by omega⟩ ≤ t ∧ t ≤ tf) → ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t)) ∧ ContinuousOn p (Set.Icc (α := ℝ) (ts.get ⟨k, by omega⟩) tf) ∧ p tf = p_tf := by
        intro k hk hp_next
        rcases hp_next with ⟨p_next, h_der_next, h_cont_next, h_eq_next⟩
        set a := ts.get ⟨k, by omega⟩ with a_def
        set b := ts.get ⟨k + (1 : ℕ), by omega⟩ with b_def
        have hab : a < b := by
          have := List.pairwise_iff_get.mp h_ts_sorted
          exact this ⟨k, by omega⟩ ⟨k + (1 : ℕ), by omega⟩ (by exact Nat.lt_add_one k)
        -- Construct a continuous extension g of u_opt on [a,b].
        have h_exists_g : ∃ g : ℝ → (Fin m → ℝ),
          ContinuousOn g (Set.Icc (α := ℝ) a b) ∧ EqOn u_opt g (Set.Ioo (α := ℝ) a b) := by
          have hk' : k < ts.length := by
            have := hk
            rw [N_def] at this
            omega
          have hk1' : k + (1 : ℕ) < ts.length := by
            have hk_lt_last : k < ts.length - (1 : ℕ) := by
              rwa [N_def] at hk
            have hk1 : k + (1 : ℕ) < ts.length := by omega
            exact hk1
          exact exists_continuous_on_prolongement_interval_ab k t0 tf a b ts_x ts_u u_opt
            h_nonempty_u h_sorted_u h_head_u h_last_u h_len_u_pos h_cont_on_u
            ts ts_def h_ts_sorted h_ts_head h_nonempty h_last_val hk' hk1' a_def b_def hab

        rcases h_exists_g with ⟨g1, h_g1_cont, h_g1_eq⟩

        -- Define the time-reversed function F.
        let F (s : ℝ) (q : Fin n → ℝ) : Fin n → ℝ := - grad_H_x' f g (x_opt (a + b - s)) (g1 (a + b - s)) q (a + b - s)
        -- Given a solution p_next on [b,tf_opt], construct a solution p on [a,tf_opt].
        -- Define the vector field G on [a,b].
        let G (t : ℝ) (q : Fin n → ℝ) : Fin n → ℝ := -grad_H_x' f g (x_opt t) (g1 t) q t
        have hG_cont_bivar : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin n → ℝ) _ _ (fun p => G p.1 p.2) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
          have h_ts_lt : ∀ (i j : Fin ts.length), i < j → ts.get i < ts.get j :=
            (@List.pairwise_iff_get ℝ (fun (x y : ℝ) => x < y) ts).mp h_ts_sorted
          have h_subset : Set.Icc (α := ℝ) a b ⊆ Set.Icc (α := ℝ) t0 tf := by
            have h_t0_le_a : t0 ≤ a := by
              have h0 : ts.head h_nonempty = t0 := by
                have h_head' := List.head?_eq_some_head h_nonempty
                rw [h_ts_head] at h_head'
                exact Option.some_inj.mp h_head'.symm
              have hi0 : (0 : ℕ) < ts.length := by omega
              have h_get0 : ts.get ⟨(0 : ℕ), hi0⟩ = ts.head h_nonempty := List.getElem_zero hi0
              by_cases hk0 : k = (0 : ℕ)
              · rw [a_def, ←h0]
                subst hk0
                rw [h0] at h_get0 ⊢
                exact h_get0.ge
              · have h_pos : (0 : ℕ) < k := Nat.pos_of_ne_zero hk0
                have := h_ts_lt ⟨(0 : ℕ), hi0⟩ ⟨k, by omega⟩ h_pos
                rw [←h0, a_def,←h_get0]
                exact @le_of_lt ℝ _ _ _ this
            have h_b_le_tf : b ≤ tf := by
              have h_last : ts.getLast h_nonempty = tf := h_last_val
              have hk1 : k + (1 : ℕ) < ts.length := by omega
              have h_last_idx : Fin ts.length := ⟨ts.length - (1 : ℕ), by omega⟩
              have hk1_le_last : (k + (1 : ℕ)) ≤ ts.length - (1 : ℕ) := by omega
              let last_idx : Fin ts.length := ⟨ts.length - (1 : ℕ), by omega⟩
              have h_last_eq : ts.get last_idx = tf := by
                rw [← h_last_val]
                exact (List.getLast_eq_getElem h_nonempty).symm
              rcases lt_or_eq_of_le hk1_le_last with (hlt | heq)
              · have hb_lt_last : b < ts.get last_idx := h_ts_lt ⟨k + (1 : ℕ), hk1⟩ last_idx hlt
                rw [h_last_eq] at hb_lt_last
                exact @le_of_lt ℝ _ _ _ hb_lt_last
              · rw [b_def, ←h_last_eq]
                have h_eq_idx : (⟨k + (1 : ℕ), hk1⟩ : Fin ts.length) = last_idx := Fin.eq_of_val_eq heq
                rw [h_eq_idx]
            exact @Icc_subset_Icc ℝ _ _ _ _ _ h_t0_le_a h_b_le_tf
          -- Prove continuity of x_opt on [a,b].
          have h_x_cont : @ContinuousOn ℝ (Fin n → ℝ) _ _ x_opt (Set.Icc (α := ℝ) t0 tf) := by convert h_cont_closed_xopt
          have h_x_cont_ab : @ContinuousOn ℝ (Fin n → ℝ) _ _ x_opt (Set.Icc (α := ℝ) a b) :=  h_x_cont.mono h_subset
          -- Define the intermediate map φ(t,q) = (x_opt t, g1 t, q, t).
          let ψ1 : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ := fun p' => (x_opt p'.1, g1 p'.1, p'.2, p'.1)
          have h_ψ1_cont : @ContinuousOn (ℝ × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) _ _ (fun p' => ψ1 p') (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
            have h1 : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin n → ℝ) _ _ (fun p' : ℝ × (Fin n → ℝ) => x_opt p'.1) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
              apply ContinuousOn.comp (α := ℝ × (Fin n → ℝ)) (β := ℝ) (γ := Fin n → ℝ)
              · exact h_x_cont_ab
              · exact @continuousOn_fst ℝ (Fin n → ℝ) _ _ (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ)))
              · -- Show that the projected values lie in the domain of x_opt.
                intro p' hp'
                exact hp'.1
            have h2 : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin m → ℝ) _ _  (fun p' : ℝ × (Fin n → ℝ) => g1 p'.1) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
              apply ContinuousOn.comp (α := ℝ × (Fin n → ℝ)) (β := ℝ) (γ := Fin m → ℝ)
              · exact h_g1_cont
              · exact @continuousOn_fst ℝ (Fin n → ℝ) _ _ (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ)))
              · -- Show that the projected values lie in the domain of x_opt.
                intro p' hp'
                exact hp'.1
            have h3 : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin n → ℝ) _ _ (fun p' : ℝ × (Fin n → ℝ)=> p'.2) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
              @continuousOn_snd ℝ (Fin n → ℝ) _ _ (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ)))
            have h4 : @ContinuousOn (ℝ × (Fin n → ℝ)) ℝ _ _  (fun p' : ℝ × (Fin n → ℝ) => p'.1) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := (@continuous_fst ℝ (Fin n → ℝ) _ _).continuousOn
            have h34 : @ContinuousOn (ℝ × (Fin n → ℝ)) ((Fin n → ℝ) × ℝ) _ _  (fun p' => (p'.2, p'.1)) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
              ContinuousOn.prodMk (α := ℝ × (Fin n → ℝ)) (β := Fin n → ℝ) (γ := ℝ) h3 h4
            have h234 : @ContinuousOn (ℝ × (Fin n → ℝ)) ((Fin m → ℝ) × ((Fin n → ℝ) × ℝ)) _ _ (fun p' => (g1 p'.1, (p'.2, p'.1))) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
              ContinuousOn.prodMk (α := ℝ × (Fin n → ℝ)) (β := Fin m → ℝ) (γ := (Fin n → ℝ) × ℝ) h2 h34
            have h1234 :  @ContinuousOn (ℝ × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) _ _ (fun p' => (x_opt p'.1, (g1 p'.1, (p'.2, p'.1)))) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) :=
              ContinuousOn.prodMk (α := ℝ × (Fin n → ℝ)) (β := Fin n → ℝ) (γ := (Fin m → ℝ) × (Fin n → ℝ) × ℝ) h1 h234
            exact h1234
          -- Key point: continuity of grad_H_x'.
          have h_grad_cont : @Continuous ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) (Fin n → ℝ) _ _ (fun (x, u, p, t) => grad_H_x' f g x u p t) := by
            exact grad_H_x'_continuous n m f g hf_smooth hg_smooth
          let H' (args : (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) : Fin n → ℝ := grad_H_x' f g args.1 args.2.1 args.2.2.1 args.2.2.2
          have hH'_cont : @Continuous ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ) (Fin n → ℝ) _ _ H' := h_grad_cont
          let X := ℝ × (Fin n → ℝ)
          let Y := (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ
          let Z := Fin n → ℝ
          have hHψ1_cont : @ContinuousOn X Z _ _ (fun p => H' (ψ1 p)) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
            show @ContinuousOn X Z _ _ (H' ∘ ψ1) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ)))
            exact @ContinuousOn.comp X Y Z _ _ _ ψ1 (Set.Icc (α := ℝ) a b ×ˢ univ) H' Set.univ hH'_cont.continuousOn h_ψ1_cont (Set.mapsTo_univ ψ1 _)
          have hH'_cont : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin n → ℝ) _ _ (fun p => - H' (ψ1 p)) (Set.Icc (α := ℝ) a b ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
            apply ContinuousOn.neg (G := Fin n → ℝ) (X := ℝ × (Fin n → ℝ))
            exact hHψ1_cont
          exact hH'_cont
        -- Take the compact set K := Icc a b × closedBall 0 1.
        let K := Icc a b ×ˢ closedBall (0 : Fin n → ℝ) 1
        have hK_compact : @IsCompact (ℝ × (Fin n → ℝ)) _ K := by
          apply IsCompact.prod
          · exact isCompact_Icc (α := ℝ)
          · exact isCompact_closedBall (0 : Fin n → ℝ) (1: ℝ)
        have hK_nonempty : K.Nonempty := by
          use (a, 0)
          constructor
          · -- Prove a ∈ Icc a b.
            exact ⟨le_refl a, hab.le⟩
          · -- Prove 0 ∈ closedBall 0 1.
            rw [@Metric.mem_closedBall (Fin n → ℝ) _ (0 : Fin n → ℝ) (0 : Fin n → ℝ) (1 : ℝ)]
            simp only [dist_self, zero_le_one]
        -- The function (t,q) ↦ ‖G t q‖ is continuous on K.
        have hG_cont_on_K : @ContinuousOn (ℝ × (Fin n → ℝ)) (Fin n → ℝ) _ _  (fun tq => G tq.1 tq.2) K :=
          hG_cont_bivar.mono (by
            apply Set.prod_mono_right (α := ℝ) (β := Fin n → ℝ)
            exact Set.subset_univ (@Metric.closedBall (Fin n → ℝ) _ (0 : Fin n → ℝ) (1 : ℝ)))
        have h_cont_norm : ContinuousOn (fun tq => ‖G tq.1 tq.2‖) K :=
          hG_cont_on_K.norm (E := Fin n → ℝ)
        -- Obtain a maximum C.
        have hC_exists : ∃ C, ∀ (tq : ℝ × (Fin n → ℝ)), tq ∈ K → ‖G tq.1 tq.2‖ ≤ C := by
          rcases hK_compact.exists_isMaxOn hK_nonempty h_cont_norm with ⟨⟨t0, q0⟩, ht0, hmax⟩
          use ‖G t0 q0‖
          intro tq htq
          exact hmax htq
        obtain ⟨C₀, hC₀⟩ := hC_exists
        have hC₀_nonneg : 0 ≤ C₀ := by
          have h_mem : (a, 0) ∈ K :=
            ⟨⟨le_refl a, hab.le⟩, mem_closedBall_zero_iff.2 (by simp)⟩
          exact le_trans (norm_nonneg _) (hC₀ (a, 0) h_mem)
        let A (t : ℝ) (q : Fin n → ℝ) := G t q - G t 0
        have hA_linear : ∀ t, IsLinearMap ℝ (A t) := by
          intro t
          have hlinear := grad_H_x'_linear_part f g (x_opt t) (g1 t) t
            hf_smooth hg_smooth
          have hfun : A t = fun q =>
              -(grad_H_x' f g (x_opt t) (g1 t) q t -
                grad_H_x' f g (x_opt t) (g1 t) 0 t) := by
            funext q
            simp only [A, G]
            abel
          rw [hfun]
          constructor
          · intro x y
            rw [hlinear.map_add, neg_add_rev]
            exact add_comm _ _
          · intro c x
            rw [hlinear.map_smul, smul_neg]
        have hA_norm : ∀ t ∈ Icc a b, ∀ q,
            ‖A t q‖ ≤ (2 * C₀) * ‖q‖ := by
          intro t ht q
          by_cases hq : q = 0
          · simp [hq, (hA_linear t).map_zero]
          · have hq_nonzero : ‖q‖ ≠ (0 : ℝ) := norm_ne_zero_iff.mpr hq
            let q' := (‖q‖⁻¹) • q
            have hq'_norm : ‖q'‖ = (1 : ℝ) := by
              simp [q', norm_smul, hq_nonzero]
            have hq'_mem : q' ∈ closedBall (0 : Fin n → ℝ) 1 :=
              mem_closedBall_zero_iff.2 (le_of_eq hq'_norm)
            have h_zero_mem : (0 : Fin n → ℝ) ∈ closedBall 0 1 := by simp
            have hAq'_bound : ‖A t q'‖ ≤ 2 * C₀ := by
              calc
                ‖A t q'‖ = ‖G t q' - G t 0‖ := rfl
                _ ≤ ‖G t q'‖ + ‖G t 0‖ := norm_sub_le _ _
                _ ≤ C₀ + C₀ := add_le_add
                  (hC₀ (t, q') ⟨ht, hq'_mem⟩)
                  (hC₀ (t, 0) ⟨ht, h_zero_mem⟩)
                _ = 2 * C₀ := by ring
            have h_q_eq : q = ‖q‖ • q' := by
              simp [q', smul_smul]
              have h_mul_inv : ‖q‖ * ‖q‖⁻¹ = (1 : ℝ) := by
                simpa using mul_inv_cancel₀ hq_nonzero
              rw [h_mul_inv, one_smul]
            calc
              ‖A t q‖ = ‖A t (‖q‖ • q')‖ := by rw [← h_q_eq]
              _ = ‖q‖ * ‖A t q'‖ := by
                rw [(hA_linear t).map_smul, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (norm_nonneg q)]
              _ ≤ ‖q‖ * (2 * C₀) :=
                mul_le_mul_of_nonneg_left hAq'_bound (norm_nonneg q)
              _ = (2 * C₀) * ‖q‖ := by ring
        let C := 3 * C₀
        have C_nonneg : 0 ≤ C := mul_nonneg (by norm_num) hC₀_nonneg
        have hG_eq_F (t : ℝ) (q : Fin n → ℝ) : G t q = F (a + b - t) q := by simp [G, F]
        -- The affine constant term is bounded by C₀ and the linear part by 2C₀.
        have hG_norm : ∀ t ∈ Icc a b, ∀ q, ‖G t q‖ ≤ C * (1 + ‖q‖) := by
          intro t ht q
          have h_zero_mem : (0 : Fin n → ℝ) ∈ closedBall 0 1 := by simp
          calc
            ‖G t q‖ = ‖G t 0 + A t q‖ := by
              congr 1
              simp only [A]
              abel
            _ ≤ ‖G t 0‖ + ‖A t q‖ := norm_add_le _ _
            _ ≤ C₀ + (2 * C₀) * ‖q‖ := add_le_add
              (hC₀ (t, 0) ⟨ht, h_zero_mem⟩) (hA_norm t ht q)
            _ ≤ C * (1 + ‖q‖) := by
              dsimp [C]
              nlinarith [hC₀_nonneg, norm_nonneg q]
        have hG_lipschitz : ∀ t ∈ Icc a b, ∀ x y, ‖G t x - G t y‖ ≤ C * ‖x - y‖ := by
          intro t ht x y
          have h_eq : G t x - G t y = A t (x - y) := by
            rw [(hA_linear t).map_sub]
            simp only [A]
            abel
          rw [h_eq]
          exact (hA_norm t ht (x - y)).trans <|
            mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [hC₀_nonneg])
              (norm_nonneg (x - y))
        -- Solve the terminal-value problem y(b)=p_end on [a,b].
        let p_end := p_next b
        have hb_mem : b ∈ Icc a b := ⟨hab.le, le_refl b⟩

        -- Use linear ODE existence and uniqueness (Picard–Lindelöf).
        obtain ⟨y, hy_der, hy_cont, hy_init⟩ : ∃ y : ℝ → Fin n → ℝ,
          (∀ t ∈ Icc a b, ¬ List.Mem t (ts : List ℝ) → DifferentiableAt ℝ y t ∧ deriv y t = G t (y t)) ∧
          ContinuousOn y (Icc a b) ∧
          y b = p_end := by

          -- Choose N such that each segment length delta satisfies delta < 1 and C * delta < 1.
          let N1 : ℕ := ⌈(C + 1) * (b - a) + 1⌉₊
          have hN1 : 0 < N1 := by
            have : 0 < (C + 1) * (b - a) + 1 := by positivity
            exact Nat.ceil_pos.mpr this

          let delta : ℝ := (b - a) / N1
          have h_delta_pos : 0 < delta := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN1)
          have h_delta_lt_one : delta < 1 := by
            have h_ceil : (C + 1) * (b - a) + 1 ≤ (N1 : ℝ) := by
              simpa [N1] using Nat.le_ceil ((C + 1) * (b - a) + 1)
            have h_interval_lt : b - a < (N1 : ℝ) := by
              nlinarith [mul_nonneg C_nonneg (sub_nonneg.2 hab.le)]
            exact (div_lt_one (Nat.cast_pos.2 hN1)).2 h_interval_lt
          have h_C_delta_lt_1 : C * delta < 1 := by
            have h_ceil : (C + 1) * (b - a) + 1 ≤ (N1 : ℝ) := by
              simpa [N1] using Nat.le_ceil ((C + 1) * (b - a) + 1)
            have h_ineq : C * (b - a) < (N1 : ℝ) := by
              nlinarith [sub_pos.2 hab]
            dsimp [delta]
            rw [← mul_div_assoc]
            exact (div_lt_one (Nat.cast_pos.2 hN1)).2 h_ineq

          -- Define subdivision points t_i = a + i * delta for i = 0..N.
          let t (i : ℕ) : ℝ := a + i * delta
          have ht_N1 : t N1 = b := by
            dsimp [t, delta]
            field_simp [Nat.cast_ne_zero.mpr hN1.ne']
            ring

          -- Apply Picard–Lindelöf on the rightmost subinterval [t (N1-1), b].
          set a_last := t (N1 - 1) with a_last_def
          set b_last := b with b_last_def
          have hab_last : a_last < b_last := by
            rw [a_last_def, ← ht_N1]
            dsimp [t]
            have hcast : (((N1 - 1 : ℕ) : ℝ)) < (N1 : ℝ) := by
              exact_mod_cast Nat.sub_lt hN1 Nat.zero_lt_one
            nlinarith [mul_lt_mul_of_pos_right hcast h_delta_pos]
          have h_diff : b_last - a_last = delta := by
            rw [← ht_N1, a_last_def]
            unfold t
            have h_N1_pos : (N1 : ℝ) ≥ 1 := by exact_mod_cast hN1
            ring_nf
            have : (N1 : ℝ) - (N1 - 1 : ℕ) = 1 := by
              rw [Nat.cast_sub (by omega)]
              simp
            rw [mul_comm delta]
            rw [← sub_mul]
            rw [this, one_mul]
          have h_len_last_eq : C * (b_last - a_last) = C * delta := by
            rw [h_diff]
          have h_len_last : C * (b_last - a_last) < (1 : ℝ) := by
            rw [h_len_last_eq]; exact h_C_delta_lt_1

          -- Choose a radius R large enough to absorb the affine growth term.
          set R := (C * (1 + ‖p_end‖) + 1) / (1 - C * delta) with R_def
          have h_denom_pos : 0 < 1 - C * delta := sub_pos_of_lt h_C_delta_lt_1
          have hR : 0 ≤ R := by positivity
          -- Define a bound C_bound such that ‖G t q‖ ≤ C_bound in the closed ball.
          let C_bound := C * (1 + ‖p_end‖ + R)

          have h_a_le: a ≤ a_last := by
            rw [a_last_def]; dsimp [t]; exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
          have h_b_le: b_last ≤ b := by
            rw [b_last_def]

          -- Prove boundedness of G on the region.
          have hG_bound_last : ∀ t ∈ Icc a_last b_last, ∀ q ∈ closedBall p_end R, ‖G t q‖ ≤ C_bound := by
            intro t ht q hq
            rw [mem_closedBall_iff_norm] at hq
            have hq_norm : ‖q‖ ≤ ‖p_end‖ + R :=
              calc
                ‖q‖ = ‖p_end + (q - p_end)‖ := by rw [add_sub_cancel]
                _ ≤ ‖p_end‖ + ‖q - p_end‖ := norm_add_le p_end (q - p_end)
                _ ≤ ‖p_end‖ + R := by linarith
            have h_t_in_ab : t ∈ Icc a b := by
              exact Icc_subset_Icc (by linarith) (by linarith) ht
            exact (hG_norm t h_t_in_ab q).trans <|
              mul_le_mul_of_nonneg_left (by linarith) C_nonneg
          -- Construct the IsPicardLindelof instance.
          have hC_bound_nonneg : 0 ≤ C_bound :=
            mul_nonneg C_nonneg (by positivity)
          have hpl_last : IsPicardLindelof G
              (tmin := a_last) (tmax := b_last) ⟨b_last, hab_last.le, le_refl b_last⟩ p_end
              ⟨R, hR⟩ 0 ⟨C_bound, hC_bound_nonneg⟩ ⟨C, C_nonneg⟩ :=
            { lipschitzOnWith := by
                intro t ht
                have h_Lip : LipschitzWith ⟨C, C_nonneg⟩ (G t) :=
                  LipschitzWith.of_dist_le_mul (hG_lipschitz t (by
                  exact Icc_subset_Icc (by linarith) (by linarith) ht))
                apply LipschitzWith.lipschitzOnWith
                exact h_Lip
              continuousOn := by
                intro q _
                -- For fixed q, t ↦ G t q is continuous.
                have h_cont_1: ContinuousOn (fun t => G t q) (Icc a_last b_last) := by
                  let G_bivar := fun (p : ℝ × (Fin n → ℝ)) => G p.1 p.2
                  -- Define the path γ(t) = (t,q).
                  let γ1 (t : ℝ) : ℝ × (Fin n → ℝ) := (t, q)
                  -- Prove continuity of γ on Icc a b using componentwise continuity.
                  have h_γ1_cont : ContinuousOn γ1 (Icc a_last b_last) := by
                    exact continuousOn_id.prodMk (continuousOn_const)
                  show ContinuousOn (G_bivar ∘ γ1) (Icc a_last b_last)
                  apply ContinuousOn.comp (α := ℝ) (β := ℝ × (Fin n → ℝ)) (γ := Fin n → ℝ)
                  · -- G is continuous on its domain by hG_cont_bivar.
                    exact hG_cont_bivar
                  · -- The path γ is continuous.
                    exact h_γ1_cont
                  · -- Image inclusion: γ(Icc a b) ⊆ Icc a b ×ˢ univ.
                    intro t ht
                    simp [γ1]
                    constructor
                    · calc
                        a ≤ a_last := h_a_le
                        _ ≤ t      := ht.1
                    · exact ht.2
                exact h_cont_1
              norm_le := hG_bound_last
              mul_max_le := by
                simp only [sub_self, max_eq_right, sub_nonneg.2 hab_last.le]
                change C_bound * (b_last - a_last) ≤ R - 0
                have h_lhs : C_bound * (b_last - a_last) =
                    C * (1 + ‖p_end‖ + R) * delta := by
                  rw [h_diff]
                rw [h_lhs]
                have h_R_eqn : R * (1 - C * delta) = C * (1 + ‖p_end‖) + 1 := by
                  rw [R_def, div_mul_cancel₀]
                  exact h_denom_pos.ne.symm
                have h_R_expand : R - C * delta * R = C * (1 + ‖p_end‖) + 1 := by
                  rw [← h_R_eqn]
                  ring
                have h_scaled : C * (1 + ‖p_end‖) * delta ≤
                    C * (1 + ‖p_end‖) := by
                  have := mul_le_mul_of_nonneg_left (le_of_lt h_delta_lt_one)
                    (mul_nonneg C_nonneg (by positivity : 0 ≤ 1 + ‖p_end‖))
                  nlinarith
                calc
                  C * (1 + ‖p_end‖ + R) * delta =
                      C * (1 + ‖p_end‖) * delta + C * delta * R := by ring
                  _ ≤ C * (1 + ‖p_end‖) + C * delta * R :=
                    add_le_add h_scaled (le_refl _)
                  _ ≤ R - 0 := by simp; linarith
            }

          -- Apply Picard–Lindelöf to obtain y_last on [a_last,b].
          have h_sol_last := hpl_last.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
          rcases h_sol_last with ⟨y_last, hy_last0, hy_last⟩
          -- Convert HasDerivWithinAt to differentiability and derivative statements as needed.
          have hy_last_der : ∀ t ∈ Ioo a_last b, ¬List.Mem t ts → DifferentiableAt ℝ y_last t ∧ deriv y_last t = G t (y_last t) := by
            intros t ht h_not_ts
            have h_within := hy_last t (Ioo_subset_Icc_self ht)
            have h_nhds : Icc a_last b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
            let h_at := h_within.hasDerivAt h_nhds
            exact ⟨h_at.differentiableAt, h_at.deriv⟩
          have hy_last_cont : ContinuousOn y_last (Icc a_last b) :=
            fun t ht => (hy_last t ht).continuousWithinAt
          have hy_last_eq : y_last b = p_end := hy_last0

          -- Perform backward induction from i = N1-2 down to 0.
          have h_exists_for_i : ∀ i ≤ N1 - 1,
            ∃ y : ℝ → Fin n → ℝ,
            (∀ s ∈ Ioo (t i) b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s)) ∧ ContinuousOn y (Icc (t i) b) ∧ y b = p_end := by
            -- Base case: i = N1 - 1.
            have h_base : ∃ y, (∀ s ∈ Ioo (t (N1-1)) b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s)) ∧
            ContinuousOn y (Icc (t (N1-1)) b) ∧ y b = p_end := by
              rw [a_last_def] at hy_last_der
              exact ⟨y_last, hy_last_der, hy_last_cont, hy_last_eq⟩
            -- Induction step: given a solution for i+1, construct one for i.
            have h_step : ∀ i, i < N1 - 1 →
            (∃ y_next, (∀ s ∈ Ioo (t (i+1)) b, ¬Mem s ts → DifferentiableAt ℝ y_next s ∧ deriv y_next s = G s (y_next s)) ∧
            ContinuousOn y_next (Icc (t (i+1)) b) ∧ y_next b = p_end) →
            ∃ y, (∀ s ∈ Ioo (t i) b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s)) ∧ ContinuousOn y (Icc (t i) b) ∧ y b = p_end := by
              intro i hi h_next
              rcases h_next with ⟨y_next, hy_next_der, hy_next_cont, hy_next_eq⟩
              set a_i := t i with ai_def
              set b_i := t (i+1) with bi_def
              have hab_i : a_i < b_i := by
                rw [ai_def, bi_def]
                dsimp [t]
                have hcast : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i
                nlinarith [mul_lt_mul_of_pos_right hcast h_delta_pos]
              have h_diff_i : b_i - a_i = delta := by
                rw [bi_def, ai_def]
                simp [t]
                ring
              have h_len_i_eq : C * (b_i - a_i) = C * delta := by
                rw [h_diff_i]
              have h_len_i : C * (b_i - a_i) < 1 := by
                rw [h_len_i_eq]; exact h_C_delta_lt_1

              let p_end_i := y_next b_i
              set R_i := (C * (1 + ‖p_end_i‖) + 1) /
                (1 - C * delta) with R_i_def
              have hR_i : 0 ≤ R_i := by positivity
              let C_bound_i := C * (1 + ‖p_end_i‖ + R_i)

              have h_a_le: a ≤ a_i := by
                rw [ai_def]; dsimp [t]; exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))
              have h_b_le: b_i ≤ b := by
                rw [bi_def]; dsimp [t]
                have h_b_eq_tN1 : b = t N1 := by rw [← b_last_def, ht_N1]
                rw [h_b_eq_tN1]
                unfold t
                rw [add_le_add_iff_left]
                apply mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt (by omega)) (le_of_lt h_delta_pos)

              -- Prove boundedness of G on the subregion.
              have hG_bound_i : ∀ t ∈ Icc a_i b_i, ∀ q ∈ closedBall p_end_i R_i, ‖G t q‖ ≤ C_bound_i := by
                intro t ht q hq
                rw [mem_closedBall_iff_norm] at hq
                have hq_norm : ‖q‖ ≤ ‖p_end_i‖ + R_i :=
                  calc
                    ‖q‖ = ‖p_end_i + (q - p_end_i)‖ := by rw [add_sub_cancel]
                    _ ≤ ‖p_end_i‖ + ‖q - p_end_i‖ := norm_add_le p_end_i (q - p_end_i)
                    _ ≤ ‖p_end_i‖ + R_i := by linarith
                have h_t_in_ab : t ∈ Icc a b := by
                  exact Icc_subset_Icc (by linarith) (by linarith) ht
                exact (hG_norm t h_t_in_ab q).trans <|
                  mul_le_mul_of_nonneg_left (by linarith) C_nonneg

              -- Construct the IsPicardLindelof instance.
              have hC_bound_i_nonneg : 0 ≤ C_bound_i :=
                mul_nonneg C_nonneg (by positivity)
              have hpl_i : IsPicardLindelof G
                  (tmin := a_i) (tmax := b_i) ⟨b_i, hab_i.le, le_refl b_i⟩ p_end_i
                  ⟨R_i, hR_i⟩ 0 ⟨C_bound_i, hC_bound_i_nonneg⟩ ⟨C, C_nonneg⟩ :=
                { lipschitzOnWith := by
                    intro t ht
                    have h_Lip : LipschitzWith ⟨C, C_nonneg⟩ (G t) :=
                      LipschitzWith.of_dist_le_mul (hG_lipschitz t (by
                      exact Icc_subset_Icc (by linarith) (by linarith) ht))
                    apply LipschitzWith.lipschitzOnWith
                    exact h_Lip
                  continuousOn := by
                    intro q _
                    -- For fixed q, t ↦ G t q is continuous.
                    have h_cont_1: ContinuousOn (fun t => G t q) (Icc a_i b_i) := by
                      let G_bivar := fun (p : ℝ × (Fin n → ℝ)) => G p.1 p.2
                      -- Define the path γ(t) = (t,q).
                      let γ1 (t : ℝ) : ℝ × (Fin n → ℝ) := (t, q)
                      -- Prove continuity of γ on Icc a b using componentwise continuity.
                      have h_γ1_cont : ContinuousOn γ1 (Icc a_i b_i) := by
                        exact continuousOn_id.prodMk (continuousOn_const)
                      show ContinuousOn (G_bivar ∘ γ1) (Icc a_i b_i)
                      apply ContinuousOn.comp (α := ℝ) (β := ℝ × (Fin n → ℝ)) (γ := Fin n → ℝ)
                      · -- G is continuous on its domain by hG_cont_bivar.
                        exact hG_cont_bivar
                      · -- The path γ is continuous.
                        exact h_γ1_cont
                      · -- Image inclusion: γ(Icc a b) ⊆ Icc a b ×ˢ univ.
                        intro t ht
                        simp [γ1]
                        constructor
                        · exact h_a_le.trans (mem_Icc.1 ht).1
                        · exact le_trans (mem_Icc.1 ht).2 h_b_le
                    exact h_cont_1
                  norm_le := hG_bound_i
                  mul_max_le := by
                    simp only [sub_self, max_eq_right, sub_nonneg.2 hab_i.le]
                    change C_bound_i * (b_i - a_i) ≤ R_i - 0
                    have h_C_mul_le_R_i : C_bound_i * (b_i - a_i) ≤ R_i :=
                      calc
                        C_bound_i * (b_i - a_i) =
                            C * (1 + ‖p_end_i‖ + R_i) * delta := by
                          unfold C_bound_i
                          rw [h_diff_i]
                        _ = C * (1 + ‖p_end_i‖) * delta +
                            C * delta * R_i := by ring
                        _ ≤ C * (1 + ‖p_end_i‖) + C * delta * R_i := by
                          have := mul_le_mul_of_nonneg_left (le_of_lt h_delta_lt_one)
                            (mul_nonneg C_nonneg
                              (by positivity : 0 ≤ 1 + ‖p_end_i‖))
                          exact add_le_add (by nlinarith) (le_refl _)
                        _ ≤ R_i := by
                          have h_eq : R_i * (1 - C * delta) =
                              C * (1 + ‖p_end_i‖) + 1 := by
                            rw [R_i_def, div_mul_cancel₀]
                            exact (sub_pos_of_lt h_C_delta_lt_1).ne'
                          nlinarith
                    simpa using h_C_mul_le_R_i
                }

              -- Apply Picard–Lindelöf to obtain y_local on [a_i,b_i].
              have h_sol_i := hpl_i.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
              rcases h_sol_i with ⟨y_local, hy_local0, hy_local⟩

              -- Concatenate the functions.
              let y (t : ℝ) : Fin n → ℝ := if t ≤ b_i then y_local t else y_next t
              have h_bi_lt_b : b_i < b := by
                have h_idx : i + 1 < N1 := Nat.add_lt_of_lt_sub hi
                calc
                  b_i = t (i + 1) := bi_def
                  _ < t N1 := by
                    have h_cast : ((i + 1 : ℕ) : ℝ) < (N1 : ℝ) :=
                      Nat.cast_lt.mpr h_idx
                    dsimp [t]
                    nlinarith [mul_lt_mul_of_pos_right h_cast h_delta_pos]
                  _ = b := ht_N1

              -- Show that y is differentiable on [a_i,b] in the required sense and satisfies the equation.
              have hy_der : ∀ s ∈ Ioo a_i b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s) := by
                -- Prove differentiability of y at b_i in the required sense.
                have h_der_bi : DifferentiableAt ℝ y b_i ∧ deriv y b_i = G b_i (y b_i) := by
                  -- The left derivative comes from y_local.
                  have h_left : HasDerivWithinAt y (G b_i (y b_i)) (Icc a_i b_i) b_i := by
                    have h_bi_mem : b_i ∈ Icc a_i b_i := ⟨hab_i.le, le_refl b_i⟩
                    have h_eq_on : ∀ x ∈ Icc a_i b_i, y x = y_local x :=
                      fun x hx => by simp [y, hx.2]
                    have h_eq_at : y b_i = y_local b_i := by simp [y]
                    have h_der := hy_local b_i h_bi_mem
                    have h_der' : HasDerivWithinAt y_local (G b_i (y b_i)) (Icc a_i b_i) b_i := by
                      rw [h_eq_at]
                      exact h_der
                    exact h_der'.congr h_eq_on h_eq_at
                  have h_left_tendsto := hasDerivWithinAt_iff_tendsto_slope.mp h_left
                  -- The right derivative comes from y_next by the induction hypothesis.
                  have h_right : HasDerivWithinAt y (G b_i (y b_i)) (Icc b_i b) b_i := by
                    have h_der_right : HasDerivWithinAt y_next (G b_i (y_next b_i)) (Icc b_i b) b_i := by
                      have h_not_mem : ∀ s ∈ Ioo b_i b, ¬Mem s ts := by
                        intro s hs hmem
                        have hmem_in : s ∈ ts := hmem
                        rw [List.mem_iff_get] at hmem_in
                        rcases hmem_in with ⟨j, hj_eq⟩
                        have h_pairwise := List.pairwise_iff_get.mp h_ts_sorted
                        have hs_gt : a < s := lt_trans (h_a_le.trans_lt hab_i) hs.1
                        have hs_lt : s < b := hs.2
                        have hk_len : k < ts.length := by omega
                        have hk1_len : k + 1 < ts.length := by omega
                        have hk_lt_j : k < j.val := by
                          by_contra h_not
                          have h_le : j.val ≤ k := not_lt.mp h_not
                          have hs_le_a : s ≤ a := by
                            rcases eq_or_lt_of_le h_le with h_eq | h_lt
                            · have h_j_eq : j = ⟨k, hk_len⟩ := Fin.ext h_eq
                              have h1 : ts.get j = ts.get ⟨k, hk_len⟩ :=
                                congrArg ts.get h_j_eq
                              have h2 : ts.get ⟨k, hk_len⟩ = a := a_def.symm
                              rw [h1, h2] at hj_eq
                              exact le_of_eq hj_eq.symm
                            · have h_lt_fin : j < ⟨k, hk_len⟩ := h_lt
                              have h_val : ts.get j < ts.get ⟨k, hk_len⟩ :=
                                h_pairwise j ⟨k, hk_len⟩ h_lt_fin
                              have h2 : ts.get ⟨k, hk_len⟩ = a := a_def.symm
                              rw [hj_eq, h2] at h_val
                              exact le_of_lt h_val
                          linarith
                        have hj_lt_k1 : j.val < k + 1 := by
                          by_contra h_not
                          have h_le : k + 1 ≤ j.val := not_lt.mp h_not
                          have hb_le_s : b ≤ s := by
                            rcases eq_or_lt_of_le h_le with h_eq | h_lt
                            · have h_j_eq : j = ⟨k + 1, hk1_len⟩ := Fin.ext h_eq.symm
                              have h1 : ts.get j = ts.get ⟨k + 1, hk1_len⟩ :=
                                congrArg ts.get h_j_eq
                              have h2 : ts.get ⟨k + 1, hk1_len⟩ = b :=
                                Eq.trans b_def.symm b_last_def
                              rw [h1, h2] at hj_eq
                              exact le_of_eq hj_eq
                            · have h_lt_fin : (⟨k + 1, hk1_len⟩ : Fin ts.length) < j :=
                                h_lt
                              have h_val : ts.get ⟨k + 1, hk1_len⟩ < ts.get j :=   h_pairwise ⟨k + 1, hk1_len⟩ j h_lt_fin
                              have h2 : ts.get ⟨k + 1, hk1_len⟩ = b :=
                                Eq.trans b_def.symm b_last_def
                              rw [h2, hj_eq] at h_val
                              exact le_of_lt h_val
                          linarith
                        omega

                      let f' := fun s => G s (y_next s)
                      have h_tendsto : Tendsto f' (nhdsWithin b_i (Ico b_i b \ {b_i})) (nhds (f' b_i)) := by
                        have h_maps : Set.MapsTo (fun s => (s, y_next s)) (Icc b_i b) (Icc a b_last ×ˢ Set.univ) := by
                          intro s hs
                          simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
                          exact ⟨h_a_le.trans (hab_i.le.trans hs.1), hs.2.trans (le_of_eq b_last_def.symm)⟩
                        have h_inner : ContinuousOn (fun s => (s, y_next s)) (Icc b_i b) := ContinuousOn.prodMk continuousOn_id hy_next_cont
                        have h_comp : ContinuousOn ((fun p : ℝ × (Fin n → ℝ) => G p.1 p.2) ∘ fun s => (s, y_next s)) (Icc b_i b) :=
                          ContinuousOn.comp hG_cont_bivar h_inner h_maps
                        have h_cont_at := h_comp b_i (left_mem_Icc.mpr h_bi_lt_b.le)
                        apply Tendsto.mono_left h_cont_at
                        apply nhdsWithin_mono
                        intro x hx
                        exact ⟨hx.1.1, hx.1.2.le⟩
                      have h_deriv_Ico : HasDerivWithinAt y_next (f' b_i) (Ico b_i b) b_i := by
                        rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
                        intro c hc
                        -- Bound the error in F' by c when approaching b_i.
                        have h_ev : ∀ᶠ s in nhdsWithin b_i (Ico b_i b \ {b_i}), dist (f' s) (f' b_i) ≤ c := by
                          have h_eventually : ∀ᶠ s in nhdsWithin b_i (Ico b_i b \ {b_i}), dist (f' s) (f' b_i) < c := by
                            exact h_tendsto.eventually (Metric.ball_mem_nhds _ hc)
                          exact h_eventually.mono fun s hs => le_of_lt hs
                        have h_ev2 : ∀ᶠ s in nhdsWithin b_i (Ico b_i b \ {b_i}), ‖f' s - f' b_i‖ ≤ c := by
                          filter_upwards [h_ev] with s hs
                          rwa [dist_eq_norm] at hs
                        -- Extract an explicit radius δ for the topological neighborhood.
                        rw [eventually_nhdsWithin_iff] at h_ev ⊢
                        rw [Metric.eventually_nhds_iff] at h_ev ⊢
                        obtain ⟨δ, hδ, h_ball⟩ := h_ev
                        let δ' := min δ ((b - b_i) / 2)
                        have hδ' : 0 < δ' :=
                          lt_min hδ (by exact div_pos (sub_pos_of_lt h_bi_lt_b) zero_lt_two)
                        refine ⟨δ', hδ', fun x hx_in hx_mem => ?_⟩
                        by_cases h_eq : x = b_i
                        · simp [h_eq]
                        · have h_gt : b_i < x :=
                            lt_of_le_of_ne hx_mem.1 (Ne.symm h_eq)
                          have hx_mem' : x ∈ Ico b_i b \ {b_i} := ⟨hx_mem, h_eq⟩
                          have hx_in_δ : dist x b_i < δ :=
                            lt_of_lt_of_le hx_in (min_le_left δ ((b - b_i)/2))
                          have h_bound := h_ball hx_in_δ hx_mem'
                          rw [dist_eq_norm] at h_bound
                          -- Define an auxiliary function.
                          let F t := y_next t - (t - b_i) • f' b_i
                          -- Continuity.
                          have h_cont_F : ContinuousOn F (Icc b_i x) := by
                            apply ContinuousOn.sub
                            · exact hy_next_cont.mono (Icc_subset_Icc le_rfl (by linarith [h_gt, hx_mem.2]))
                            · exact (continuous_id.sub continuous_const).continuousOn.smul continuousOn_const
                          -- Differentiability.
                          have h_deriv_F : ∀ t ∈ Ioo b_i x, HasDerivAt F (f' t - f' b_i) t := by
                            intro t ht
                            have ht_ioo : t ∈ Ioo b_i b := ⟨ht.1, lt_trans ht.2 hx_mem.2⟩
                            have hd1 := (hy_next_der t ht_ioo (h_not_mem t ht_ioo)).1.hasDerivAt
                            rw [(hy_next_der t ht_ioo (h_not_mem t ht_ioo)).2] at hd1
                            have hd2 : HasDerivAt (fun t => (t - b_i) • f' b_i) (f' b_i) t :=
                              (hasDerivAt_id t).sub_const b_i |>.smul_const (f' b_i) |>.congr_deriv (by simp)
                            exact hd1.sub hd2
                          -- Upper bound on the derivative.
                          have h_bound_F' : ∀ t ∈ Ioo b_i x, ‖f' t - f' b_i‖ ≤ c := by
                            intro t ht
                            have ht_ico : t ∈ Ico b_i b \ {b_i} := ⟨⟨le_of_lt ht.1, lt_trans ht.2 hx_mem.2⟩, ne_of_gt ht.1⟩
                            have h_t_dist : dist t b_i = t - b_i := by
                              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
                            have h_t_lt_x : t - b_i < x - b_i := by linarith [ht.2]
                            have h_x_lt_delta' : x - b_i < δ' := by
                              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr
                              h_gt)] at hx_in
                              exact hx_in
                            have h_t_lt_delta : t - b_i < δ :=
                              lt_of_lt_of_le (h_t_lt_x.trans h_x_lt_delta') (min_le_left δ ((b - b_i)/2))
                            exact h_ball (by rwa [h_t_dist]) ⟨⟨le_of_lt ht.1, lt_trans ht.2 hx_mem.2⟩, ne_of_gt ht.1⟩

                          -- Invoke the standard vector mean-value inequality on a convex set.
                          have h_mvt_ioo : ∀ u ∈ Ioo b_i x, ∀ v ∈ Ioo b_i x, ‖F v - F u‖ ≤ c * ‖v - u‖ := by
                            intro u hu v hv
                            apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioo b_i x)
                            · intro t ht
                              exact (h_deriv_F t ht).differentiableAt
                            · intro t ht
                              have hd := h_deriv_F t ht
                              rw [hd.deriv]
                              exact h_bound_F' t ht
                            · exact convex_Ioo b_i x
                            · exact hu
                            · exact hv
                          -- Prove nontriviality (NeBot) of the neighborhood filter used in the limit.
                          have h_neBot_x : (nhdsWithin x (Ioo b_i x)).NeBot := by
                            rw [← mem_closure_iff_nhdsWithin_neBot]
                            rw [closure_Ioo h_gt.ne]
                            exact right_mem_Icc.mpr h_gt.le
                          have h_neBot_b : (nhdsWithin b_i (Ioo b_i x)).NeBot := by
                            rw [← mem_closure_iff_nhdsWithin_neBot]
                            rw [closure_Ioo h_gt.ne]
                            exact left_mem_Icc.mpr h_gt.le
                          -- Fix u and let v approach the right endpoint x from within the interval.
                          have h_mvt_x : ∀ u ∈ Ioo b_i x, ‖F x - F u‖ ≤ c * ‖x - u‖ := by
                            intro u hu
                            have hc_F : Tendsto F (nhdsWithin x (Ioo b_i x)) (nhds (F x)) := by
                              apply Tendsto.mono_left (h_cont_F x (right_mem_Icc.mpr h_gt.le))
                              exact nhdsWithin_mono x Ioo_subset_Icc_self
                            have h_id : Tendsto (fun v => v) (nhdsWithin x (Ioo b_i x)) (nhds x) :=
                              tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
                            have h_lhs : Tendsto (fun v => ‖F v - F u‖) (nhdsWithin x (Ioo b_i x)) (nhds ‖F x - F u‖) :=
                              Tendsto.norm (Tendsto.sub hc_F tendsto_const_nhds)
                            have h_rhs : Tendsto (fun v => c * ‖v - u‖) (nhdsWithin x (Ioo b_i x)) (nhds (c * ‖x - u‖)) :=
                              Tendsto.const_mul c (Tendsto.norm (Tendsto.sub h_id tendsto_const_nhds))
                            haveI : (nhdsWithin x (Ioo b_i x)).NeBot := h_neBot_x
                            apply le_of_tendsto_of_tendsto h_lhs h_rhs ?_
                            apply eventually_nhdsWithin_of_forall
                            intro v hv
                            exact h_mvt_ioo u hu v hv
                          -- Let u approach the left endpoint b_i from within the interval.
                          have h_mvt_final : ‖F x - F b_i‖ ≤ c * ‖x - b_i‖ := by
                            have hc_F : Tendsto F (nhdsWithin b_i (Ioo b_i x)) (nhds (F b_i)) := by
                              apply Tendsto.mono_left (h_cont_F b_i (left_mem_Icc.mpr h_gt.le))
                              exact nhdsWithin_mono b_i Ioo_subset_Icc_self
                            have h_id : Tendsto (fun u => u) (nhdsWithin b_i (Ioo b_i x)) (nhds b_i) :=
                              tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
                            have h_lhs : Tendsto (fun u => ‖F x - F u‖) (nhdsWithin b_i (Ioo b_i x)) (nhds ‖F x - F b_i‖) :=
                              Tendsto.norm (Tendsto.sub tendsto_const_nhds hc_F)
                            have h_rhs : Tendsto (fun u => c * ‖x - u‖) (nhdsWithin b_i (Ioo b_i x)) (nhds (c * ‖x - b_i‖)) :=
                              Tendsto.const_mul c (Tendsto.norm (Tendsto.sub tendsto_const_nhds h_id))
                            haveI : (nhdsWithin b_i (Ioo b_i x)).NeBot := h_neBot_b
                            refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
                            apply eventually_nhdsWithin_of_forall
                            intro u hu
                            exact h_mvt_x u hu
                          have h_Fb : F b_i = y_next b_i := by
                            dsimp [F]
                            rw [sub_self, zero_smul, sub_zero]
                          have h_Fx : F x = y_next x - (x - b_i) • f' b_i := rfl
                          rw [h_Fb, h_Fx] at h_mvt_final
                          have h_reorder : y_next x - (x - b_i) • f' b_i - y_next b_i = y_next x - y_next b_i - (x - b_i) • f' b_i := by
                            rw [sub_right_comm]
                          rw [h_reorder] at h_mvt_final
                          exact h_mvt_final
                      have h_inter : Ico b_i b = Icc b_i b ∩ Iio b := by
                        ext x; simp [Set.mem_Ico, Set.mem_Icc, Set.mem_Iio]; exact fun h1 h2 => le_of_lt h1
                      have h_Iio_mem : Iio b ∈ nhds b_i :=
                        IsOpen.mem_nhds isOpen_Iio h_bi_lt_b
                      rw [h_inter] at h_deriv_Ico
                      exact (hasDerivWithinAt_inter h_Iio_mem).mp h_deriv_Ico
                    have h_eq : ∀ t ∈ Icc b_i b, y t = y_next t := by
                      intro t ht
                      by_cases h_eq : t = b_i
                      · rw [h_eq]
                        simp [y, hy_local0]
                        rfl
                      · have h_ne : t ≠ b_i := by intro h; apply h_eq; exact h
                        have h_gt : b_i < t := lt_of_le_of_ne ht.1 h_ne.symm
                        simp [y, not_le.mpr h_gt]
                    have h_eq_at : y b_i = y_next b_i := h_eq b_i (left_mem_Icc.mpr h_bi_lt_b.le)
                    exact (h_der_right.congr h_eq h_eq_at).congr_deriv (by rw [h_eq_at])
                  -- Express HasDerivWithinAt as a difference-quotient limit.
                  have h_right_tendsto := hasDerivWithinAt_iff_tendsto_slope.mp h_right
                  -- Equal left and right limits yield the full limit.
                  have h_tendsto : Tendsto (slope y b_i) (nhdsWithin b_i {b_i}ᶜ) (nhds (G b_i (y b_i))) := by
                    have h_target_split : nhdsWithin b_i {b_i}ᶜ = nhdsWithin b_i (Iio b_i) ⊔ nhdsWithin b_i (Ioi b_i) := by
                      rw [← nhdsWithin_union]
                      congr
                      ext x
                      exact ne_iff_lt_or_gt
                    rw [h_target_split]
                    apply tendsto_sup.mpr
                    constructor
                    · -- Prove the left-hand limit.
                      rw [Metric.tendsto_nhds] at h_left_tendsto ⊢
                      intro ε hε
                      have h_le : nhdsWithin b_i (Iio b_i) ≤ nhdsWithin b_i (Icc a_i b_i \ {b_i}) := by
                        apply nhdsWithin_le_of_mem
                        have h1 : Ioi a_i ∈ nhds b_i ⊓ 𝓟 (Iio b_i) :=
                          Filter.mem_inf_of_left (Ioi_mem_nhds hab_i)
                        have h2 : Iio b_i ∈ nhds b_i ⊓ 𝓟 (Iio b_i) :=
                          Filter.mem_inf_of_right (Filter.mem_principal.mpr (fun _ h => h))
                        refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
                        rintro x ⟨hx1, hx2⟩
                        exact ⟨⟨le_of_lt hx1, le_of_lt hx2⟩, ne_of_lt hx2⟩
                      exact Filter.Eventually.filter_mono h_le (h_left_tendsto ε hε)
                    · -- Prove the right-hand limit.
                      apply Filter.Tendsto.mono_left h_right_tendsto
                      apply nhdsWithin_le_of_mem
                      have h1 : Iio b ∈ nhds b_i ⊓ 𝓟 (Ioi b_i) :=
                        Filter.mem_inf_of_left (IsOpen.mem_nhds isOpen_Iio h_bi_lt_b)
                      have h2 : Ioi b_i ∈ nhds b_i ⊓ 𝓟 (Ioi b_i) :=
                        Filter.mem_inf_of_right (Filter.mem_principal.mpr (fun _ h => h))
                      refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
                      rintro x ⟨hx1, hx2⟩
                      exact ⟨⟨le_of_lt hx2, le_of_lt hx1⟩, hx2.ne.symm⟩
                  -- Obtain differentiability from the limit definition.
                  have h_der : HasDerivAt y (G b_i (y b_i)) b_i :=
                    hasDerivAt_iff_tendsto_slope.mpr h_tendsto
                  exact ⟨h_der.differentiableAt, h_der.deriv⟩
                -- Main proof.
                intro s hs h_not_ts
                by_cases h_lt : s < b_i
                · -- Case s < b_i.
                  have hs' : s ∈ Ioo a_i b_i := ⟨hs.1, h_lt⟩
                  have h_der := hy_local s (Ioo_subset_Icc_self hs')
                  have h_nhds : Icc a_i b_i ∈ nhds s := Icc_mem_nhds hs'.1 hs'.2
                  have h_at := h_der.hasDerivAt h_nhds
                  have h_eq : y =ᶠ[nhds s] y_local :=
                    eventually_of_mem (Icc_mem_nhds hs'.1 hs'.2) (fun t ht => if_pos ht.2)
                  have h_ys : y s = y_local s := by
                    have h_ys' : y s = if s ≤ b_i then y_local s else y_next s := rfl
                    rw [h_ys', if_pos h_lt.le]
                  exact ⟨h_at.differentiableAt.congr_of_eventuallyEq h_eq,
                         by rw [Filter.EventuallyEq.deriv_eq h_eq, h_at.deriv, h_ys]⟩
                · by_cases h_eq : s = b_i
                  · rw [←h_eq] at h_der_bi
                    exact h_der_bi
                  · -- Case s > b_i.
                    have h_ge : b_i ≤ s := not_lt.mp h_lt
                    have h_gt : s > b_i := by
                      exact lt_of_le_of_ne h_ge (Ne.symm h_eq)
                    have hs' : s ∈ Ioo b_i b := ⟨h_gt, hs.2⟩
                    have h_der := hy_next_der s hs' h_not_ts
                    have h_nhds : Icc b_i b ∈ nhds s := Icc_mem_nhds hs'.1 hs'.2
                    have h_eq : y =ᶠ[nhds s] y_next :=
                      eventually_of_mem (Ioc_mem_nhds h_gt hs.2) (fun t ht => if_neg (not_le_of_gt ht.1))
                    have h_ys : y s = y_next s := by
                      have h_ys' : y s = if s ≤ b_i then y_local s else y_next s := rfl
                      rw [h_ys', if_neg (not_le.mpr h_gt)]
                    exact ⟨h_der.1.congr_of_eventuallyEq h_eq,
                           by rw [Filter.EventuallyEq.deriv_eq h_eq]
                              rw [h_der.2, ←h_ys]⟩
              -- Prove continuity of y.
              have hy_cont : ContinuousOn y (Icc a_i b) := by
                have hc1 : ContinuousOn y_local (Icc a_i b_i) :=
                  fun t ht => (hy_local t ht).continuousWithinAt
                -- Show that the piecewise function y agrees with y_local on the left subinterval.
                have heq1 : Set.EqOn y y_local (Icc a_i b_i) := by
                  intro t ht
                  have h_eval : y t = if t ≤ b_i then y_local t else y_next t := rfl
                  rw [h_eval, if_pos ht.2]
                -- Use EqOn to transfer local continuity to y.
                have h_cont1 : ContinuousOn y (Icc a_i b_i) := hc1.congr heq1
                -- Show that y agrees with y_next on the right subinterval.
                have heq2 : Set.EqOn y y_next (Icc b_i b) := by
                  intro t ht
                  have h_eval : y t = if t ≤ b_i then y_local t else y_next t := rfl
                  rw [h_eval]
                  by_cases hle : t ≤ b_i
                  · -- Boundary case: t ≤ b_i and t ∈ Icc b_i b imply t = b_i.
                    have heq : t = b_i := le_antisymm hle ht.1
                    rw [heq, if_pos le_rfl]
                    exact hy_local0
                  · -- Nonboundary case: t > b_i.
                    rw [if_neg hle]
                have hc2 : ContinuousOn y_next (Icc b_i b) := hy_next_cont
                -- Use EqOn to transfer local continuity to y.
                have h_cont2 : ContinuousOn y (Icc b_i b) := hc2.congr heq2
                -- Establish continuity on the union of intervals.
                intro t ht
                by_cases hle : t = b_i
                · -- When t is exactly the joining point b_i.
                  subst hle
                  have h_left : Tendsto y (nhdsWithin b_i (Icc a_i b_i)) (nhds (y b_i)) := h_cont1 b_i (by simp [hab_i.le])
                  have h_right : Tendsto y (nhdsWithin b_i (Icc b_i b)) (nhds (y b_i)) := h_cont2 b_i (by simp [h_bi_lt_b.le])
                  have h_sup : Tendsto y (nhdsWithin b_i (Icc a_i b_i) ⊔ nhdsWithin b_i (Icc b_i b)) (nhds (y b_i)) :=
                    Filter.Tendsto.sup h_left h_right
                  apply Tendsto.mono_left h_sup
                  rw [← nhdsWithin_union]
                  apply nhdsWithin_mono
                  intro x hx
                  simp only [Set.mem_union, Set.mem_Icc]
                  by_cases hx_le : x ≤ b_i
                  · exact Or.inl ⟨hx.1, hx_le⟩
                  · exact Or.inr ⟨by linarith, hx.2⟩
                · -- When t is not the joining point.
                  rcases lt_trichotomy t b_i with h_lt | h_eq | h_gt
                  · -- t < b_i
                    have ht_Icc : t ∈ Icc a_i b_i := ⟨ht.1, h_lt.le⟩
                    have hc : ContinuousWithinAt y (Icc a_i b_i) t :=
                      h_cont1 t ht_Icc
                    have h_le : nhdsWithin t (Icc a_i b) ≤ nhdsWithin t (Icc a_i b_i) := by
                      apply nhdsWithin_le_of_mem
                      have h_nhd : Iio b_i ∈ nhds t := Iio_mem_nhds h_lt
                      have h_mem : Icc a_i b ∩ Iio b_i ∈ nhdsWithin t (Icc a_i b) :=
                        inter_mem_nhdsWithin (Icc a_i b) h_nhd
                      apply mem_of_superset h_mem
                      intro x hx
                      simp at hx ⊢
                      exact ⟨hx.1.1, le_of_lt hx.2⟩
                    exact Tendsto.mono_left hc h_le
                  · -- Exclude the equality case.
                    exfalso; exact hle h_eq
                  · -- t > b_i
                    have ht_Icc : t ∈ Icc b_i b := ⟨h_gt.le, ht.2⟩
                    have hc : ContinuousWithinAt y (Icc b_i b) t :=
                      h_cont2 t ht_Icc
                    have h_le : nhdsWithin t (Icc a_i b) ≤ nhdsWithin t (Icc b_i b) := by
                      apply nhdsWithin_le_of_mem
                      have h_nhd : Ioi b_i ∈ nhds t := Ioi_mem_nhds h_gt
                      have : Icc a_i b ∩ Ioi b_i ∈ nhdsWithin t (Icc a_i b) :=
                        inter_mem_nhdsWithin (Icc a_i b) h_nhd
                      apply mem_of_superset this
                      intro x hx
                      simp at hx ⊢
                      exact ⟨le_of_lt hx.2, hx.1.2⟩
                    exact Tendsto.mono_left hc h_le
              -- Terminal condition.
              have hy_eq : y b = p_end := by
                simp [y, not_le.mpr h_bi_lt_b, hy_next_eq]
              exact ⟨y, hy_der, hy_cont, hy_eq⟩

            -- Backward induction proof.
            have h_induct : ∀ i ≤ N1 - 1,
              ∃ y, (∀ s ∈ Ioo (t i) b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s)) ∧ ContinuousOn y (Icc (t i) b) ∧ y b = p_end := by
              intro i hi
              set n := N1 - 1
              have h_ind : ∀ k, ∀ i ≤ n, i = n - k → ∃ y, (∀ s ∈ Ioo (t i) b, ¬Mem s ts → DifferentiableAt ℝ y s ∧ deriv y s = G s (y s)) ∧
              ContinuousOn y (Icc (t i) b) ∧ y b = p_end := by
                intro k
                induction' k with k ih
                · intro j hj heq
                  obtain rfl : j = n := by omega
                  exact h_base
                · intro j hj heq
                  by_cases hk : k < n
                  · apply h_step j (by omega)
                    apply ih (j + 1) (by omega) (by omega)
                  · apply ih j (by omega) (by omega)
              exact h_ind (n - i) i hi (by exact (Nat.sub_sub_self hi).symm)
            exact h_induct

          -- Take i = 0 to obtain the full solution.
          rcases h_exists_for_i 0 (by omega) with ⟨y, hy_der, hy_cont, hy_eq⟩
          have h_t0_eq_a : t 0 = a := by simp [t]
          rw [h_t0_eq_a] at hy_der hy_cont
          have h_mem_a : Mem a ts := by
            rw [a_def]
            exact List.get_mem ts ⟨k, by omega⟩
          have h_mem_b : Mem b ts := by
            rw [← b_last_def, b_def]
            exact List.get_mem ts ⟨k+1, by omega⟩
          exact ⟨y,
                 fun t ht h_not_ts =>
                    -- Exclude the endpoints.
                    have h_neq_a : t ≠ a := by
                      intro h; apply h_not_ts; rw [h]; exact h_mem_a
                    have h_neq_b : t ≠ b := by
                      intro h; apply h_not_ts; rw [h]; exact h_mem_b
                    have h_t_open : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 h_neq_a.symm, lt_of_le_of_ne ht.2 h_neq_b⟩
                    hy_der t h_t_open h_not_ts,
                 hy_cont, hy_eq⟩

        -- Step 3: construct the piecewise function p.
        let p (t : ℝ) : Fin n → ℝ := if t ≤ b then y t else p_next t
        -- Prove continuity of p on [a,tf_opt].
        have h_cont_p : ContinuousOn p (Icc a tf) := by
          have h_eq : y b = p_next b := by simpa [p_end] using hy_init
          have h_cont_left : ContinuousOn y (Icc a b) := hy_cont
          have h_cont_right : ContinuousOn p_next (Icc b tf) := h_cont_next
          apply ContinuousOn.if
          · intro t ht
            simp only [Set.mem_inter_iff, Set.mem_Icc] at ht
            have h_frontier_eq : frontier {x | x ≤ b} = {b} := by
              rw [Set.Iic_def]
              simp
            rw [h_frontier_eq] at ht
            simp only [Set.mem_singleton_iff] at ht
            rcases ht with ⟨ht1, rfl⟩
            exact (hy_init).trans (by simp [p_end])
          · have h_ts_lt : ∀ i j : Fin ts.length, i < j → ts.get i < ts.get j :=
              (List.pairwise_iff_get (R := (· < ·)) (l := ts)).mp h_ts_sorted
            have hb_mem_ts : b ∈ ts := by
              rw [b_def]; exact List.get_mem ts ⟨k + (1 : ℕ), by omega⟩
            have hb_le_tf : b ≤ tf := by
              obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb_mem_ts
              have hi_le : i.val ≤ ts.length - (1 : ℕ) := by omega
              rcases lt_or_eq_of_le hi_le with (hlt | heq)
              · let last_idx : Fin ts.length := ⟨ts.length - (1 : ℕ), by omega⟩
                have h_last_eq : ts.get last_idx = tf := by
                  rw [← h_last_val]
                  exact (List.getLast_eq_getElem h_nonempty).symm
                have := h_ts_lt i last_idx hlt
                rw [h_last_eq] at this
                rw [hi] at this
                exact le_of_lt this
              · have heq : i.val = ts.length - (1 : ℕ) := by omega
                have h_last_eq : ts.get i = ts.getLast h_nonempty := by
                  rw [List.getLast_eq_getElem h_nonempty]
                  congr
                  apply Fin.eq_of_val_eq
                  rw [heq]
                rw [h_last_eq, h_last_val] at hi
                exact le_of_eq hi.symm
            have h_inter_eq : Icc a tf ∩ closure {x | x ≤ b} = Icc a b := by
              ext t
              simp
              constructor
              · rintro ⟨⟨ha, ht⟩, htb⟩
                have htb' : t ≤ b := by
                  rw [Set.Iic_def] at htb
                  rw [closure_Iic b] at htb
                  exact htb
                exact ⟨ha, htb'⟩
              · intro h
                obtain ⟨ha, htb⟩ := h
                constructor
                · exact ⟨ha, htb.trans hb_le_tf⟩
                · rw [Set.Iic_def];rw [closure_Iic b]; exact htb
            rw [h_inter_eq]
            exact hy_cont
          · have h_inter_eq : Icc a tf ∩ closure {x | ¬x ≤ b} = Icc b tf := by
              have : {x | ¬x ≤ b} = Ioi b := by ext x; simp [not_le]
              rw [this, closure_Ioi b]
              ext t
              constructor
              · rintro ⟨⟨ha, ht⟩, hb⟩
                exact ⟨hb, ht⟩
              · rintro ⟨hgt, ht⟩
                exact ⟨⟨hab.le.trans hgt, ht⟩, hgt⟩
            rw [h_inter_eq]
            exact h_cont_next

        -- Show differentiability and the differential equation for p at the required points of [a,tf_opt].
        have h_diff_p : ∀ t ∈ Icc a tf, t ∉ ts → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t) := by
          intro t h_t_no_b ht
          by_cases htb : t < b
          · -- t ∈ (a, b)
            have h_lt_a : a < t := by
              have h_ne : t ≠ a := by
                intro h_eq
                rw [h_eq] at h_t_no_b
                have ha_mem : a ∈ ts := by rw [a_def]; exact List.get_mem ts ⟨k, by omega⟩
                exact ht (by simpa [h_eq] using ha_mem)
              exact lt_of_le_of_ne h_t_no_b.1 h_ne.symm
            have h_lt_b : t < b := htb
            have h_open : t ∈ Ioo a b := ⟨h_lt_a, h_lt_b⟩
            have h_eq : ∀ᶠ s in nhds t, p s = y s :=
              eventually_of_mem (Ioo_mem_nhds h_lt_a htb) (fun s hs => by simp [p, le_of_lt hs.2])
            have ht_ab : t ∈ Icc a b := ⟨h_t_no_b.1, le_of_lt htb⟩
            specialize hy_der t ht_ab
            have h_diff : DifferentiableAt ℝ p t := by
              have h_nhds_lt : ∀ᶠ s in nhds t, s < b :=
                eventually_lt_nhds h_lt_b
              have h_eq : p =ᶠ[nhds t] y := by
                filter_upwards [h_nhds_lt] with s hs
                simp [p, if_pos (le_of_lt hs)]
              have h_der_y := hy_der ht
              exact h_der_y.1.congr_of_eventuallyEq h_eq
            have h_der : deriv p t = deriv y t := by
              exact Filter.EventuallyEq.deriv_eq h_eq
            rw [h_der]
            have h_eq_y_p : p t = y t := by simp [p, htb.le]
            have h_eq_g1 : g1 t = u_opt t := (h_g1_eq ⟨h_lt_a, h_lt_b⟩).symm
            have h_der_y := hy_der ht
            have h_der_eq : deriv y t = costate_rhs t (p t) := by
              rw [h_der_y.2]
              unfold G costate_rhs
              congr
              rw [h_eq_y_p]
            exact ⟨h_diff, h_der_eq⟩
          · -- t > b (t ≠ b because t ∉ ts).
            have h_ge : t ≥ b := not_lt.1 htb
            have h_ne : t ≠ b := by
              intro h_eq
              rw [h_eq] at htb
              have hb_ts : b ∈ ts := by rw [b_def]; exact List.get_mem ts ⟨k + 1, by omega⟩
              rw [h_eq] at ht
              exact ht hb_ts
            have h_gt : t > b := lt_of_le_of_ne h_ge h_ne.symm
            have h_tf_ts : tf ∈ ts := by
              have h_last := List.getLast_mem h_nonempty
              rwa [h_last_val] at h_last
            have h_lt_tf : t < tf := by
              rcases lt_or_eq_of_le h_t_no_b.2 with (hlt | heq)
              · exact hlt
              · exfalso; rw [heq] at ht; exact ht h_tf_ts
            have ht_btf : t ∈ Icc b tf := ⟨h_ge, h_t_no_b.2⟩
            specialize h_der_next t ht_btf ht
            have h_eq : ∀ᶠ s in nhds t, p s = p_next s :=
              eventually_of_mem (Ioc_mem_nhds h_gt h_lt_tf) (fun s hs => by simp [p, if_neg (not_le_of_gt hs.1)])
            have h_diff : DifferentiableAt ℝ p t := by
              exact h_der_next.1.congr_of_eventuallyEq h_eq
            have h_der : deriv p t = deriv p_next t := by
              exact Filter.EventuallyEq.deriv_eq h_eq
            rw [h_der, h_der_next.2]
            constructor
            · exact h_diff
            · have h_pt : p t = p_next t := by simp [p, if_neg (not_le_of_gt h_gt)]
              rw [h_pt]

        -- Terminal condition.
        have h_p_tf : p tf = p_tf := by
          have h_last : ts.getLast (by exact h_nonempty) = tf := by
            rw [← Option.some_inj, ← List.getLast?_eq_some_getLast h_nonempty, h_ts_last]
          have hb_le_tf : b ≤ tf := by
            rw [← h_last]
            have h1 : k + (1 : ℕ) < ts.length := by omega
            have h2 : ts.length - (1 : ℕ) < ts.length := by omega
            have h_last_val : ts.get ⟨ts.length - (1 : ℕ), h2⟩ = ts.getLast h_nonempty :=
              (List.getLast_eq_getElem h_nonempty).symm
            by_cases heq : k + (1 : ℕ) = ts.length - (1 : ℕ)
            · rw [h_last]
              rw [heq] at h1
              have hb_eq_last : b = ts.get ⟨ts.length - (1 : ℕ), h2⟩ := by
                rw [← heq] at h1
                have h_eq_fin : (⟨k + (1 : ℕ), h1⟩ : Fin ts.length) = ⟨ts.length - (1 : ℕ), h2⟩ := Fin.eq_of_val_eq heq
                rw [←h_eq_fin]
              rw [hb_eq_last]
              have hb_eq_tf : b = tf := by
                rw [hb_eq_last]
                rw [h_last_val, h_last]
              rw [hb_eq_last] at hb_eq_tf
              exact le_of_eq hb_eq_tf
            · have hlt : k + (1 : ℕ) < ts.length - (1 : ℕ) := by omega
              have h_last_val : ts.get ⟨ts.length - (1 : ℕ), h2⟩ = tf := by
                rw [h_last_val, h_last]
              have hb_lt_tf : b < tf := by
                have h_pair : ∀ (i j : Fin ts.length), i < j → ts.get i < ts.get j :=
                  (List.pairwise_iff_get (R := (· < ·)) (l := ts)).mp h_ts_sorted
                have h_lt := h_pair ⟨k + (1 : ℕ), h1⟩ ⟨ts.length - (1 : ℕ), h2⟩ hlt
                rwa [h_last_val] at h_lt
              rw [←h_last] at hb_lt_tf
              exact le_of_lt hb_lt_tf
          by_cases h_eq : tf = b
          · -- Case tf_opt = b.
            rw [show p tf = if tf ≤ b then y tf else p_next tf by rfl,
                if_pos (le_of_eq h_eq), h_eq, hy_init]
            dsimp [p_end]
            rw [←h_eq, h_eq_next]
          · -- Case tf_opt > b.
            have h_gt : b < tf := lt_of_le_of_ne hb_le_tf (Ne.symm h_eq)
            rw [show p tf = if tf ≤ b then y tf else p_next tf by rfl,
                if_neg (not_le_of_gt h_gt)]
            exact h_eq_next
        -- Final conclusion.
        exact ⟨p, h_diff_p, h_cont_p, h_p_tf⟩

      -- Complete the backward induction.
      intro k hk
      set d := N - k with d_def
      have hd : N = k + d := (Nat.add_sub_of_le hk).symm
      revert hd
      induction d generalizing k with
      | zero =>
        intro hd
        have h_eq : N = k := by rwa [add_zero k] at hd
        subst h_eq
        exact h_base
      | succ d' ih =>
        intro hd
        have hk1 : k + (1 : ℕ) ≤ N := by omega
        have h_eq : N - (k + (1 : ℕ)) = d' := by
          rw [← Nat.add_sub_cancel (k + (1 : ℕ)) d', hd]
          simp [←add_assoc]
        have hN : N = (k + (1 : ℕ)) + d' := by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hd
        have h_k1 := ih (k + (1 : ℕ)) hk1 (by simp [h_eq]) hN
        have hk_lt : k < N := by
          have : k < k + (d' + (1 : ℕ)) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
          simp [hd]
        exact h_step k hk_lt h_k1

    -- 3.7. Take k = 0 to obtain the full solution.
    rcases h_exists_suffix (0 : ℕ) (by omega) with ⟨p, h_der_all, h_cont_all, h_eq⟩

    -- 3.8. Prove that p is piecewise C¹ (key step).
    have h_pw_c1_p : PiecewiseC1On p t0 tf := by
      refine ⟨ts, h_ts_sorted, h_ts_head, h_ts_last, ?_, ?_⟩
      have h_len_pos : (0 : ℕ) < ts.length := by omega
      have h_nonempty : ts ≠ [] := by
        intro h;rw [h] at h_ts_head;simp at h_ts_head
      have h_first : ts.get ⟨(0 : ℕ), h_len_pos⟩ = t0 := by
        rcases ts with (_ | ⟨a1, l⟩)
        · contradiction
        · -- Here ts = a :: l.
          have h_head_eq : some a1 = some t0 := by
            rw [← h_ts_head, List.head?_cons]
          injection h_head_eq with h_a_t0
      -- Subgoal 1: continuity.
      convert h_cont_all
      rw [←h_first]
      -- Subgoal 2: prove C¹ regularity on each open subinterval.
      intro i
      set a := ts.get ⟨i.val, by have := i.isLt; omega⟩ with a_def
      set b := ts.get ⟨i.val + (1 : ℕ), by have := i.isLt; omega⟩ with b_def
      have h_len_pos : (0 : ℕ) < ts.length := by omega
      have h_nonempty : ts ≠ [] := by
        intro h;rw [h] at h_ts_head;simp at h_ts_head
      have h_first : ts.get ⟨(0 : ℕ), h_len_pos⟩ = t0 := by
        rcases ts with (_ | ⟨a1, l⟩)
        · contradiction
        · -- Here ts = a :: l.
          have h_head_eq : some a1 = some t0 := by
            rw [← h_ts_head, List.head?_cons]
          injection h_head_eq with h_a_t0
      have h_subset : Icc a b ⊆ Icc t0 tf := by
        have hi : i.val < ts.length := by omega
        have h_pairwise := List.pairwise_iff_get.mp h_ts_sorted
        -- By monotonicity, a ≥ the first element.
        have h_le_a : ts.get ⟨(0 : ℕ), h_len_pos⟩ ≤ a := by
          by_cases h_zero : i.val = (0 : ℕ)
          · have eq_fin : (⟨↑i, hi⟩ : Fin ts.length) = ⟨(0 : ℕ), h_len_pos⟩ := Fin.eq_of_val_eq h_zero
            change ts.get ⟨(0 : ℕ), h_len_pos⟩ ≤ ts.get ⟨↑i, hi⟩
            rw [eq_fin]
          · have h1: i.val ≠ (0 : ℕ) := h_zero
            have h2: (0 : ℕ) < i.val := Nat.pos_of_ne_zero h1
            have h_lt : t0 < a := by
              have : ts.get ⟨(0 : ℕ), h_len_pos⟩ < a :=
                h_pairwise ⟨(0 : ℕ), h_len_pos⟩ ⟨i.val, hi⟩ h2
              rwa [h_first] at this
            rw [h_first]
            exact le_of_lt h_lt
        rw [h_first] at h_le_a
        -- The last element equals tf_opt.
        have h_last_pos : ts.length - (1 : ℕ) < ts.length := by omega
        have h_last_val : ts.get ⟨ts.length - (1 : ℕ), h_last_pos⟩ = tf := by
          have h_getLast : ts.getLast h_nonempty = tf := by
            have h := List.getLast?_eq_some_getLast h_nonempty
            rw [h_ts_last] at h
            injection h with h_eq
            exact h_eq.symm
          have h_get_eq : ts.get ⟨ts.length - (1 : ℕ), h_last_pos⟩ = ts.getLast h_nonempty := by
            rw [List.getLast_eq_getElem h_nonempty]
            congr
          rw [h_get_eq, h_getLast]
        -- By monotonicity, b ≤ the last element.
        have h_b_le : b ≤ ts.get ⟨ts.length - (1 : ℕ), h_last_pos⟩ := by
          have h_idx : i.val + (1 : ℕ) ≤ ts.length - (1 : ℕ) := by
            have := i.isLt
            omega
          rcases lt_or_eq_of_le h_idx with (h_lt | h_eq)
          · have h_lt' : (⟨i.val + (1 : ℕ), by omega⟩ : Fin ts.length) < ⟨ts.length - (1 : ℕ), h_last_pos⟩ := h_lt
            have h_strict := h_pairwise ⟨i.val + (1 : ℕ), by omega⟩ ⟨ts.length - 1, h_last_pos⟩ h_lt'
            exact le_of_lt h_strict
          · have h_b_eq : b = ts.get ⟨ts.length - (1 : ℕ), h_last_pos⟩ := by
              have : (⟨i.val + (1 : ℕ), by have := i.isLt; omega⟩ : Fin ts.length) = ⟨ts.length - (1 : ℕ), h_last_pos⟩ :=
                Fin.eq_of_val_eq h_eq
              rw [←this]
            exact le_of_eq h_b_eq
        rw [h_last_val] at h_b_le
        -- Obtain the required inclusion.
        exact Icc_subset_Icc h_le_a h_b_le
      have h_der : ∀ t ∈ Icc a b, t ∉ ts → DifferentiableAt ℝ p t ∧ deriv p t = costate_rhs t (p t) :=
        fun t ht => h_der_all t (by
          have := h_subset ht
          rwa [← h_first] at this)
      -- Continuity proof.
      have h_cont_t0 : ContinuousOn p (Icc t0 tf) := by
        convert h_cont_all
        rw [←h_first]
      have h_p_cont_ab : ContinuousOn p (Icc a b) := h_cont_t0.mono h_subset
      have h_not_in_ts : ∀ t ∈ Ioo a b, t ∉ ts := by
          intro t ht
          have h_ne : ∀ x ∈ ts, ¬(a < x ∧ x < b) := by
            intro x hx
            rw [List.mem_iff_get] at hx
            obtain ⟨j, hj⟩ := hx
            have hj_le : j.val ≤ i.val ∨ j.val ≥ i.val + (1 : ℕ) := by omega
            rcases hj_le with (hle | hge)
            · have hji : j.val ≤ i.val := by exact_mod_cast hle
              have h_cases : j.val < i.val ∨ j.val = i.val := lt_or_eq_of_le hji
              have hx_le_a : x ≤ a := by
                cases h_cases with
                | inl hlt =>
                  have h_lt : ts.get j < ts.get ⟨i, by exact i.isLt.trans (by omega)⟩ :=
                    List.Pairwise.rel_get_of_lt h_ts_sorted hlt
                  rw [← a_def, hj] at h_lt
                  exact le_of_lt h_lt
                | inr heq =>
                  have h_eq : j = ⟨i.val, by omega⟩ := Fin.eq_of_val_eq heq
                  rw [h_eq] at hj
                  rw [← a_def] at hj
                  rw [hj]
              intro h
              exact lt_irrefl _ (lt_of_le_of_lt hx_le_a h.1)
            · have h_ge : ts.get j ≥ ts.get ⟨i.val + (1 : ℕ), by omega⟩ := by
                have h_pair : ∀ i j : Fin ts.length, i < j → ts.get i < ts.get j :=
                  (List.pairwise_iff_get (R := (· < ·)) (l := ts)).mp h_ts_sorted
                by_cases heq : j.val = i.val + (1 : ℕ)
                · -- If equal, both sides agree.
                  have h_j_eq : j = ⟨i.val + (1 : ℕ), by omega⟩ := Fin.eq_of_val_eq heq
                  have h_eq : ts.get j = ts.get ⟨i.val + (1 : ℕ), by omega⟩ := by
                    congr
                  rw [h_eq]
                · -- If strictly greater, use monotonicity to obtain a strict inequality and then weaken it.
                  have h_lt : i.val + (1 : ℕ) < j.val := by omega
                  have h_strict := h_pair ⟨i.val + (1 : ℕ), by omega⟩ j h_lt
                  exact le_of_lt h_strict
              rw [← b_def] at h_ge
              intro h
              obtain ⟨_, h_lt⟩ := h
              rw [←hj] at h_lt
              exact (not_lt.mpr h_ge) h_lt
          intro ht_ts
          have hlt : a < t ∧ t < b := by
            simpa [Set.mem_Ioo] using ht
          exact (h_ne t ht_ts) hlt
      -- Prove differentiability of p on the open interval.
      have h_diff_on_open : DifferentiableOn ℝ p (Ioo a b) := by
        rw [DifferentiableOn]
        intro t ht
        have ht_ab : t ∈ Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact (h_der t ht_ab (h_not_in_ts t ht)).1.differentiableWithinAt
      have h_der_eq : ∀ t ∈ Ioo a b, deriv p t = costate_rhs t (p t) := by
        intro t ht
        have ht_ab : t ∈ Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        exact (h_der t ht_ab (h_not_in_ts t ht)).2
      -- Prove continuity of the derivative of p on the open interval.
      have h_der_cont_on_open : ContinuousOn (deriv p) (Ioo a b) := by
        -- Construct the map φ(t) = (x_opt t, u_opt t, p t, t).
        let ψ2 : ℝ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × ℝ := fun t =>
          (x_opt t, u_opt t, p t, t)
        have h_x_cont : ContinuousOn x_opt (Ioo a b) :=
          h_cont_closed_xopt.mono (Ioo_subset_Icc_self.trans h_subset)
        have h_u_cont : ContinuousOn u_opt (Ioo a b) := by
          set k := i.val
          have hk : k < ts.length := by omega
          have hk1 : k + (1 : ℕ) < ts.length := by omega
          have h_last_val_eq : ts.getLast h_nonempty = tf := by
            have := List.getLast?_eq_some_getLast h_nonempty
            rw [h_ts_last] at this
            injection this with h_eq
            exact h_eq.symm
          have hab : a < b := by
            have := List.pairwise_iff_get.mp h_ts_sorted
            exact this ⟨k, by omega⟩ ⟨k + (1 : ℕ), by omega⟩ (by exact Nat.lt_add_one k)
          rcases exists_continuous_on_prolongement_interval_ab k t0 tf a b ts_x ts_u u_opt h_nonempty_u h_sorted_u h_head_u h_last_u h_len_u_pos h_cont_on_u ts ts_def h_ts_sorted h_ts_head h_nonempty h_last_val_eq hk hk1 a_def b_def hab
          with ⟨g, hg_cont, hg_eq⟩
          -- On (a,b), u_opt agrees with the continuous function g, hence is continuous there.
          exact ContinuousOn.congr (hg_cont.mono (Ioo_subset_Icc_self)) (fun t ht => (hg_eq ht))
        have h_p_cont : ContinuousOn p (Ioo a b) :=
          h_cont_all.mono (by exact Ioo_subset_Icc_self.trans (h_subset.trans (by rw [← h_first])))
        have h_inner : ContinuousOn (fun t => (p t, t)) (Ioo a b) :=
          (h_p_cont_ab.mono Ioo_subset_Icc_self).prodMk continuousOn_id
        have h_ψ2_cont : ContinuousOn ψ2 (Ioo a b) :=
          ContinuousOn.prodMk h_x_cont (ContinuousOn.prodMk h_u_cont h_inner)
        -- Apply the continuity theorem for grad_H_x'.
        have h_grad_cont := grad_H_x'_continuous n m f g hf_smooth hg_smooth
        have h_comp : ContinuousOn (fun t => (x_opt t, u_opt t, p t, t)) (Ioo a b) := by
          have h_inner : ContinuousOn (fun t => (p t, t)) (Ioo a b) :=
            (h_p_cont_ab.mono Ioo_subset_Icc_self).prodMk continuousOn_id
          have h_mid : ContinuousOn (fun t => (u_opt t, (p t, t))) (Ioo a b) :=
            h_u_cont.prodMk h_inner
          exact ContinuousOn.prodMk h_x_cont (ContinuousOn.prodMk h_u_cont h_inner)
        have h_grad_cont_on : ContinuousOn (fun t => grad_H_x' f g (x_opt t) (u_opt t) (p t) t) (Ioo a b) := by
          change ContinuousOn
            ((fun x => grad_H_x' f g x.1 x.2.1 x.2.2.1 x.2.2.2) ∘
              fun t => (x_opt t, u_opt t, p t, t)) (Ioo a b)
          exact h_grad_cont.comp_continuousOn h_comp
        have h_costate_cont : ContinuousOn (fun t => costate_rhs t (p t)) (Ioo a b) :=
          ContinuousOn.neg h_grad_cont_on
        exact h_costate_cont.congr (fun t ht => (h_der_eq t ht))
      split_ands
      convert h_diff_on_open
      convert h_der_cont_on_open

    -- Final conclusion.
    have h0_eq : ts.get ⟨(0 : ℕ), by have := h_ts_len_ge_2; omega⟩ = t0 := by
      have h0_valid : (0 : ℕ) < ts.length := by omega
      have h0_eq : ts.get ⟨(0 : ℕ), h0_valid⟩ = t0 := by
        have ⟨h_len, h_eq⟩ : ∃ h_len : ts.length > (0 : ℕ), ts.get ⟨(0 : ℕ), h_len⟩ = t0 := by
          rw [← Option.some_inj] at h_ts_head
          have h_len_pos : (0 : ℕ) < ts.length := h0_valid
          use h_len_pos
          have h0_eq_pos : ts.get ⟨(0 : ℕ), h_len_pos⟩ = t0 := by
            rcases ts with (_ | ⟨a11, l⟩)
            · contradiction
            · -- Here ts = a :: l.
              have h_head_eq : some a11 = some t0 := by
                simp at h_ts_head
                congr
              injection h_head_eq with h_a_t0
          exact h0_eq_pos
        have : (⟨(0 : ℕ), h0_valid⟩ : Fin ts.length) = ⟨(0 : ℕ), h_len⟩ := Fin.eq_of_val_eq rfl
        rw [this, h_eq]
      exact h0_eq
    exact ⟨p, h_pw_c1_p, fun t ht h_not =>
      (h_der_all t (h0_eq ▸ ht) h_not).2, h_eq⟩


  rcases h_exists_p with ⟨p, hp, hODE, hterminal⟩
  refine ⟨p, hp, ?_, hterminal⟩
  have hnot : ∀ᵐ t : ℝ, t ∉ ts := by
    rw [ae_iff]
    simp only [not_not]
    exact (List.finite_toSet ts).measure_zero volume
  filter_upwards [hnot] with t ht
  intro hmem
  exact hODE t hmem ht


/- The first element of a nonempty strictly increasing list is no greater than any member; used to bound partition times by the initial time. -/
lemma List.Pairwise.head_le_of_mem' {l : List ℝ} (h : List.Pairwise (· < ·) l) (hne : l ≠ []) {x : ℝ} (hx : x ∈ l) : l.head hne ≤ x := by
    induction l with
    | nil => exact absurd rfl hne
    | cons y ys ih =>
      cases h with
      | cons hlt hs =>
        cases hx with
        | head =>
          simp
        | tail _ hx_mem =>
          have hy_lt_x : y < x := hlt x hx_mem
          have hy_le_x : y ≤ x := le_of_lt hy_lt_x
          simpa [List.head_cons] using hy_le_x


/- Integral recovery: if x is piecewise C¹ and ẋ=F a.e., then under the specified integrability condition x(b)−x(a)=∫[a,b]F(t)dt. This form is used for Gronwall and cost analysis. -/
lemma PiecewiseC1On.sub_eq_intervalIntegral_of_ae_deriv_eq
    {F V : ℝ → Fin n → ℝ} {a b : ℝ}
    (hF : PiecewiseC1On F a b)
    (hVint : IntervalIntegrable V volume a b)
    (hderiv : ∀ᵐ t, t ∈ Ι a b → deriv F t = V t) :
    ∀ t ∈ Icc a b, F t - F a = ∫ s in a..t, V s := by
  rcases hF with ⟨ts, h_sorted, h_head, h_last, h_contF, h_diffF⟩
  have aux : ∀ (l : List ℝ) (c d : ℝ),
      l.Pairwise (· < ·) → l.head? = some c → l.getLast? = some d →
      ContinuousOn F (Icc c d) →
      (∀ i : Fin (l.length - 1),
        let s₁ := l.get ⟨i.val, by have := i.isLt; omega⟩
        let s₂ := l.get ⟨i.val + 1, by have := i.isLt; omega⟩
        DifferentiableOn ℝ F (Ioo s₁ s₂) ∧ ContinuousOn (deriv F) (Ioo s₁ s₂)) →
      IntervalIntegrable V volume c d →
      (∀ᵐ s, s ∈ Ι c d → deriv F s = V s) →
      ∀ s ∈ Icc c d, F s - F c = ∫ q in c..s, V q := by
    intro l
    induction l with
    | nil =>
        intro c d _ h_head
        simp at h_head
    | cons x xs ih =>
        intro c d h_sorted h_head h_last h_cont h_diff hVint h_deriv s hs
        have hxc : x = c := by simpa using h_head
        subst x
        cases xs with
        | nil =>
            have hcd : c = d := by simpa using h_last
            subst d
            have hsc : s = c := le_antisymm hs.2 hs.1
            subst s
            simp
        | cons y ys =>
            have hcy : c < y := (List.pairwise_cons.mp h_sorted).1 y (by simp)
            have h_tail_sorted : (y :: ys).Pairwise (· < ·) :=
              (List.pairwise_cons.mp h_sorted).2
            have h_tail_last : (y :: ys).getLast? = some d := by simpa using h_last
            have h_tail_ne : y :: ys ≠ [] := by simp
            have hd_mem : d ∈ y :: ys := by
              rw [List.getLast?_eq_getLast_of_ne_nil h_tail_ne] at h_tail_last
              have hlast_eq : (y :: ys).getLast h_tail_ne = d :=
                Option.some.inj h_tail_last
              rw [← hlast_eq]
              exact List.getLast_mem h_tail_ne
            have hyd : y ≤ d := by
              simpa using List.Pairwise.head_le_of_mem' h_tail_sorted h_tail_ne hd_mem
            have hcd : c ≤ d := hcy.le.trans hyd
            have h_diff_first :
                DifferentiableOn ℝ F (Ioo c y) ∧ ContinuousOn (deriv F) (Ioo c y) := by
              simpa using h_diff ⟨0, by simp⟩
            have hVint_first : IntervalIntegrable V volume c y :=
              hVint.mono (by
                rw [uIcc_of_le hcd, uIcc_of_le hcy.le]
                exact Icc_subset_Icc_right hyd) le_rfl
            have h_deriv_first_full : ∀ᵐ z, z ∈ Ι c y → deriv F z = V z := by
              filter_upwards [h_deriv] with z hz
              intro hz_first
              apply hz
              rw [uIoc_of_le hcy.le] at hz_first
              rw [uIoc_of_le hcd]
              exact ⟨hz_first.1, hz_first.2.trans hyd⟩
            have h_first : ∀ z ∈ Icc c y, F z - F c = ∫ q in c..z, V q := by
              intro z hz
              rcases hz.1.eq_or_lt with rfl | hcz
              · simp
              · have h_deriv_int : IntervalIntegrable (deriv F) volume c z := by
                  have hVint_cz : IntervalIntegrable V volume c z :=
                    hVint_first.mono
                    (by rw [uIcc_of_le hcz.le, uIcc_of_le hcy.le]
                        exact Icc_subset_Icc_right hz.2) le_rfl
                  apply hVint_cz.congr_ae
                  have hmeas : MeasurableSet (Ι c z) := by
                    rw [uIoc_of_le hcz.le]
                    exact measurableSet_Ioc
                  apply (ae_restrict_iff' hmeas).2
                  filter_upwards [h_deriv_first_full] with q hq
                  intro hqI
                  apply (hq ?_).symm
                  rw [uIoc_of_le hcz.le] at hqI
                  rw [uIoc_of_le hcy.le]
                  exact ⟨hqI.1, hqI.2.trans hz.2⟩
                have hftc : ∫ q in c..z, deriv F q = F z - F c :=
                  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcz.le
                    (h_cont.mono <| Icc_subset_Icc le_rfl (hz.2.trans hyd))
                    (fun q hq ↦ (h_diff_first.1 q
                      ⟨hq.1, hq.2.trans_le hz.2⟩).differentiableAt
                        (isOpen_Ioo.mem_nhds ⟨hq.1, hq.2.trans_le hz.2⟩) |>.hasDerivAt)
                    h_deriv_int
                rw [← hftc]
                apply intervalIntegral.integral_congr_ae
                filter_upwards [h_deriv_first_full] with q hq
                intro hqI
                apply hq
                rw [uIoc_of_le hcz.le] at hqI
                rw [uIoc_of_le hcy.le]
                exact ⟨hqI.1, hqI.2.trans hz.2⟩
            have h_diff_tail : ∀ i : Fin ((y :: ys).length - 1),
                let s₁ := (y :: ys).get ⟨i.val, by have := i.isLt; omega⟩
                let s₂ := (y :: ys).get ⟨i.val + 1, by have := i.isLt; omega⟩
                DifferentiableOn ℝ F (Ioo s₁ s₂) ∧
                  ContinuousOn (deriv F) (Ioo s₁ s₂) := by
              intro i
              have hi : i.val + 1 < (c :: y :: ys).length - 1 := by
                have := i.isLt
                simp_all
              simpa using h_diff ⟨i.val + 1, hi⟩
            have hVint_tail : IntervalIntegrable V volume y d :=
              hVint.mono (by
                rw [uIcc_of_le hcd, uIcc_of_le hyd]
                exact Icc_subset_Icc hcy.le le_rfl) le_rfl
            have h_deriv_tail : ∀ᵐ z, z ∈ Ι y d → deriv F z = V z := by
              filter_upwards [h_deriv] with z hz
              intro hz_tail
              apply hz
              rw [uIoc_of_le hyd] at hz_tail
              rw [uIoc_of_le hcd]
              exact ⟨hcy.trans hz_tail.1, hz_tail.2⟩
            have h_tail := ih y d h_tail_sorted rfl h_tail_last
              (h_cont.mono <| Icc_subset_Icc hcy.le le_rfl) h_diff_tail
              hVint_tail h_deriv_tail
            by_cases hsy : s ≤ y
            · exact h_first s ⟨hs.1, hsy⟩
            · have hys : y ≤ s := le_of_not_ge hsy
              calc
                F s - F c = (F s - F y) + (F y - F c) := by abel
                _ = (∫ q in y..s, V q) + ∫ q in c..y, V q := by
                  rw [h_tail s ⟨hys, hs.2⟩, h_first y ⟨hcy.le, le_rfl⟩]
                _ = ∫ q in c..s, V q := by
                  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals]
                  · exact hVint_first
                  · exact hVint_tail.mono (by
                      rw [uIcc_of_le hyd, uIcc_of_le hys]
                      exact Icc_subset_Icc_right hs.2) le_rfl
  exact aux ts a b h_sorted h_head h_last h_contF h_diffF hVint hderiv

end

end PaperAdjointHelpers

namespace PaperAdjointHelpers

open MinimalOptimalControl MeasureTheory Set intervalIntegral
open scoped Topology

variable {n m : ℕ}

/-- The finite partition `[a,b]` witnesses piecewise regularity for a globally C¹ trajectory. -/
lemma piecewiseC1_of_contDiff {a b : ℝ} (hab : a < b)
    {x : ℝ → Fin n → ℝ} (hx : ContDiff ℝ 1 x) : PiecewiseC1On x a b := by
  refine ⟨[a,b], by simp [hab], rfl, by simp, hx.continuous.continuousOn, ?_⟩
  intro i
  exact ⟨(hx.differentiable one_ne_zero).differentiableOn,
    (hx.continuous_deriv (by norm_num)).continuousOn⟩

lemma piecewiseContinuous_of_continuous {a b : ℝ} (hab : a < b)
    {u : ℝ → Fin m → ℝ} (hu : Continuous u) : PiecewiseContinuousOn u a b := by
  refine ⟨[a,b], by simp [hab], rfl, by simp, ?_⟩
  intro i
  exact ⟨u, hu.continuousOn, fun _ _ ↦ rfl⟩

/-- Construct a globally C¹ extension of the costate satisfying the ODE with prescribed terminal value on `[a,b]`. The terminal vector is an input; no stationarity or optimality is assumed. -/
theorem exists_contDiff_adjoint
    (f : (Fin (n + m + 1) → ℝ) → Fin n → ℝ)
    (g : (Fin (n + m + 1) → ℝ) → ℝ)
    (a b : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hab : a < b) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (terminal : Fin n → ℝ) :
    ∃ p : ℝ → Fin n → ℝ, ContDiff ℝ 1 p ∧ p b = terminal ∧
      ∀ t ∈ Icc a b, deriv p t = -grad_H_x' f g (x t) (u t) (p t) t := by
  obtain ⟨p₀, hp₀, hode, hb⟩ := exists_adjoint_with_terminal_value n m f g a b x u
    (piecewiseC1_of_contDiff hab hx) (piecewiseContinuous_of_continuous hab hu.continuous)
    hab hf hg terminal
  have hpc : ContinuousOn p₀ (Icc a b) := hp₀.choose_spec.2.2.2.1
  let V : ℝ → Fin n → ℝ := fun t ↦ -grad_H_x' f g (x t) (u t) (p₀ t) t
  have hVc : ContinuousOn V (Icc a b) :=
    ((grad_H_x'_continuous n m f g hf hg).comp_continuousOn
      (hx.continuous.continuousOn.prodMk
        (hu.continuous.continuousOn.prodMk (hpc.prodMk continuousOn_id)))).neg
  let W : ℝ → Fin n → ℝ := Set.IccExtend hab.le (fun t : Icc a b ↦ V t)
  have hW : Continuous W := hVc.restrict.Icc_extend'
  have hWV : ∀ t ∈ Icc a b, W t = V t := by
    intro t ht
    exact Set.IccExtend_of_mem hab.le _ ht
  have hder : ∀ᵐ t, t ∈ Set.uIoc a b → deriv p₀ t = W t := by
    filter_upwards [hode] with t ht hti
    have hti' : t ∈ Icc a b := by
      rw [uIoc_of_le hab.le] at hti
      exact Ioc_subset_Icc_self hti
    rw [hWV t hti']
    exact ht hti'
  have hFTC := hp₀.sub_eq_intervalIntegral_of_ae_deriv_eq
    (hW.intervalIntegrable a b) hder
  let p : ℝ → Fin n → ℝ := fun t ↦ p₀ a + ∫ s in a..t, W s
  have heq : EqOn p p₀ (Icc a b) := by
    intro t ht
    dsimp [p]
    rw [← hFTC t ht]
    abel
  have hdp : ∀ t, HasDerivAt p (W t) t := by
    intro t
    simpa [p] using
      (integral_hasDerivAt_right (hW.intervalIntegrable a t)
        hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt).const_add (p₀ a)
  have hp : ContDiff ℝ 1 p := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hdp t).differentiableAt,
      hW.congr (fun t ↦ (hdp t).deriv.symm)⟩
  refine ⟨p, hp, (heq ⟨hab.le, le_rfl⟩).trans hb, ?_⟩
  intro t ht
  rw [(hdp t).deriv, hWV t ht]
  dsimp [V]
  rw [heq ht]

end PaperAdjointHelpers

namespace MinimalOptimalControl
open MeasureTheory Set Filter Topology Function ThreePasteFin
open scoped Topology BigOperators
variable {m n : ℕ}

/-- Give the full derivative formula corresponding to the existing differentiability lemma. -/
theorem Fnm_J_aug_fun_hasDerivAt (t0 tf : ℝ)
  (f : (Fin (n + m + 1) → ℝ) → (Fin n → ℝ))
  (g : (Fin (n + m + 1) → ℝ) → ℝ)
  (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
  (δx : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (δp : ℝ → Fin n → ℝ)
  (h_time : t0 < tf)
  (hf_smooth : ContDiff ℝ 1 f) (hg_smooth : ContDiff ℝ 1 g)
  (hx_smooth : ContDiff ℝ 1 x) (hu_smooth : ContDiff ℝ 1 u)
  (hp_smooth : ContDiff ℝ 1 p) (hδx_smooth : ContDiff ℝ 1 δx)
  (hδu_smooth : ContDiff ℝ 1 δu) (hδp_smooth : ContDiff ℝ 1 δp) :
    HasDerivAt (fun (ε : ℝ) ↦ Fnm_J_aug_fun t0 tf f g
      (x + ε • δx) (u + ε • δu) (p + ε • δp))
      (∫ t in t0..tf, deriv (fun ε : ℝ ↦
        g (xut (x + ε • δx) (u + ε • δu) t) +
        (p + ε • δp) t ⬝ᵥ
          (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) 0) 0 := by
  -- Derive continuity.
  have hx_cont : Continuous x := hx_smooth.continuous
  have hu_cont : Continuous u := hu_smooth.continuous
  have hp_cont : Continuous p := hp_smooth.continuous
  have hδx_cont : Continuous δx := hδx_smooth.continuous
  have hδu_cont : Continuous δu := hδu_smooth.continuous
  have hδp_cont : Continuous δp := hδp_smooth.continuous
  have hf_cont : Continuous f := hf_smooth.continuous
  have hg_cont : Continuous g := hg_smooth.continuous
  -- Obtain continuity of derivatives from C¹ regularity.
  have hderiv_x_cont : Continuous (deriv x) :=
    hx_smooth.continuous_deriv (by norm_num)
  have hderiv_δx_cont : Continuous (deriv δx) :=
    hδx_smooth.continuous_deriv (by norm_num)
  -- Obtain differentiability from C¹ regularity.
  have hδx_contdiff : ∀ t, DifferentiableAt ℝ δx t := by
      intro t
      exact hδx_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δu t := by
      intro t
      exact hδu_smooth.differentiable one_ne_zero |>.differentiableAt
  have hδu_contdiff : ∀ t, DifferentiableAt ℝ δp t := by
      intro t
      exact hδp_smooth.differentiable one_ne_zero |>.differentiableAt

  have h_deriv_add: ∀ (ε: ℝ), deriv (x + ε • δx) = deriv x + ε • deriv δx := by
      intro ε
      ext t k
      have hx_diffat : DifferentiableAt ℝ x t := by
        exact hx_smooth.differentiable one_ne_zero t
      have hx_diff : DifferentiableAt ℝ (fun t' => x t' k) t := by
        let h_x_diff := (hx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := x t)
        exact h_proj_diff.comp t h_x_diff
      have hδx_diff : DifferentiableAt ℝ (fun t' => δx t' k) t := by
        let h_dx_diff := (hδx_smooth.differentiable one_ne_zero).differentiableAt (x := t)
        let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        let h_proj_diff := proj.differentiableAt (x := δx t)
        exact h_proj_diff.comp t h_dx_diff
      have h_vec_eq : deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
        exact deriv_fun_add_const_smul x δx ε t hx_diffat (hδx_contdiff t)
      rw [h_vec_eq]
      simp only [Pi.add_apply, Pi.smul_apply]
  have h_deriv_add' : ∀ (ε : ℝ) (t : ℝ), deriv (x + ε • δx) t = deriv x t + ε • deriv δx t := by
      intro ε t
      rw [h_deriv_add ε, Pi.add_apply, Pi.smul_apply]

  -- Define the integrand.
  set L : ℝ → ℝ → ℝ := fun ε t =>
    g (xut (x + ε • δx) (u + ε • δu) t) +
    (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)
    with hL_def
  -- Extend by zero outside [t0, tf].
  set L' : ℝ → ℝ → ℝ := fun ε t => if t ∈ Set.Icc t0 tf then L ε t else 0 with hL'_def
  -- Define the derivative function.
  set F' : ℝ → ℝ → ℝ := fun ε t => if t ∈ Set.Icc t0 tf then deriv (fun ε' => L ε' t) ε else 0 with hF'_def

  -- 1. Prove measurability of L' ε.
  have h_meas : ∀ ε, Measurable (L' ε) := by
    intro ε
    -- Prove continuity of L ε.
    have h_cont : Continuous (L ε) := by
      unfold L
      -- Prove continuity of each constituent term.
      have h1 : Continuous (x + ε • δx) := by
        exact hx_smooth.continuous.add (hδx_smooth.continuous.const_smul ε)
      have h2 : Continuous (u + ε • δu) := by
        exact hu_smooth.continuous.add (hδu_smooth.continuous.const_smul ε)
      have h3 : Continuous (p + ε • δp) := by
        exact hp_smooth.continuous.add (hδp_smooth.continuous.const_smul ε)
      -- The derivatives of δx, δu, and δp are also continuous.
      have hderiv_x_plus_eps_delta : Continuous (deriv (x + ε • δx)) := by
        have h_deriv_add': deriv (x + ε • δx) = deriv x + ε • deriv δx := by
          exact h_deriv_add ε
        rw [h_deriv_add]
        exact Continuous.add hderiv_x_cont ((continuous_const_smul ε).comp hderiv_δx_cont)
      -- Continuity of xut.
      have hxut_cont : Continuous (xut (x + ε • δx) (u + ε • δu)) := by
        have h_cont_f : Continuous (x + ε • δx) := h1
        have h_cont_g : Continuous (u + ε • δu) := h2
        have h_cont_h : Continuous (fun (t : ℝ) (_ : Fin 1) => t) := continuous_pi fun i => continuous_id
        unfold xut Three_fpasteFin funmap_Three
        exact Three_pasteFin_comp_continuous (x + ε • δx) (u + ε • δu) (fun t _ => t)
          h_cont_f h_cont_g h_cont_h
      -- Continuity of the composition with g.
      have hg_comp : Continuous (fun t => g (xut (x + ε • δx) (u + ε • δu) t)) := by
        exact hg_smooth.continuous.comp hxut_cont
      -- Continuity of the composition with f.
      have hf_comp : Continuous (fun t => f (xut (x + ε • δx) (u + ε • δu) t)) := by
        exact hf_smooth.continuous.comp hxut_cont
      -- Subtraction is continuous.
      have hsub : Continuous (fun t => f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t) :=
        Continuous.sub hf_comp hderiv_x_plus_eps_delta
      -- The dot product is continuous.
      have hdot : Continuous (fun t => (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)) := by
        have h_p_comb_cont : Continuous (p + ε • δp) := by
          apply Continuous.add hp_smooth.continuous
          apply Continuous.const_smul hδp_smooth.continuous ε
        simp only [dotProduct]
        apply continuous_finsetSum
        intro i _
        apply Continuous.mul
        · exact (continuous_apply i).comp h_p_comb_cont
        · exact (continuous_apply i).comp hsub
      -- The sum of two continuous functions is continuous.
      exact Continuous.add hg_comp hdot
    refine Measurable.ite ?_ h_cont.measurable measurable_const
    exact measurableSet_Icc

  -- 2. Find a dominating function.
  -- Prove continuity of xut (x + ε • δx) (u + ε • δu) t.
  have h_cont_xut : Continuous (fun (pair : ℝ × ℝ) => xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) := by
    let A : ℝ × ℝ → Fin n → ℝ := fun pair => (x + pair.1 • δx) pair.2
    let B : ℝ × ℝ → Fin m → ℝ := fun pair => (u + pair.1 • δu) pair.2
    let C : ℝ × ℝ → Fin 1 → ℝ := fun pair _ => pair.2
    have hA_cont : Continuous A := by
      unfold A
      have : (fun pair : ℝ × ℝ => (x + pair.1 • δx) pair.2) =
             (fun pair => x pair.2 + pair.1 • δx pair.2) := by
        ext pair
        simp
      rw [this]
      refine Continuous.add (hx_cont.comp continuous_snd) ?_
      refine Continuous.smul continuous_fst (hδx_cont.comp continuous_snd)
    have hB_cont : Continuous B := by
      unfold B
      have : (fun pair : ℝ × ℝ => (u + pair.1 • δu) pair.2) =
             (fun pair => u pair.2 + pair.1 • δu pair.2) := by
        ext pair
        simp
      rw [this]
      refine Continuous.add (hu_cont.comp continuous_snd) ?_
      refine Continuous.smul continuous_fst (hδu_cont.comp continuous_snd)
    have hC_cont : Continuous C := by
      unfold C
      refine continuous_pi fun i => ?_
      exact continuous_snd
    unfold xut Three_fpasteFin funmap_Three
    exact Three_pasteFin_comp_continuous A B C hA_cont hB_cont hC_cont

  -- Prove continuity of (ε, t) ↦ L ε t on ℝ × ℝ.
  have h_cont_L : Continuous (fun (p : ℝ × ℝ) => L p.1 p.2) := by
    unfold L
    -- Decompose L and prove continuity of each term.
    have h_cont_g : Continuous (fun (pair : ℝ × ℝ) => g (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) := by
      exact hg_cont.comp h_cont_xut
    have h_cont_f : Continuous (fun (pair : ℝ × ℝ) => f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2)) := by
      exact hf_cont.comp h_cont_xut
    have h_cont_deriv : Continuous (fun (pair : ℝ × ℝ) => deriv (x + pair.1 • δx) pair.2) := by
      have : (fun (pair : ℝ × ℝ) => deriv (x + pair.1 • δx) pair.2) =
             (fun (pair : ℝ × ℝ) => deriv x pair.2 + pair.1 • deriv δx pair.2) := by
        ext pair k
        rw [h_deriv_add pair.1, Pi.add_apply, Pi.smul_apply]
      rw [this]
      refine Continuous.add ?_ ?_
      · -- First term: pair ↦ deriv x pair.2.
        exact hderiv_x_cont.comp continuous_snd
      · -- Second term: pair ↦ pair.1 • deriv δx pair.2.
        refine Continuous.smul continuous_fst ?_
        exact hderiv_δx_cont.comp continuous_snd
    have h_cont_sub : Continuous (fun (pair : ℝ × ℝ) => f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2) :=
      Continuous.sub h_cont_f h_cont_deriv
    have h_cont_p : Continuous (fun (pair : ℝ × ℝ) => (p + pair.1 • δp) pair.2) := by
      have : (fun (pair : ℝ × ℝ) => (p + pair.1 • δp) pair.2) =
             (fun (pair : ℝ × ℝ) => p pair.2 + pair.1 • δp pair.2) := by
        ext ⟨ε, t⟩
        simp
      rw [this]
      have h1 : Continuous (fun (pair : ℝ × ℝ) => p pair.2) :=
        hp_cont.comp continuous_snd
      have h2 : Continuous (fun (pair : ℝ × ℝ) => pair.1 • δp pair.2) := by
        refine Continuous.smul continuous_fst ?_
        exact hδp_cont.comp continuous_snd
      exact Continuous.add h1 h2
    have h_cont_dot : Continuous (fun (pair : ℝ × ℝ) => ((p + pair.1 • δp) pair.2) ⬝ᵥ (f (xut (x + pair.1 • δx) (u + pair.1 • δu) pair.2) - deriv (x + pair.1 • δx) pair.2)) := by
      simp only [dotProduct]
      apply continuous_finsetSum
      intro i _
      apply Continuous.mul
      · exact (continuous_apply i).comp h_cont_p
      · exact (continuous_apply i).comp h_cont_sub
    exact Continuous.add h_cont_g h_cont_dot

  -- Key point: the derivative of L with respect to ε is also continuous.
  have h_cont_L_deriv : Continuous fun (pt : ℝ × ℝ) => deriv (fun ε' => L ε' pt.2) pt.1 := by
      -- Prove continuity using the existing derivative formula.
      let δv : ℝ → Fin (n + m + 1) → ℝ := fun t => Three_pasteFin (δx t) (δu t) (fun _ => (0 : ℝ))
      have h_cont_δv : Continuous δv := by
        unfold δv
        exact Three_pasteFin_comp_continuous δx δu (fun _ _ => (0 : ℝ)) hδx_cont hδu_cont continuous_const
      have h_cont_xut_xu : Continuous (fun t => xut x u t) :=
        xut_continuous x u hx_cont hu_cont
      let expr : ℝ × ℝ → ℝ := fun pt =>
        (fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) +
        dotProduct (δp pt.2) (f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2) +
        dotProduct (p pt.2 + pt.1 • δp pt.2) ((fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2)
      -- Derivative expression from h_deriv_eq.
      have h_deriv_eq : ∀ (pt : ℝ × ℝ), deriv (fun ε' => L ε' pt.2) pt.1 = expr pt := by
        intro pt
        let ε := pt.1
        let t := pt.2
        have hδv_eq : ∀ t i, δv t i = if h : (i : ℕ) < n then δx t ⟨i, h⟩ else if h' : (i : ℕ) < n + m then δu t ⟨i - n, by omega⟩ else 0 := by
          intro t i
          dsimp [δv, Three_pasteFin, pasteFin, Three_pasteFin_fstsnd_trd]
          by_cases hi : (i : ℕ) < n
          · simp [hi]
            intro h_contra
            omega
          · by_cases hi' : (i : ℕ) < n + m
            · have : i.val - n < m := by omega
              simp [hi, hi']
            · simp [hi, hi']
        -- Prove the translation identity: deriv f a = deriv (fun h => f (a + h)) 0.
        have deriv_shift (f : ℝ → ℝ) (a : ℝ) : deriv f a = deriv (fun h => f (a + h)) 0 := by
          rw [show (fun h : ℝ => f (a + h)) = (fun x : ℝ => f (x + a)) by ext h; rw [add_comm]]
          rw [deriv_comp_add_const, zero_add]
        rw [deriv_shift (fun ε' => L ε' t) ε]
        -- Define the translated function.
        have hx_shift_smooth : ContDiff ℝ 1 (fun s => x s + ε • δx s) :=
          hx_smooth.add (hδx_smooth.const_smul ε)
        have hu_shift_smooth : ContDiff ℝ 1 (fun s => u s + ε • δu s) :=
          hu_smooth.add (hδu_smooth.const_smul ε)
        have hp_shift_smooth : ContDiff ℝ 1 (fun s => p s + ε • δp s) :=
          hp_smooth.add (hδp_smooth.const_smul ε)
        -- Apply deriv_L_at_zero.
        have h_deriv_result := deriv_L_at_zero f g
          (fun s => x s + ε • δx s) (fun s => u s + ε • δu s) (fun s => p s + ε • δp s)
          δx δu δp δv hf_smooth hg_smooth hx_shift_smooth hδx_smooth hδu_smooth hδp_smooth hδv_eq t
        have h_L_expand : (fun (h : ℝ) => L (ε + h) t) = fun (h: ℝ) =>
          g (xut ((fun s => x s + ε • δx s) + h • δx) ((fun s => u s + ε • δu s) + h • δu) t) +
          ((fun s => p s + ε • δp s) + h • δp) t ⬝ᵥ
          (f (xut ((fun s => x s + ε • δx s) + h • δx) ((fun s => u s + ε • δu s) + h • δu) t) -
          deriv ((fun s => x s + ε • δx s) + h • δx) t) := by
          ext h
          simp [L, Pi.add_apply, Pi.smul_apply]
          have h_state : x + (ε + h) • δx = (fun s => x s + ε • δx s) + h • δx := by
            ext s
            simp only [Pi.add_apply, Pi.smul_apply, add_smul]
            abel
          have h_control : u + (ε + h) • δu = (fun s => u s + ε • δu s) + h • δu := by
            ext s; simp [add_smul]; abel
          rw [←h_state, ←h_control]
          ring
        rw [h_L_expand]
        unfold expr
        simp only [ε, t]
        exact h_deriv_result
      have h_eq : (fun (pt : ℝ × ℝ) => deriv (fun ε' => L ε' pt.2) pt.1) = expr := by
        ext pt
        exact h_deriv_eq pt
      rw [h_eq]

      -- Prove continuity of each term.
      have h_cont_fderiv_g : Continuous (fderiv ℝ g) :=
        hg_smooth.continuous_fderiv (by norm_num)
      have h_cont_fderiv_f : Continuous (fderiv ℝ f) :=
        hf_smooth.continuous_fderiv (by norm_num)
      -- Prove continuity of Φ(ε,t) = xut (x + ε • δx) (u + ε • δu) t.
      have h_cont_Φ : Continuous (fun (pt : ℝ × ℝ) => xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) :=
        h_cont_xut
      -- First term: (fderiv ℝ g (Φ(ε,t))) (δv t).
      have h_cont_fderiv_g_comp : Continuous (fun (pt : ℝ × ℝ) => fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        h_cont_fderiv_g.comp h_cont_Φ
      have h_cont_term1 : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ g (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2)) :=
        Continuous.clm_apply h_cont_fderiv_g_comp (h_cont_δv.comp continuous_snd)
      -- Second term: δp t ⬝ᵥ (f (Φ(ε,t)) - deriv (x + ε • δx) t).
      have h_cont_f_comp : Continuous (fun (pt : ℝ × ℝ) => f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        hf_cont.comp h_cont_Φ
      have h_cont_deriv_x_eps : Continuous (fun (pt : ℝ × ℝ) => deriv (x + pt.1 • δx) pt.2) := by
        have h_eq : (fun (pt : ℝ × ℝ) => deriv (x + pt.1 • δx) pt.2) =
                    (fun (pt : ℝ × ℝ) => deriv x pt.2 + pt.1 • deriv δx pt.2) := by
          ext pt
          rw [h_deriv_add' pt.1 pt.2]
        rw [h_eq]
        refine Continuous.add ?_ ?_
        · exact hderiv_x_cont.comp continuous_snd
        · refine Continuous.smul continuous_fst ?_
          exact hderiv_δx_cont.comp continuous_snd
      have h_cont_sub1 : Continuous (fun (pt : ℝ × ℝ) => f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2) :=
        Continuous.sub h_cont_f_comp h_cont_deriv_x_eps
      have h_cont_term2 : Continuous (fun (pt : ℝ × ℝ) => δp pt.2 ⬝ᵥ (f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2) - deriv (x + pt.1 • δx) pt.2)) := by
        simp only [dotProduct]
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact Continuous.mul ((continuous_apply i).comp (hδp_cont.comp continuous_snd))
          ((continuous_apply i).comp h_cont_sub1)
      -- Third term: (p t + ε • δp t) ⬝ᵥ ((fderiv ℝ f (Φ(ε,t))) (δv t) - deriv δx t).
      -- First prove continuity of (p t + ε • δp t).
      have h_cont_p_comb : Continuous (fun (pt : ℝ × ℝ) => p pt.2 + pt.1 • δp pt.2) := by
        refine Continuous.add ?_ ?_
        · exact hp_cont.comp continuous_snd
        · refine Continuous.smul continuous_fst ?_
          exact hδp_cont.comp continuous_snd
      have h_cont_fderiv_f_comp : Continuous (fun (pt : ℝ × ℝ) => fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) :=
        h_cont_fderiv_f.comp h_cont_Φ
      have h_cont_term3_inner : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2)) :=
        Continuous.clm_apply h_cont_fderiv_f_comp (h_cont_δv.comp continuous_snd)
      have h_cont_term3_sub : Continuous (fun (pt : ℝ × ℝ) => (fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2) :=
        Continuous.sub h_cont_term3_inner (hderiv_δx_cont.comp continuous_snd)
      have h_cont_term3 : Continuous (fun (pt : ℝ × ℝ) =>
        (p pt.2 + pt.1 • δp pt.2) ⬝ᵥ ((fderiv ℝ f (xut (x + pt.1 • δx) (u + pt.1 • δu) pt.2)) (δv pt.2) - deriv δx pt.2)) := by
        simp only [dotProduct]
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact Continuous.mul ((continuous_apply i).comp h_cont_p_comb)
          ((continuous_apply i).comp h_cont_term3_sub)
      -- The sum of the three terms is continuous.
      exact Continuous.add (Continuous.add h_cont_term1 h_cont_term2) h_cont_term3
  have h_cont_L_at0_deriv : Continuous fun t => deriv (fun ε => L ε t) 0 :=
    h_cont_L_deriv.comp (continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩)

  -- Bound for the dominating function.
  have h_bound : ∃ (bound : ℝ → ℝ) (h_bound_int : Integrable bound),
    ∀ᵐ t ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖L' ε t‖ ≤ bound t ∧ ‖F' ε t‖ ≤ bound t := by
    -- Consider the compact set K = [-1, 1] × [t0, tf].
    let K : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc t0 tf
    have hK : IsCompact K := by
      exact isCompact_Icc.prod isCompact_Icc
    -- L is continuous on K, hence bounded.
    have h_cont_L_on : ContinuousOn (fun (p : ℝ × ℝ) => L p.1 p.2) K :=
      h_cont_L.continuousOn
    have hK_nonempty : K.Nonempty := by
      refine ⟨(0, t0), ⟨?_, ?_⟩⟩
      · constructor <;> norm_num
      · exact ⟨by linarith, by linarith⟩
    -- Obtain a bound for L on K.
    rcases hK.exists_isMaxOn hK_nonempty h_cont_L_on with ⟨p_L_max, hp_L_max, h_L_max⟩
    rcases hK.exists_isMinOn hK_nonempty h_cont_L_on with ⟨p_L_min, hp_L_min, h_L_min⟩
    set M1 := max (|L p_L_max.1 p_L_max.2|) (|L p_L_min.1 p_L_min.2|) with hM1_def

    -- The derivative is continuous on K, hence bounded.
    have h_cont_deriv_on : ContinuousOn (fun (p : ℝ × ℝ) => deriv (fun ε' => L ε' p.2) p.1) K :=
      h_cont_L_deriv.continuousOn
    -- Obtain a bound for the derivative F' of L on K.
    rcases hK.exists_isMaxOn hK_nonempty h_cont_deriv_on with ⟨p_deriv_max, hp_deriv_max, h_deriv_max⟩
    rcases hK.exists_isMinOn hK_nonempty h_cont_deriv_on with ⟨p_deriv_min, hp_deriv_min, h_deriv_min⟩
    set M2 := max (|deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1|)
                  (|deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1|) with hM2_def
    -- Choose M as the maximum of the two bounds plus 1.
    set M := max M1 M2 + 1 with hM_def
    -- Define the dominating function.
    set bound : ℝ → ℝ := fun t => M * Set.indicator (Set.Icc t0 tf) (fun _ => 1) t with h_bound_def
    have h_bound_integrable : Integrable bound := by
      have h_compact : IsCompact (Set.Icc t0 tf) := isCompact_Icc
      have h_vol : volume (Set.Icc t0 tf) < ⊤ := h_compact.measure_lt_top
      have h_int_on : IntegrableOn (fun _ => (1 : ℝ)) (Set.Icc t0 tf) volume := by
        exact integrableOn_const
      have h_meas_set : MeasurableSet (Set.Icc t0 tf) := measurableSet_Icc
      have h_indicator : Integrable ((Set.Icc t0 tf).indicator (fun _ => (1 : ℝ))) :=
        (MeasureTheory.integrable_indicator_iff h_meas_set).2 h_int_on
      exact h_indicator.const_mul M
    refine ⟨bound, h_bound_integrable, ?_⟩
    filter_upwards with t
    intro ε hε
    simp only [hL'_def, hF'_def, bound]
    rw [Set.indicator_apply]
    split_ifs with ht
    · -- When t ∈ Set.Icc t0 tf.
      simp only [mul_one]
      have hε' : ε ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
        rw [abs_lt] at hε
        constructor <;> linarith
      have h_pair : (ε, t) ∈ K := ⟨hε', ht⟩
      -- Establish the bound for L.
      have hL_bound : ‖L ε t‖ ≤ M1 := by
        have h_le_max : L ε t ≤ L p_L_max.1 p_L_max.2 := h_L_max h_pair
        have h_le_min : L p_L_min.1 p_L_min.2 ≤ L ε t := h_L_min h_pair
        -- Compute the absolute-value bound.
        have h_abs : |L ε t| ≤ M1 := by
          apply abs_le.mpr
          constructor
          · have h_neg_M2_le_min : -M1 ≤ L p_L_min.1 p_L_min.2 := by
              rw [hM1_def]
              have h1 : -|L p_L_min.1 p_L_min.2| ≤ L p_L_min.1 p_L_min.2 := neg_abs_le _
              have h2 : -(|L p_L_max.1 p_L_max.2| ⊔ |L p_L_min.1 p_L_min.2|) ≤ -|L p_L_min.1 p_L_min.2| := neg_le_neg (le_sup_right)
              exact le_trans h2 h1
            linarith
          · have h_max_le : L p_L_max.1 p_L_max.2 ≤ M1 := by
              rw [hM1_def]
              apply le_trans (le_abs_self _)
              exact le_sup_left
            linarith
        rwa [Real.norm_eq_abs]
      have hL_bound' : ‖L ε t‖ ≤ M := by
        exact le_trans hL_bound (le_trans (le_max_left _ _) (by linarith))
      -- Establish the bound for the derivative.
      have hF_bound : ‖deriv (fun ε' => L ε' t) ε‖ ≤ M2 := by
        have h_le_max : deriv (fun ε' => L ε' t) ε ≤ deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1 :=
          h_deriv_max h_pair
        have h_le_min : deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1 ≤ deriv (fun ε' => L ε' t) ε :=
          h_deriv_min h_pair
        -- Compute the absolute-value bound.
        have h_abs : |deriv (fun ε' => L ε' t) ε| ≤ M2 := by
          apply abs_le.mpr
          constructor
          · have h_bound_min : -M2 ≤ deriv (fun ε' => L ε' p_deriv_min.2) p_deriv_min.1 := by
              rw [hM2_def]
              apply le_trans (neg_le_neg le_sup_right)
              exact neg_abs_le _
            exact le_trans h_bound_min h_le_min
          · have h_bound_max : deriv (fun ε' => L ε' p_deriv_max.2) p_deriv_max.1 ≤ M2 := by
              rw [hM2_def]
              apply le_trans (le_abs_self _)
              exact le_sup_left
            exact le_trans h_le_max h_bound_max
        rwa [Real.norm_eq_abs]
      have hF_bound' : ‖deriv (fun ε' => L ε' t) ε‖ ≤ M := by
        exact le_trans hF_bound (le_trans (le_max_right _ _) (by linarith))
      exact ⟨hL_bound', hF_bound'⟩
    · -- When t ∉ Set.Icc t0 tf.
      simp only [norm_zero, mul_zero, le_refl, true_and]

  -- 3. Extract bound and the associated information from h_bound.
  rcases h_bound with ⟨bound, h_bound_int, h_bound_norm⟩
  have h_bound0_L' : ∀ᵐ (t : ℝ), ‖L' 0 t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    -- Zero lies in the ball.
    have h_zero : (0 : ℝ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    -- Apply the hypothesis.
    exact (ht 0 h_zero).left
  -- Establish the domination condition for F' 0.
  have h_bound0_F' : ∀ᵐ (t : ℝ), ‖F' 0 t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    have h_zero : (0 : ℝ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    exact (ht 0 h_zero).right

  -- Prove the required parameter differentiability near ε=0 for almost every t.
  have h_diff_neigh : ∀ᵐ (t : ℝ) ∂volume,
    ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun ε => L' ε t) (F' ε t) ε := by
    filter_upwards with t
    intro ε hε
    rw [hL'_def, hF'_def]
    by_cases ht : t ∈ Set.Icc t0 tf
    · -- When t ∈ Set.Icc t0 tf.
      simp only [ht, ite_true]
      -- Show that L is differentiable with respect to ε at the chosen ε.
      have h_L_has_deriv : HasDerivAt (fun ε' => L ε' t) (deriv (fun ε' => L ε' t) ε) ε := by
        -- Prove that L is C¹ with respect to ε.
        have h_L_diff: DifferentiableAt ℝ (fun ε' : ℝ => L ε' t) ε := by
          -- Decompose L ε t into combinations of differentiable functions.
          set A := fun ε' : ℝ => xut (x + ε' • δx) (u + ε' • δu) t with hA_def
          set B := fun ε' : ℝ => (p + ε' • δp) t with hB_def
          set C := fun ε' : ℝ => deriv (x + ε' • δx) t with hC_def
          -- Prove differentiability of each constituent.
          have hA_diff : DifferentiableAt ℝ A ε := by
            dsimp [A, xut]
            let F : ℝ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin 1 → ℝ) := fun ε' => ((x + ε' • δx) t, (u + ε' • δu) t, fun _ => t)
            have hF_diff : DifferentiableAt ℝ F ε := by
              refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ ?_)
              · -- First component: (x + ε' • δx) t.
                have : DifferentiableAt ℝ (fun ε' => x t + ε' • δx t) ε := by
                  refine DifferentiableAt.add (differentiableAt_const (x t)) ?_
                  have h_id : DifferentiableAt ℝ (fun ε' : ℝ => ε') ε := differentiableAt_id
                  exact DifferentiableAt.smul_const h_id (δx t)
                exact this
              · -- Second component: (u + ε' • δu) t.
                have : DifferentiableAt ℝ (fun ε' => u t + ε' • δu t) ε := by
                  refine DifferentiableAt.add (differentiableAt_const (u t)) ?_
                  have h_id : DifferentiableAt ℝ (fun ε' : ℝ => ε') ε := differentiableAt_id
                  exact DifferentiableAt.smul_const h_id (δu t)
                exact this
              · -- Third component: constant function.
                exact differentiableAt_const (fun _ => t)
            have h_three_pasteFin_diff : DifferentiableAt ℝ (fun (v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin 1 → ℝ)) => Three_pasteFin v.1 v.2.1 v.2.2) (F ε) := by
              rw [differentiableAt_pi]
              intro i
              dsimp [Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
              split_ifs
              · -- Project the first block (x).
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨i, ‹_›⟩
                let fst_map := ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ))
                exact (proj_i.comp fst_map).differentiableAt
              · -- Project the second block (u).
                rename_i h_not_lt
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) ⟨i - n, by omega⟩
                let fst_snd := (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin 1 → ℝ)).comp
                               (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ)))
                exact (proj_i.comp fst_snd).differentiableAt
              · -- Project the third block (t).
                rename_i h_not_lt_nm
                let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) ⟨i - (n + m), by omega⟩
                let snd_snd := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin 1 → ℝ)).comp
                               (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin m → ℝ) × (Fin 1 → ℝ)))
                exact (proj_i.comp snd_snd).differentiableAt
            exact DifferentiableAt.comp ε h_three_pasteFin_diff hF_diff
          have hB_diff : DifferentiableAt ℝ B ε := by
            dsimp [B]
            refine DifferentiableAt.add (differentiableAt_const (p t)) ?_
            exact DifferentiableAt.smul_const differentiableAt_id (δp t)
          have hC_diff : DifferentiableAt ℝ C ε := by
            have h_eq : C = fun ε' => deriv x t + ε' • deriv δx t := by
              ext ε' i
              dsimp [C]
              calc
                deriv (x + ε' • δx) t i = (deriv (x + ε' • δx) t) i := rfl
                _ = (deriv x t + ε' • deriv δx t) i := by rw [h_deriv_add' ε' t]
            rw [h_eq]
            refine DifferentiableAt.add (differentiableAt_const (deriv x t)) ?_
            exact DifferentiableAt.smul_const differentiableAt_id (deriv δx t)
          have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by norm_num)
          have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by norm_num)
          -- L ε t = g(A(ε)) + B(ε) • (f(A(ε)) - C(ε)); prove differentiability of each term.
          have hg_diff : DifferentiableAt ℝ (fun ε' => g (A ε')) ε :=
            hg_diff.differentiableAt.comp ε hA_diff
          have hf_diff : DifferentiableAt ℝ (fun ε' => f (A ε')) ε :=
            hf_diff.differentiableAt.comp ε hA_diff
          have h_sub_diff : DifferentiableAt ℝ (fun ε' => f (A ε') - C ε') ε :=
            DifferentiableAt.sub hf_diff hC_diff
          have h_dot_diff : DifferentiableAt ℝ (fun ε' => B ε' ⬝ᵥ (f (A ε') - C ε')) ε := by
            simp_rw [dotProduct]
            refine differentiableAt_finSum_apply _ ε (fun i => ?_)
            have h1 : DifferentiableAt ℝ (fun ε' => B ε' i) ε := by
              dsimp [B]
              exact differentiableAt_const (p t i) |>.add (differentiableAt_id.mul_const _)
            have h2 : DifferentiableAt ℝ (fun ε' => (f (A ε') - C ε') i) ε := by
              let proj_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
              have h_proj : DifferentiableAt ℝ proj_i (f (A ε) - C ε) :=
                proj_i.differentiable.differentiableAt
              exact DifferentiableAt.comp ε h_proj h_sub_diff
            exact DifferentiableAt.mul h1 h2
          -- L is a sum of differentiable functions.
          exact DifferentiableAt.add hg_diff h_dot_diff
        exact h_L_diff.hasDerivAt
      exact h_L_has_deriv
    · -- When t ∉ Set.Icc t0 tf.
      simp only [ht, ite_false]
      exact hasDerivAt_const ε (0 : ℝ)

  -- Verify the hypotheses for differentiation under the integral.
  have hF_meas' : ∀ᶠ (ε : ℝ) in 𝓝 0, AEStronglyMeasurable (L' ε) volume := by
    filter_upwards with ε
    exact (h_meas ε).aestronglyMeasurable
  have hF_int : Integrable (L' 0) := by
    exact Integrable.mono' h_bound_int (h_meas 0).aestronglyMeasurable h_bound0_L'
  have hF'_aemeas : AEStronglyMeasurable (F' 0) volume := by
    have hF'_meas: Measurable (F' 0) := by
      simp [hF'_def]
      refine Measurable.ite measurableSet_Icc ?_ measurable_const
      apply Continuous.measurable
      exact h_cont_L_at0_deriv
    exact hF'_meas.aestronglyMeasurable
  have h_bound' : ∀ᵐ (t : ℝ), ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖F' ε t‖ ≤ bound t := by
    filter_upwards [h_bound_norm] with t ht
    intro ε hε
    exact (ht ε hε).right
  -- Apply dominated differentiation under the integral: hasDerivAt_integral_of_dominated_loc_of_deriv_le.
  have h_has_deriv : HasDerivAt (fun ε => ∫ t, L' ε t) (∫ t, F' 0 t) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 (by norm_num)) hF_meas' hF_int hF'_aemeas h_bound'
      h_bound_int h_diff_neigh).2

  -- Relate the integral of the derivative of L to the derivative of Fnm_J_aug_fun.
  have h_int_L'_eq : (fun ε => Fnm_J_aug_fun t0 tf f g (x + ε • δx) (u + ε • δu) (p + ε • δp)) =
                     (fun ε => ∫ t, L' ε t) := by
    ext ε
    unfold Fnm_J_aug_fun
    calc
      ∫ t in t0..tf, g (xut (x + ε • δx) (u + ε • δu) t) +
        (p + ε • δp) t ⬝ᵥ (f (xut (x + ε • δx) (u + ε • δu) t) - deriv (x + ε • δx) t)
      = ∫ t in t0..tf, L ε t := by simp [hL_def]
    _ = ∫ t, L' ε t := by
      have h_int_L_eq : ∫ t : ℝ, L' ε t = ∫ t in t0..tf, L ε t := by
        calc
          ∫ t : ℝ, L' ε t = ∫ t : ℝ, (if t ∈ Set.Icc t0 tf then L ε t else 0) := by rw [hL'_def]
          _ = ∫ t : ℝ, Set.indicator (Set.Icc t0 tf) (L ε) t := by
            congr with t
            simp [Set.indicator_apply]
          _ = ∫ t in Set.Icc t0 tf, L ε t := integral_indicator measurableSet_Icc
          _ = ∫ t in t0..tf, L ε t := by
            rw [intervalIntegral.integral_of_le (le_of_lt h_time)]
            rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc t0 tf))]
            let msIcc : MeasurableSet (Set.Icc t0 tf) := measurableSet_Icc
            have h_ae_eq : ∀ᵐ t, t ∈ Set.Ioc t0 tf ↔ t ∈ Set.Icc t0 tf := by
              rw [MeasureTheory.ae_iff]
              have h_bad_eq : {t | ¬(t ∈ Set.Ioc t0 tf ↔ t ∈ Set.Icc t0 tf)} ⊆ {t0} := by
                intro t ht
                simp only [Set.mem_setOf_eq, not_iff, Set.mem_Ioc, Set.mem_Icc] at ht
                have h_t_diff : t ∈ Set.Icc t0 tf ∧ t ∉ Set.Ioc t0 tf := by
                  have h_subset : t ∈ Set.Ioc t0 tf → t ∈ Set.Icc t0 tf :=
                    fun h => Set.Ioc_subset_Icc_self h
                  tauto
                rcases h_t_diff with ⟨h_in_cc, h_not_in_oc⟩
                have h_eq_t : t = t0 := by
                  simp [Set.mem_Ioc, not_and] at h_not_in_oc
                  have h_not_lt : ¬ t0 < t := by
                    intro h_lt
                    have : tf < t := h_not_in_oc h_lt
                    linarith [this, h_in_cc.2]
                  linarith [h_in_cc.1]
                rw [h_eq_t]
                exact Set.mem_singleton t0
              apply measure_mono_null h_bad_eq (measure_singleton t0)
            rw [← integral_indicator msIcc]
            apply integral_congr_ae
            filter_upwards [h_ae_eq] with t ht
            simp [Set.indicator_apply, ht]
      rw [←h_int_L_eq]
  rw [h_int_L'_eq]
  convert! h_has_deriv using 1
  rw [intervalIntegral.integral_of_le h_time.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← MeasureTheory.integral_indicator measurableSet_Icc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc t0 tf <;>
    simp only [F', L, Set.indicator_apply, ht, if_pos]

end MinimalOptimalControl

namespace MinimalOptimalControl

open ThreePasteFin MeasureTheory Set Filter Function
open scoped Topology BigOperators

variable {n m : ℕ}

/-- The time coordinate of the combined state-control variation is zero. -/
def paperDirection (dx : Fin n → ℝ) (du : Fin m → ℝ) : Fin (n+m+1) → ℝ :=
  (∑ i : Fin n, dx i • Fnm_e_xn_basis i) +
    (∑ j : Fin m, du j • Fnm_e_um_basis j)

lemma paperDirection_apply (dx : Fin n → ℝ) (du : Fin m → ℝ)
    (k : Fin (n+m+1)) :
    paperDirection dx du k =
      if h : (k : ℕ) < n then dx ⟨k,h⟩
      else if h' : (k : ℕ) < n+m then du ⟨k-n, by omega⟩ else 0 := by
  classical
  unfold paperDirection
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : (k : ℕ) < n
  · have hxs : ∀ i : Fin n, Fnm_e_xn_basis (m := m) i k =
        if i = ⟨k,hk⟩ then 1 else 0 := by
      intro i
      simp [Fnm_e_xn_basis, Fin.ext_iff, eq_comm]
    have hus : ∀ j : Fin m, Fnm_e_um_basis (n := n) j k = 0 := by
      intro j
      have hne : (k : ℕ) ≠ n+j := by omega
      simp [Fnm_e_um_basis, Fin.ext_iff, hne]
    simp [hxs, hus, hk]
  · have hxs : ∀ i : Fin n, Fnm_e_xn_basis (m := m) i k = 0 := by
      intro i
      have hne : (k : ℕ) ≠ i := by omega
      simp [Fnm_e_xn_basis, Fin.ext_iff, hne]
    by_cases hkm : (k : ℕ) < n+m
    · have hus : ∀ j : Fin m, Fnm_e_um_basis (n := n) j k =
          if j = ⟨k-n, by omega⟩ then 1 else 0 := by
        intro j
        have heq : (k : ℕ) = n+j ↔ (j : ℕ) = k-n := by omega
        simp [Fnm_e_um_basis, Fin.ext_iff, heq]
      simp [hxs, hus, hk, hkm]
    · have hus : ∀ j : Fin m, Fnm_e_um_basis (n := n) j k = 0 := by
        intro j
        have hne : (k : ℕ) ≠ n+j := by omega
        simp [Fnm_e_um_basis, Fin.ext_iff, hne]
      simp [hxs, hus, hk, hkm]

lemma paperDirection_continuous {dx : ℝ → Fin n → ℝ} {du : ℝ → Fin m → ℝ}
    (hx : Continuous dx) (hu : Continuous du) :
    Continuous (fun t ↦ paperDirection (dx t) (du t)) := by
  unfold paperDirection
  exact (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hx).smul continuous_const).add
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp hu).smul continuous_const)

lemma paperDirection_split (dx z : Fin n → ℝ) (du : Fin m → ℝ) :
    paperDirection dx du = paperDirection z du + paperDirection (dx-z) (0 : Fin m → ℝ) := by
  simp only [paperDirection, Pi.sub_apply, Pi.zero_apply, sub_smul, zero_smul,
    Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib]
  abel

/- The state contribution to the first variation is the pairing of the Hamiltonian state gradient with the state variation `dx`. -/
lemma paper_state_pairing
    (f : (Fin (n+m+1) → ℝ) → Fin n → ℝ) (g : (Fin (n+m+1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (p : ℝ → Fin n → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) (dx : Fin n → ℝ) :
    fderiv ℝ g (xut x u t) (paperDirection dx (0 : Fin m → ℝ)) +
      p t ⬝ᵥ fderiv ℝ f (xut x u t) (paperDirection dx (0 : Fin m → ℝ)) =
      grad_H_x' f g (x t) (u t) (p t) t ⬝ᵥ dx := by
  simp only [paperDirection, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_H_x'_component_eq n m t f g x u p hf hg i (by omega)]
  ring

lemma paper_hasDerivAt_dot {p y : ℝ → Fin n → ℝ} {p' y' : Fin n → ℝ} {t : ℝ}
    (hp : HasDerivAt p p' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ p s ⬝ᵥ y s) (p' ⬝ᵥ y t + p t ⬝ᵥ y') t := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦
    ((hasDerivAt_pi.mp hp) i).mul ((hasDerivAt_pi.mp hy) i))
  convert! h using 1
  · funext s
    simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
  · simp only [dotProduct, Finset.sum_add_distrib]

/-- Parameterization of state and control trajectories in a normed space, with reduced endpoint and cost derivatives and compatibility with the linearized ODE.
These fields are explicit analytical regularity assumptions, not assumptions of multipliers, costates, stationarity, or optimality. Tangent coverage includes every C¹ control direction. -/
structure RegularEndpointModel (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (t0 tf : ℝ) (x0 : Fin n → ℝ)
    (f : (Fin (n+m+1) → ℝ) → Fin n → ℝ) (g : (Fin (n+m+1) → ℝ) → ℝ) where
  state : U → ℝ → Fin n → ℝ
  control : U → ℝ → Fin m → ℝ
  base : U
  state_smooth : ∀ w, ContDiff ℝ 1 (state w)
  control_smooth : ∀ w, ContDiff ℝ 1 (control w)
  initial : ∀ w, state w t0 = x0
  uniform_continuity_at_base : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝 base,
    ∀ t ∈ Icc t0 tf, ‖state w t-state base t‖ < ε ∧
      ‖control w t-control base t‖ < ε
  dynamics : ∀ w t, t ∈ Icc t0 tf →
    deriv (state w) t = f (xut (state w) (control w) t)
  endpointDerivative : U →L[ℝ] (Fin n → ℝ)
  costDerivative : U →L[ℝ] ℝ
  endpoint_hasStrictFDerivAt : HasStrictFDerivAt (fun w ↦ state w tf) endpointDerivative base
  cost_hasStrictFDerivAt : HasStrictFDerivAt
    (fun w ↦ Fnm_J_u_Lagrange t0 tf g (state w) (control w)) costDerivative base
  endpoint_surjective : Function.Surjective endpointDerivative
  tangent_coverage : ∀ du : ℝ → Fin m → ℝ, ContDiff ℝ 1 du →
    ∃ (w : U) (z : ℝ → Fin n → ℝ), ContDiff ℝ 1 z ∧ z t0 = 0 ∧
      (∀ t ∈ Icc t0 tf,
        deriv z t = fderiv ℝ f (xut (state base) (control base) t)
          (paperDirection (z t) (du t))) ∧
      endpointDerivative w = z tf ∧
      costDerivative w = ∫ t in t0..tf,
        fderiv ℝ g (xut (state base) (control base) t) (paperDirection (z t) (du t))

/- Local minimality of the original integral cost among feasible trajectories represented by the parameter model. This definition involves neither the augmented functional nor a costate. -/
def RegularEndpointModel.IsOriginalLocalMin
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {t0 tf : ℝ} {x0 : Fin n → ℝ}
    {f : (Fin (n+m+1) → ℝ) → Fin n → ℝ} {g : (Fin (n+m+1) → ℝ) → ℝ}
    (M : RegularEndpointModel U t0 tf x0 f g) : Prop :=
  IsLocalMinOn (fun w ↦ Fnm_J_u_Lagrange t0 tf g (M.state w) (M.control w))
    {w | IsAdmissibleSolution t0 tf x0 (M.state M.base tf) f (M.state w) (M.control w)}
    M.base

end MinimalOptimalControl

/-! Endpoint Lagrange multipliers: used after the parameter model and before the local-minimality-to-stationarity proof. -/
namespace PaperEndpoint

open Set

/- Surjectivity of the endpoint derivative excludes abnormal multipliers and permits normalizing the cost multiplier to one.
Obtain `J' v + lam (E' v) = 0` from local minimality on the endpoint level set, for use in determining the terminal costate. -/
theorem normal_multiplier
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {endpoint : U → V} {objective : U → ℝ} {u : U}
    {E' : U →L[ℝ] V} {J' : U →L[ℝ] ℝ}
    (hmin : IsLocalMinOn objective {v | endpoint v = endpoint u} u)
    (hE : HasStrictFDerivAt endpoint E' u)
    (hJ : HasStrictFDerivAt objective J' u)
    (hregular : Function.Surjective E') :
    ∃ lam : Module.Dual ℝ V, ∀ v, J' v + lam (E' v) = 0 := by
  have hext : IsLocalExtrOn objective {v | endpoint v = endpoint u} u := Or.inl hmin
  obtain ⟨Λ, c, hne, hstat⟩ := hext.exists_linear_map_of_hasStrictFDerivAt hE hJ
  have hc : c ≠ 0 := by
    intro hc
    have hΛ : Λ = 0 := by
      ext w
      obtain ⟨v, rfl⟩ := hregular w
      simpa [hc] using hstat v
    exact hne (by simp [hΛ, hc])
  refine ⟨c⁻¹ • Λ, fun v ↦ ?_⟩
  have hv := hstat v
  simp only [smul_eq_mul] at hv
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  nlinarith

/- Coordinate representation of a finite-dimensional endpoint multiplier: component `i` is the linear functional applied to basis vector `i`. -/
def multiplierVector {n : ℕ} (lam : Module.Dual ℝ (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ lam (Pi.single i 1)

/- Express the linear functional of the endpoint multiplier as a dot product, connecting the terminal costate with the endpoint variation. -/
lemma multiplier_apply {n : ℕ} (lam : Module.Dual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    lam v = multiplierVector lam ⬝ᵥ v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, multiplierVector, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PaperEndpoint

namespace MinimalOptimalControl
open ThreePasteFin MeasureTheory Set Filter Function
open scoped Topology BigOperators
variable {n m : ℕ}

/- Construct the costate from the endpoint multiplier and establish the full first variation of the augmented functional. Stationarity is a conclusion, not an input assumption. -/
theorem original_localMin_implies_gateaux_stationarity
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {t0 tf : ℝ} {x0 : Fin n → ℝ}
    {f : (Fin (n+m+1) → ℝ) → Fin n → ℝ} {g : (Fin (n+m+1) → ℝ) → ℝ}
    (M : RegularEndpointModel U t0 tf x0 f g) (ht : t0 < tf)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hmin : M.IsOriginalLocalMin) :
    ∃ p : ℝ → Fin n → ℝ, ContDiff ℝ 1 p ∧
      ∀ (dx : ℝ → Fin n → ℝ) (du : ℝ → Fin m → ℝ) (dp : ℝ → Fin n → ℝ),
        IsVariationBoundry n m t0 tf dx du dp →
        HasGateauxVariation f g t0 tf x0 (M.state M.base tf)
          (M.state M.base) (M.control M.base) p dx du dp := by
  let x := M.state M.base
  let u := M.control M.base
  have hx : ContDiff ℝ 1 x := M.state_smooth M.base
  have hu : ContDiff ℝ 1 u := M.control_smooth M.base
  have hlocal : IsLocalMinOn
      (fun w ↦ Fnm_J_u_Lagrange t0 tf g (M.state w) (M.control w))
      {w | M.state w tf = M.state M.base tf} M.base := by
    apply hmin.on_subset
    intro w hw
    exact ⟨M.initial w, hw, fun t ha hb ↦ M.dynamics w t ⟨ha,hb⟩⟩
  obtain ⟨lam, hlam⟩ := PaperEndpoint.normal_multiplier hlocal
    M.endpoint_hasStrictFDerivAt M.cost_hasStrictFDerivAt M.endpoint_surjective
  obtain ⟨p, hp, hterminal, hode⟩ := PaperAdjointHelpers.exists_contDiff_adjoint
    f g t0 tf x u ht hf hg hx hu (PaperEndpoint.multiplierVector lam)
  refine ⟨p, hp, ?_⟩
  intro dx du dp hboundary
  obtain ⟨hdx0, hdxf, hdx, hdu, hdp⟩ := hboundary
  obtain ⟨w, z, hz, hz0, hzode, hEz, hJz⟩ := M.tangent_coverage du hdu
  let y := dx-z
  let B : ℝ → ℝ := fun t ↦ p t ⬝ᵥ y t
  let B' : ℝ → ℝ := fun t ↦ deriv p t ⬝ᵥ y t + p t ⬝ᵥ deriv y t
  have hy : ContDiff ℝ 1 y := hdx.sub hz
  have hB : ∀ t, HasDerivAt B (B' t) t := fun t ↦
    paper_hasDerivAt_dot ((hp.differentiable one_ne_zero t).hasDerivAt)
      ((hy.differentiable one_ne_zero t).hasDerivAt)
  have hBc : Continuous B' := by
    dsimp [B']
    exact ((hp.continuous_deriv (by norm_num)).dotProduct hy.continuous).add
      (hp.continuous.dotProduct (hy.continuous_deriv (by norm_num)))
  let G : ℝ → ℝ := fun t ↦
    fderiv ℝ g (xut x u t) (paperDirection (z t) (du t))
  have hGc : Continuous G := by
    exact ((hg.continuous_fderiv (by norm_num)).comp
      (xut_continuous x u hx.continuous hu.continuous)).clm_apply
      (paperDirection_continuous hz.continuous hdu.continuous)
  have hpoint : ∀ t ∈ Icc t0 tf,
      fderiv ℝ g (xut x u t) (paperDirection (dx t) (du t)) +
        p t ⬝ᵥ (fderiv ℝ f (xut x u t) (paperDirection (dx t) (du t)) - deriv dx t) =
      G t - B' t := by
    intro t hti
    have hsplit := paperDirection_split (dx t) (z t) (du t)
    have hgrad := paper_state_pairing f g x u p hf hg t (dx t-z t)
    have hyd : deriv y t = deriv dx t-deriv z t :=
      ((hdx.differentiable one_ne_zero t).hasDerivAt.sub
        (hz.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [hsplit, map_add, map_add, dotProduct_sub, dotProduct_add]
    dsimp [G, B']
    rw [hode t hti, hyd, neg_dotProduct, dotProduct_sub]
    change _ = _ - (-(grad_H_x' f g (x t) (u t) (p t) t ⬝ᵥ (dx t-z t)) + _)
    rw [hzode t hti]
    linarith
  have hfull := Fnm_J_aug_fun_hasDerivAt t0 tf f g x u p dx du dp
    ht hf hg hx hu hp hdx hdu hdp
  have hzero : (∫ t in t0..tf, deriv (fun ε : ℝ ↦
      g (xut (x+ε•dx) (u+ε•du) t) + (p+ε•dp) t ⬝ᵥ
        (f (xut (x+ε•dx) (u+ε•du) t) - deriv (x+ε•dx) t)) 0) = 0 := by
    calc
      _ = ∫ t in t0..tf, G t-B' t := by
        apply intervalIntegral.integral_congr
        intro t hti
        rw [uIcc_of_le ht.le] at hti
        calc
          _ = fderiv ℝ g (xut x u t) (paperDirection (dx t) (du t)) +
              dp t ⬝ᵥ (f (xut x u t)-deriv x t) +
              p t ⬝ᵥ (fderiv ℝ f (xut x u t)
                (paperDirection (dx t) (du t))-deriv dx t) := by
            convert! deriv_L_at_zero f g x u p dx du dp
              (fun t ↦ paperDirection (dx t) (du t)) hf hg hx hdx hdu hdp
              (fun t i ↦ paperDirection_apply (dx t) (du t) i) t using 1
          _ = G t-B' t := by
            have hdyn := M.dynamics M.base t hti
            change deriv x t = f (xut x u t) at hdyn
            rw [hdyn, sub_self, dotProduct_zero, add_zero]
            exact hpoint t hti
      _ = M.costDerivative w - (B tf-B t0) := by
        rw [intervalIntegral.integral_sub (hGc.intervalIntegrable t0 tf)
          (hBc.intervalIntegrable t0 tf)]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hB t)
          (hBc.intervalIntegrable t0 tf)]
        rw [hJz]
      _ = M.costDerivative w + lam (M.endpointDerivative w) := by
        simp only [B, y, Pi.sub_apply, hdxf, hdx0, hz0, sub_self,
          dotProduct_zero, zero_sub, dotProduct_neg, sub_zero, sub_neg_eq_add]
        rw [hterminal, hEz, PaperEndpoint.multiplier_apply]
      _ = 0 := hlam w
  rw [hzero] at hfull
  unfold HasGateauxVariation
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hfull)
  have hlim : Tendsto
      (fun ε : ℝ ↦ (Fnm_J_aug_fun t0 tf f g (x+ε•dx) (u+ε•du) (p+ε•dp) -
        Fnm_J_aug_fun t0 tf f g x u p) / ε) (𝓝[≠] 0) (𝓝 0) := by
    change Tendsto (fun ε : ℝ ↦ (ε-0)⁻¹ •
      (Fnm_J_aug_fun t0 tf f g (x+ε•dx) (u+ε•du) (p+ε•dp) -
        Fnm_J_aug_fun t0 tf f g (x+0•dx) (u+0•du) (p+0•dp)))
      (𝓝[≠] 0) (𝓝 0) at hslope
    simpa only [sub_zero, zero_smul, add_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hslope
  exact hlim.mono_left inf_le_left

/-- Derive the normal first-order necessary conditions from constrained local minimality in the regular endpoint model, without assuming `h_stationary` or a preexisting costate. -/
theorem simplest_optimal_control_problem_of_regularModelLocalMin
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {t0 tf : ℝ} {x0 : Fin n → ℝ}
    {f : (Fin (n+m+1) → ℝ) → Fin n → ℝ} {g : (Fin (n+m+1) → ℝ) → ℝ}
    (M : RegularEndpointModel U t0 tf x0 f g) (ht : t0 < tf)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hmin : M.IsOriginalLocalMin) :
    ∃ p : ℝ → Fin n → ℝ, ContDiff ℝ 1 p ∧
      ∀ t ∈ Icc t0 tf, optimal_control_hamilton_canonical_equations
        f g (M.state M.base) (M.control M.base) p t := by
  apply simplest_optimal_control_problem_gateaux_eq_zero t0 tf x0 (M.state M.base tf)
    f g (M.state M.base) (M.control M.base) ht hf hg
    (M.state_smooth M.base) (M.control_smooth M.base)
  · exact ⟨M.initial M.base, rfl, fun t ha hb ↦ M.dynamics M.base t ⟨ha,hb⟩⟩
  · exact original_localMin_implies_gateaux_stationarity M ht hf hg hmin

end MinimalOptimalControl

namespace MinimalOptimalControl
open MeasureTheory Set Filter
open scoped Topology
variable {n m : ℕ}

/- Weak local minimality of the original fixed-endpoint problem in a uniform state and control neighborhood over the compact interval. Competitors range over all C¹ feasible state-control pairs. -/
def IsOriginalWeakLocalMin (t0 tf : ℝ) (x0 xf : Fin n → ℝ)
    (f : (Fin (n+m+1) → ℝ) → Fin n → ℝ) (g : (Fin (n+m+1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  IsAdmissibleSolution t0 tf x0 xf f x u ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ (y : ℝ → Fin n → ℝ) (v : ℝ → Fin m → ℝ),
    ContDiff ℝ 1 y → ContDiff ℝ 1 v → IsAdmissibleSolution t0 tf x0 xf f y v →
    (∀ t ∈ Icc t0 tf, ‖y t-x t‖ < ε ∧ ‖v t-u t‖ < ε) →
    Fnm_J_u_Lagrange t0 tf g x u ≤ Fnm_J_u_Lagrange t0 tf g y v

/- Use continuity of the trajectory model at its base point in the uniform norm to transfer local minimality to the parameter space used in the endpoint multiplier theorem. -/
theorem IsOriginalWeakLocalMin.in_regularModel
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {t0 tf : ℝ} {x0 xf : Fin n → ℝ}
    {f : (Fin (n+m+1) → ℝ) → Fin n → ℝ} {g : (Fin (n+m+1) → ℝ) → ℝ}
    (M : RegularEndpointModel U t0 tf x0 f g)
    (h : IsOriginalWeakLocalMin t0 tf x0 xf f g (M.state M.base) (M.control M.base)) :
    M.IsOriginalLocalMin := by
  obtain ⟨hbase, ε, hε, hmin⟩ := h
  have hxf : M.state M.base tf = xf := hbase.2.1
  change ∀ᶠ w in 𝓝[{w | IsAdmissibleSolution t0 tf x0 (M.state M.base tf) f
    (M.state w) (M.control w)}] M.base,
    Fnm_J_u_Lagrange t0 tf g (M.state M.base) (M.control M.base) ≤
      Fnm_J_u_Lagrange t0 tf g (M.state w) (M.control w)
  filter_upwards [(M.uniform_continuity_at_base ε hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hfes
  apply hmin (M.state w) (M.control w) (M.state_smooth w) (M.control_smooth w) _ hw
  simpa only [hxf] using hfes

/- Derive the normal first-order necessary conditions from weak local minimality of the original problem.
Analytical assumptions on the endpoint model and surjectivity of its endpoint derivative remain explicit; neither costate existence nor augmented stationarity is assumed. -/
theorem minimal_optimal_control_problem_of_localMin
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {t0 tf : ℝ} {x0 xf : Fin n → ℝ}
    {f : (Fin (n+m+1) → ℝ) → Fin n → ℝ} {g : (Fin (n+m+1) → ℝ) → ℝ}
    (M : RegularEndpointModel U t0 tf x0 f g) (ht : t0 < tf)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hmin : IsOriginalWeakLocalMin t0 tf x0 xf f g (M.state M.base) (M.control M.base)) :
    ∃ p : ℝ → Fin n → ℝ, ContDiff ℝ 1 p ∧
      ∀ t ∈ Icc t0 tf, optimal_control_hamilton_canonical_equations
        f g (M.state M.base) (M.control M.base) p t :=
  simplest_optimal_control_problem_of_regularModelLocalMin M ht hf hg
    (hmin.in_regularModel M)

end MinimalOptimalControl
