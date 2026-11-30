import OptimalControl.ThreePasteFin


namespace Funcational

/-
1. Linear functionals:
Suppose a functional J(x): Ω → ℝ satisfies
(1) Homogeneity: J(ax)=aJ(x) for admissible x, ax∈Ω and a∈ℝ.
(2) Additivity: J(x1+x2)=J(x1)+J(x2) for x1,x2,x1+x2∈Ω.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def myFunctional := E → 𝕜

-- Define a linear functional, i.e., a scalar-valued linear map.
def myLinearFunctional (f : E →ₗ[𝕜] 𝕜) : E →ₗ[𝕜] 𝕜 := f

def exampleFunctional : ℝ × ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun x => x.1 + x.2
    map_add' := by intros x y; simp; ring
    map_smul' := by intros r x; simp; ring }

-- Define the special case of a linear map `J : E → F`.
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (J : E → F) (s : Set E)

def flinear : Prop :=
  (∀ x1 x2, x1 ∈ s → x2 ∈ s → J (x1 + x2) = J x1 + J x2) ∧
  (∀ (a : ℝ) x, x ∈ s → J (a • x) = a • J x)

lemma flinear_smul (hJ : flinear J s) {a : ℝ} {x : E} (hx : x ∈ s) :
  J (a • x) = a • J x :=
  hJ.2 a x hx

lemma flinear_add (hJ : flinear J s) {x1 x2 : E} (hx1 : x1 ∈ s) (hx2 : x2 ∈ s):
  J (x1 + x2) = J x1 + J x2 :=
  hJ.1 x1 x2 hx1 hx2

lemma flinear_neg (hJ : flinear J s) {x : E} (hx : x ∈ s) :
  J (-x) = - J x := by
  -- Extract the linearity conditions.
  rcases hJ with ⟨h_add, h_smul⟩
  rw [← neg_one_smul ℝ x, h_smul (-1) x hx, neg_one_smul ℝ (J x)]

def is_vector_subspace : Prop :=
  (∀ x y, x ∈ s → y ∈ s → x + y ∈ s) ∧
  (∀ (a : ℝ) x, x ∈ s → a • x ∈ s)

lemma flinear_sub (hJ : flinear J s) (hs : is_vector_subspace s)
  {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
  J (x - y) = J x - J y := by
  -- Unfold flinear and sub.
  rcases hJ with ⟨h_add, h_smul⟩
  rcases hs with ⟨h_adds, h_scalars⟩
  -- Use y ∈ s ⇒ -y ∈ s.
  have h_neg_y : -y ∈ s := by
    rw [← neg_one_smul ℝ y]
    exact h_scalars (-1) y hy
  -- x + (-y) ∈ s ⇒ x - y ∈ s
  have h_sub : x + -y ∈ s := h_adds x (-y) hx h_neg_y
  -- Apply linearity.
  calc
    J (x - y)
      = J (x + -y) := by rw [sub_eq_add_neg]
    _ = J x + J (-y) := h_add x (-y) hx h_neg_y
    _ = J x + (- J y) := by
      rw [← neg_one_smul ℝ y, h_smul (-1) y hy, neg_one_smul]
    _ = J x - J y := by rw [sub_eq_add_neg]

lemma flinear_zero:
  ∀ s : Set E, flinear (fun _ => (0 : ℝ)) s := by
  intro s
  constructor
  · intros x y _ _
    simp
  · intros a x _
    simp

theorem flinear_vec0 (hlin : flinear J s) (h0 : (0 : E) ∈ s) :
  J 0 = 0 := by
  rcases hlin with ⟨_, h_smul⟩
  calc
    J 0 = J (0 • 0) := by rw [zero_smul]
       _ = 0 • J 0 := h_smul 0 0 h0
       _ = 0 := zero_smul ℝ (J 0)


/-
2.
Functional variation:
Suppose the increment ΔJ is the sum of a linear functional in the variation δx and a higher-order infinitesimal term.
ΔJ(x,δx) = δJ(x,δx) + g(x,δx)||δx||,
Then δJ is called the variation of J with respect to x, and J is called Gâteaux differentiable at x in this formulation.
Here g is real-valued.
The first term δJ(x,δx) is linear in δx, satisfying homogeneity and additivity;
the remainder g(x,δx)||δx|| is of higher order than ||δx||.
lim||δx||→0 g(x,δx) = 0.


Gâteaux form of functional variation:
Let X be a convex topological space (e.g., a Banach space), and U an open subset of X.
Suppose J : U → Y at y∈U along direction h∈X satisfies the following limit relation.
lim(t→0) J[y+th]-J[y] / t =J'[h],
Then J'[h] is called the Gâteaux variation of J at y along h.
If the relation holds for every h∈X, J has Gâteaux variations in all directions at that point.
-/

open Filter
open scoped Topology

variable {E F: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (J : E → ℝ) (J' : E → ℝ) (x h : E) (s : Set ℝ) (s0 : Submodule ℝ E)

-- Neighborhood formulation.
def HasGateauxVariation_nhds : Prop :=
  Tendsto (λ t : ℝ => (J (x + t • h) - J x) / t) (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 (J' h))

/- def HasGateauxVariation_nhds (J : E → ℝ) (J' : E → ℝ) (y h : E) (s : Set ℝ) : Prop :=
  Tendsto (fun t ↦ (J (y + t • h) - J y) / t) (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 (J' h)) -/

def GateauxVariational : Prop :=
  ∃ J' : E → ℝ, HasGateauxVariation_nhds J J' x h s


def HasGateauxVariation_nhds_corrected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J J' : E → ℝ) (x h : E) (s : Set ℝ) : Prop :=
  NeBot (𝓝[≠] (0 : ℝ) ⊓ 𝓟 s) ∧ HasGateauxVariation_nhds J J' x h s

/-- Compatibility projection from the corrected directional variation to the original interface `GateauxVariational`, for existing proofs. -/
lemma HasGateauxVariation_nhds_corrected.to_original
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J J' : E → ℝ} {x h : E} {s : Set ℝ}
    (hJ : HasGateauxVariation_nhds_corrected J J' x h s) :
    HasGateauxVariation_nhds J J' x h s :=
  hJ.2

/-- The corrected formulation is exactly the original directional variation plus nontriviality of the feasible nonzero-step filter. -/
lemma HasGateauxVariation_nhds_corrected_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J J' : E → ℝ} {x h : E} {s : Set ℝ} :
    HasGateauxVariation_nhds_corrected J J' x h s ↔
      NeBot (𝓝[≠] (0 : ℝ) ⊓ 𝓟 s) ∧ HasGateauxVariation_nhds J J' x h s :=
  Iff.rfl

/-- An all-directions definition correcting the single-direction quantification in `GateauxVariational`.

`directions` specifies the directions to check and `steps h` the feasible steps along h; all directional derivatives come from the same
continuous linear map `D`. This definition supports first-order analysis of augmented Bolza functionals, rather than choosing a derivative independently for each direction. -/
def GateauxDifferentiableAtOnDirections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → ℝ) (x : E) (directions : Set E) (steps : E → Set ℝ) : Prop :=
  ∃ D : E →L[ℝ] ℝ, ∀ h, h ∈ directions →
    HasGateauxVariation_nhds_corrected J (fun v ↦ D v) x h (steps h)


lemma GateauxDifferentiableAtOnDirections.to_original
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {x : E} {directions : Set E} {steps : E → Set ℝ}
    (hJ : GateauxDifferentiableAtOnDirections J x directions steps)
    {h : E} (hh : h ∈ directions) :
    GateauxVariational J x h (steps h) := by
  rcases hJ with ⟨D, hD⟩
  exact ⟨fun v ↦ D v, (hD h hh).to_original⟩

/-- The one-dimensional Fréchet derivative yields a nonvacuous corrected Gâteaux variation along the unit direction. -/
lemma HasDerivAt.hasGateauxVariation_nhds_corrected_unit
    {J : ℝ → ℝ} {x d : ℝ} (hJ : HasDerivAt J d x) :
    HasGateauxVariation_nhds_corrected J (fun v ↦ d * v) x 1 Set.univ := by
  constructor
  · simpa using (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))
  · unfold HasGateauxVariation_nhds
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hJ.tendsto_slope_zero

/-- One-dimensional differentiability gives a common Gâteaux derivative on the set of unit directions. -/
lemma HasDerivAt.gateauxDifferentiableAtOnUnitDirection
    {J : ℝ → ℝ} {x d : ℝ} (hJ : HasDerivAt J d x) :
    GateauxDifferentiableAtOnDirections J x {1} (fun _ ↦ Set.univ) := by
  refine ⟨d • (1 : ℝ →L[ℝ] ℝ), ?_⟩
  intro direction hDirection
  simp only [Set.mem_singleton_iff] at hDirection
  subst direction
  simpa using HasDerivAt.hasGateauxVariation_nhds_corrected_unit hJ

-- Epsilon-delta formulation.
def HasGateauxVariation_epsilon_delta :=
  ∀ ε > 0, ∃ δ > 0, ∀ t, |t| < δ → t ≠ 0 → t ∈ s →
    ‖(J (x + t • h) - J x) / t - J' h‖ < ε

-- Theorems about Gâteaux variations.
theorem HasGateauxVariation_nhds_imp_epsilon_delta
  {J J' : E → ℝ} {x h : E} {s : Set ℝ}
  (hJ : HasGateauxVariation_nhds J J' x h s) :
  ∀ ε > 0, ∃ δ > 0, ∀ t, |t| < δ → t ≠ 0 → t ∈ s →
    ‖(J (x + t • h) - J x) / t - J' h‖ < ε := by
  intro ε ε_pos
  -- Use Metric.tendsto_nhds to expand convergence into eventually dist < ε.
  have h_event : ∀ᶠ t in (𝓝[≠] 0 ⊓ 𝓟 s), dist ((J (x + t • h) - J x) / t) (J' h) < ε := by
    dsimp [HasGateauxVariation_nhds] at hJ
    rw [Metric.tendsto_nhds] at hJ
    exact hJ ε ε_pos
  -- Expand eventually as existence of M in the filter on which the property holds.
  rcases (Filter.eventually_iff_exists_mem.mp h_event) with ⟨M, M_mem, hM⟩
  -- Decompose M ∈ 𝓝[≠]0 ⊓ 𝓟 s into U ∈ 𝓝[≠]0 and V ∈ 𝓟 s with U ∩ V ⊆ M.
  rw [mem_inf_iff] at M_mem
  rcases M_mem with ⟨U, U_mem, V, V_mem, hUV⟩
  -- The principal-filter component gives s ⊆ V.
  have s_sub_V : s ⊆ V := (mem_principal.mp V_mem)
  -- Extract an open neighborhood W from U ∈ 𝓝[≠]0 with 0 ∈ W and W ∩ {x ≠ 0} ⊆ U.
  rcases (mem_nhdsWithin.mp U_mem) with ⟨W, W_open, h0W, hWsub⟩
  -- Obtain ball 0 r ⊆ W from the open neighborhood W.
  rcases (Metric.isOpen_iff.mp W_open 0 h0W) with ⟨r, r_pos, hr_ball⟩
  -- Choose δ = r.
  use r
  constructor
  · exact r_pos
  · intro t ht_lt hr_ne0 ht_in_s
    -- From |t| < r, obtain t ∈ ball 0 r.
    have t_in_ball : t ∈ Metric.ball (0 : ℝ) r := mem_ball_zero_iff.mpr ht_lt
    -- ball 0 r ⊆ W
    have t_in_W : t ∈ W := hr_ball t_in_ball
    -- Combine t ≠ 0 with W ∩ {x ≠ 0} ⊆ U.
    have t_in_U : t ∈ U := by
      apply hWsub
      simp [t_in_W, hr_ne0]
    -- From s ⊆ V, infer t ∈ V.
    have t_in_V : t ∈ V := s_sub_V ht_in_s
    -- Thus t ∈ U ∩ V ⊆ M.
    have t_in_M : t ∈ M := (by rw [hUV]; exact ⟨t_in_U, t_in_V⟩)
    -- On M, the property dist (...) < ε holds.
    have : dist ((J (x + t • h) - J x) / t) (J' h) < ε := hM t t_in_M
    -- Convert distance to a norm (on ℝ, the norm is absolute value).
    -- For real a and b, dist a b = |a - b|, and the real norm ‖...‖ equals absolute value.
    have habs: |(J (x + t • h) - J x) / t - J' h| < ε := by
     simpa [Real.dist_eq] using this
    simpa [Real.norm_eq_abs, dist_comm] using habs

theorem HasGateauxVariation_epsilon_delta_imp_nhds
  {J J' : E → ℝ} {x h : E} {s : Set ℝ}
  (h_eps : ∀ ε > 0, ∃ δ > 0, ∀ t, |t| < δ → t ≠ 0 → t ∈ s →
    ‖(J (x + t • h) - J x) / t - J' h‖ < ε) :
  HasGateauxVariation_nhds J J' x h s := by
  -- Expand the goal in epsilon form.
  dsimp [HasGateauxVariation_nhds]
  -- Use the metric characterization: Tendsto f l (𝓝 a) ↔ ∀ ε>0, ∀ᶠ x in l, dist (f x) a < ε.
  rw [Metric.tendsto_nhds]
  -- Construct an eventual property for arbitrary ε>0.
  intro ε ε_pos
  rcases h_eps ε ε_pos with ⟨δ, δ_pos, hδ⟩
  -- Define U = ball 0 δ \ {0} and M = U ∩ s.
  let U := Metric.ball (0 : ℝ) δ \ {0}
  let M := U ∩ s
  -- Prove U ∈ 𝓝[≠]0.
  have U_in : U ∈ 𝓝[≠] (0 : ℝ) := by
    -- Metric.ball 0 δ is open and contains 0.
    have hopen: IsOpen (Metric.ball (0 : ℝ) δ) := Metric.isOpen_ball
    have hball0: 0 ∈ Metric.ball (0 : ℝ) δ := by simp [δ_pos]
    -- For mem_nhdsWithin.mpr, provide an open set containing 0 whose intersection with {x ≠ 0} lies in U.
    refine mem_nhdsWithin.mpr ⟨Metric.ball (0 : ℝ) δ, hopen, hball0, ?_⟩
    -- Metric.Ball 0 δ ∩ {x ≠ 0} = Metric.Ball 0 δ \ {0} = U
    simp [U]
    intro x hx
    -- hx : x ∈ Metric.ball 0 δ ∧ x ∈ {0}ᶜ
    rcases hx with ⟨h_ball, h_ne0⟩
    exact ⟨h_ball, h_ne0⟩
  -- Show M ∈ 𝓝[≠]0 ⊓ 𝓟 s using inter_mem_inf.
  have M_in : M ∈ 𝓝[≠] (0 : ℝ) ⊓ 𝓟 s := inter_mem_inf U_in (mem_principal_self s)
  -- Prove M ⊆ {t | dist (f t) (J' h) < ε}.
  have M_subset : M ⊆ { t | dist ((J (x + t • h) - J x) / t) (J' h) < ε } := by
    intro t ht
    rcases ht with ⟨t_in_U, t_in_s⟩
    -- From t_in_U, t lies in the open ball centered at zero with radius δ and is nonzero.
    rcases t_in_U with ⟨t_in_ball, t_ne0⟩
    have ht_lt : |t| < δ := (mem_ball_zero_iff.mp t_in_ball)
    -- Apply the epsilon-delta hypothesis.
    have hnorm := hδ t ht_lt t_ne0 t_in_s
    simp only [Real.dist_eq]
    simpa [dist_comm, Real.dist_eq] using hnorm
  -- Use eventually_of_mem with M in the filter and the required subset relation.
  exact Filter.eventually_of_mem M_in M_subset

theorem HasGateauxVariation_nhds_iff_epsilon_delta
    {J J' : E → ℝ} {x h : E} {s : Set ℝ} :
    HasGateauxVariation_nhds J J' x h s
    ↔ HasGateauxVariation_epsilon_delta J J' x h s := by
  rw [HasGateauxVariation_epsilon_delta]
  constructor
  · exact HasGateauxVariation_nhds_imp_epsilon_delta
  · exact HasGateauxVariation_epsilon_delta_imp_nhds

theorem HasGateauxVariation_linear
  (hJ : flinear J s0)
  (hx : x ∈ s0) (hh : h ∈ s0) :
  HasGateauxVariation_nhds J J x h s := by
  -- Use the equivalent epsilon-delta formulation.
  rw [HasGateauxVariation_nhds_iff_epsilon_delta]
  intro ε ε_pos
  -- Any δ > 0 works.
  use 1, zero_lt_one
  intro t ht_lt ht_ne0 ht_in
  -- Simplify the numerator.
  have h_smul : (t: ℝ) • h ∈ s0 := Submodule.smul_mem s0 t hh
  have h_add := hJ.left x (t • h) hx h_smul
  have h_smul_eq := hJ.right t h hh
  calc
    ‖(J (x + t • h) - J x) / t - J h‖
      = ‖(J x + J (t • h) - J x) / t - J h‖ := by rw [h_add]
    _ = ‖(J (t • h)) / t - J h‖ := by simp
    _ = ‖(t • J h) / t - J h‖ := by rw [h_smul_eq]
    _ = ‖J h - J h‖ := by
      rw [smul_eq_mul]
      field_simp [ht_ne0]
    _ = 0 := by simp
    _ < ε := by exact ε_pos





/-
3.
Stationarity condition for functional extrema (p. 103).
Let Ω be an open set in a function space and J(x):Ω→R differentiable.
If x∈Ω is an extremum of J, then δJ(x,δx)=0 for every admissible variation δx.
Here admissible δx means x+δx∈Ω.

Stationarity in the Gâteaux formulation:
Suppose J[x] has a Gâteaux variation J'x[h] at each y∈C(s),
and attains a local extremum (minimum or maximum) at y0∈s0 ∩ C(s), where s0 is affine.
Then J'x[h]=0 along the allowed directions.


-/

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (J : E → ℝ) (J' : E → ℝ)
-- s is the direction subspace (represented by Submodule); s0 is an affine set (specified explicitly).
variable (s : Submodule ℝ E) (s₀ : Set E) (y₀ : E)
variable (k : ℕ)

-- s is a vector subspace closed under addition, negation, and real scalar multiplication.
def is_direction_subspace (s : Set E) : Prop :=
  (∀ x y, x ∈ s → y ∈ s → x + y ∈ s) ∧ (∀ x, x ∈ s → -x ∈ s) ∧ (∀ (a : ℝ) x, x ∈ s → a • x ∈ s)

/- Affine sets in a function space:
A set s is affine if the line through any two distinct points of s is contained in s.
Equivalently, ux+(1-u)y∈s for all x,y∈s and u∈ℝ. -/

-- s0 is an affine set (typically expressed by an affine-set or affine-space property in Mathlib).
/- def is_affine_set (s₀ : Set E) : Prop :=
  ∀ u v, u ∈ s₀ → v ∈ s₀ → ∀ t : ℝ, v + t • (u - v) ∈ s₀ -/

def is_affine_set (s₀ : Set E) : Prop :=
  ∀ u v, u ∈ s₀ → v ∈ s₀ → ∀ t : ℝ, (1 - t) • v + t • u ∈ s₀

/- If `J` is Gâteaux differentiable at `x₀`, its Gâteaux derivative along the zero direction is zero, for a nontrivial filter. -/
lemma GateauxDeriv_zero_of_hJ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J J' : E → ℝ) (y : E) (s : Set ℝ)
    (hJ : HasGateauxVariation_nhds J J' y 0 s)
    [hnb : NeBot (𝓝[≠] (0 : ℝ) ⊓ 𝓟 s)] : -- The filter (𝓝[≠] 0 ⊓ 𝓟 s) is nontrivial.
    J' 0 = 0 := by
  -- Unfold the definition.
  unfold HasGateauxVariation_nhds at hJ
  -- The difference quotient in the zero direction is identically zero.
  have eq0 : ∀ t : ℝ, t ≠ 0 → (J (y + t • (0 : E)) - J y) / t = 0 := by
    intro t ht
    simp
  -- On {t ≠ 0}, the difference quotient is the zero function; use fun_eq to replace the limit accordingly.
  have tend_zero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 0) :=
    tendsto_const_nhds
  -- Use funext to replace the quotient by zero.
  have h_congr : (fun t ↦ (J (y + t • (0 : E)) - J y) / t) = (fun _ ↦ 0) :=
    funext (fun t => by by_cases ht : t = 0 <;> simp [ht])
  -- Rewrite the equality using hJ.
  have hJ' : Tendsto (fun _ : ℝ => 0) (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 (J' 0)) := by
    simpa [h_congr] using hJ
  -- Uniqueness of limits.
  exact tendsto_nhds_unique hJ' tend_zero

lemma Real.neBot_nhdsWithin_ne (a : ℝ) : NeBot (𝓝[≠] a) := by
  rw [nhdsWithin_neBot]
  intro U hU
  -- Obtain an open ball inclusion from nhds_iff.
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, εpos, hball⟩
  -- Choose a + ε / 2 ∈ U, distinct from a.
  let x := a + ε / 2
  use x
  constructor
  · apply hball
    -- Directly compute |x - a| = ε / 2.
    have habs : |ε / 2| = ε / 2 := by
      apply abs_eq_self.mpr
      linarith
    calc |x - a| = |ε / 2| := by simp [x]
               _ = ε / 2   := habs
               _ < ε       := half_lt_self εpos
  · -- Prove x ≠ a.
    simp [x]
    linarith

lemma Real.neBot_nhdsWithin_ps (s : Set ℝ) (hs : s.Nonempty)  : NeBot (𝓟 s) := by
    rw [Filter.principal_neBot_iff]; exact hs

lemma convex_combo_eq (y₀ y : E) (t : ℝ) :
  (1 - t) • y₀ + t • y = y₀ + t • (y - y₀) := by
  -- Use abel and smul_add to complete the algebra.
  have hy : y = y₀ + (y - y₀) := by abel
  calc
    (1 - t) • y₀ + t • y
        = (1 - t) • y₀ + t • (y₀ + (y - y₀)) := by rw [←hy]
    _   = (1 - t) • y₀ + t • y₀ + t • (y - y₀) := by rw [smul_add, add_assoc]
    _   = ((1 - t) • y₀ + t • y₀) + t • (y - y₀) := by abel
    _   = (1 - t + t) • y₀ + t • (y - y₀) := by rw [add_smul]
    _   = 1 • y₀ + t • (y - y₀) := by simp
    _   = y₀ + t • (y - y₀) := by simp [one_smul]

lemma div_le_Lpos {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) : a / b ≤ 0 := by
  -- a / b = a * (1 / b)
  rw [div_eq_mul_one_div]
  -- 1 / b > 0 since b > 0.
  have hb_pos : 0 < 1 / b := one_div_pos.mpr hb
  -- Multiplication by a positive number preserves the inequality direction.
  exact mul_nonpos_of_nonpos_of_nonneg ha (le_of_lt hb_pos)

lemma div_ge_Lpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  -- Rewrite division as multiplication first.
  rw [div_eq_mul_one_div]
  -- 1/b > 0
  have hb_pos : 0 ≤ 1 / b := le_of_lt (one_div_pos.mpr hb)
  -- The product of nonnegative numbers is nonnegative.
  exact mul_nonneg ha hb_pos

lemma div_le_Lneg {a b : ℝ} (ha : a ≤ 0) (hb : b < 0) : 0 ≤ a / b := by
  have hb_pos : 0 < -b := neg_pos.mpr hb
  have ha_pos : 0 ≤ -a := neg_nonneg.mpr ha
  have hab_mul : (-a) /(-b) = a / b := by
   rw [neg_div_neg_eq]
  rw [←hab_mul]
  apply div_nonneg
  · -- Prove 0 ≤ -a.
    exact neg_nonneg.mpr ha
  · -- Prove 0 ≤ -b.
    exact neg_nonneg.mpr hb.le

lemma div_ge_Lneg {a b : ℝ} (ha : 0 ≤ a) (hb : b < 0) : a / b ≤ 0 := by
  rw [div_eq_mul_inv]
  have hb_inv : b⁻¹ ≤ 0 := by
   rw [←one_div, one_div_nonpos]
   exact le_of_lt hb
  exact mul_nonpos_of_nonneg_of_nonpos ha hb_inv

def Lpos : Filter ℝ := 𝓝[≠] 0 ⊓ 𝓟 { t | 0 < t }
def Lneg : Filter ℝ := 𝓝[≠] 0 ⊓ 𝓟 { t | t < 0 }

lemma Ioi_mem_Lpos : Ioi (0 : ℝ) ∈ Lpos := by
  have h1 : Set.univ ∈ 𝓝[≠] (0 : ℝ) := univ_mem
  have h2 : Ioi (0 : ℝ) ∈ 𝓟 { t | 0 < t } := by
    simp only [mem_principal]
    intro x hx
    exact hx
  refine' mem_inf_of_inter h1 h2 _
  simp only [univ_inter, Subset.refl]

lemma Iio_mem_Lneg : Iio (0 : ℝ) ∈ Lneg := by
  -- Lneg = 𝓝[≠] 0 ⊓ 𝓟 { t | t < 0 }
  -- First prove Iio 0 ∈ 𝓝[≠] 0.
  have h1 : Set.univ ∈ 𝓝[≠] (0 : ℝ) := univ_mem
  -- Prove Iio 0 ∈ principal { t | t < 0 }.
  have h2 : Iio (0 : ℝ) ∈ 𝓟 { t | t < 0 } := by
    simp only [mem_principal]
    intro x hx
    exact hx
  -- Use the membership property of the infimum filter.
  refine' mem_inf_of_inter h1 h2 _
  simp only [univ_inter, Subset.refl]

lemma Ioo_one_zero_mem_Lpos : (Ioo (0 : ℝ) 1) ∈ Lpos := by
    rw [Lpos, Filter.mem_inf_iff]
    -- Let t1 = Ioo(-1,1) ∩ {0}ᶜ and t2 = {t | 0 < t}.
    use (Ioo (-1 : ℝ) 1 ∩ ({0}ᶜ : Set ℝ))
    constructor
    · -- Prove Ioo (-1 : ℝ) 1 ∩ {0}ᶜ ∈ 𝓝[≠] (0 : ℝ).
      rw [mem_nhdsWithin]
      use Ioo (-1 : ℝ) 1
      constructor
      · apply isOpen_Ioo
      constructor
      · simp [Ioo]
      · rintro x ⟨hxIoo, hxne⟩
        simp
        exact ⟨hxIoo, hxne⟩
    use { t : ℝ | 0 < t }
    constructor
    · -- Prove t2 ∈ 𝓟 {t | 0 < t}.
      simp [mem_principal]
    · -- Finally prove (Ioo(-1,1) ∩ {0}ᶜ) ∩ {t | 0 < t} = Ioo(0,1).
      ext x
      simp [mem_Ioo, mem_setOf_eq]
      constructor
      · intro h
        constructor
        · -- First prove ((-1 < x ∧ x < 1) ∧ x ≠ 0).
         constructor
         · -- Prove (-1 < x ∧ x < 1).
          constructor
          · linarith [h.1]   -- Infer -1 < x from 0 < x.
          · exact h.2        -- Use the known inequality x < 1.
         · -- Prove x ≠ 0.
          linarith [h.1]
        · -- Retain 0 < x.
         exact h.1
      · rintro ⟨hpos, hlt1⟩
        constructor
        · exact hlt1
        · exact hpos.1.2

lemma NeBot_filter_Lpos : NeBot Lpos := by
  -- Derive a contradiction if the empty set belongs to Lpos.
  have ne_empty : ∅ ∉ Lpos := by
    intro h_mem
    -- Expand membership in the infimum filter: t ∈ 𝓝[≠] 0, s ∈ 𝓟 (Ioi 0), and the intersection is empty.
    rw [Lpos,mem_inf_iff] at h_mem
    rcases h_mem with ⟨t, ht_mem, s, hs_mem, h_empty_eq⟩
    -- Use the filter basis and ht_mem to obtain a punctured ball contained in t.
    rcases nhdsWithin_basis_ball.mem_iff.mp ht_mem with ⟨ε, hε_pos, hε_subset⟩
    -- Choose x = ε/2 and prove that x belongs to both t and s.
    set x := ε / 2 with hx_def
    have hx_pos : 0 < x := by linarith
    have hx_lt_ε : x < ε := by linarith
    have hx_ne_zero : x ≠ 0 := by linarith
    -- x belongs to ball 0 ε.
    have hx_ball : x ∈ ball (0 : ℝ) ε := by
     rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
     exact hx_lt_ε
    -- Since ball 0 ε \ {0} ⊆ t, we have x ∈ t.
    have hx_t : x ∈ t := hε_subset ⟨hx_ball, hx_ne_zero⟩
    -- From the principal filter, mem_principal gives Ioi 0 ⊆ s.
    rw [mem_principal] at hs_mem
    have hx_s : x ∈ s := hs_mem hx_pos
    -- Hence x ∈ t ∩ s, contradicting t ∩ s = ∅.
    have hx_ts : x ∈ t ∩ s := ⟨hx_t, hx_s⟩
    rw [← h_empty_eq] at hx_ts
    contradiction
  -- Exclusion of the empty set implies that the filter is nontrivial.
  refine ⟨by
    intro h_bot
    have : ∅ ∈ Lpos := by rw [h_bot]; exact Filter.mem_bot
    contradiction⟩

lemma NeBot_filter_Lneg : NeBot Lneg := by
  -- First show that the empty set does not belong to Lneg.
  have ne_empty : ∅ ∉ Lneg := by
    intro h_mem
    -- Expand membership in the infimum filter: t ∈ 𝓝[≠] 0, s ∈ 𝓟 {t | t < 0}, and the intersection is empty.
    rw [Lneg, mem_inf_iff] at h_mem
    rcases h_mem with ⟨t, ht_mem, s, hs_mem, h_empty_eq⟩
    -- Use the filter basis and ht_mem to obtain a punctured ball contained in t.
    rcases nhdsWithin_basis_ball.mem_iff.mp ht_mem with ⟨ε, hε_pos, hε_subset⟩
    -- Choose x = -ε/2 and show that it belongs to both t and s.
    set x := -ε / 2 with hx_def
    have hx_neg : x < 0 := by linarith
    have hx_gt_neg_ε : x > -ε := by linarith
    have hx_ne_zero : x ≠ 0 := by linarith
    -- x belongs to ball 0 ε.
    have hx_ball : x ∈ ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx_neg]
      have h_neg : -x < ε := by linarith [hx_gt_neg_ε]
      exact h_neg
    -- Since ball 0 ε \ {0} ⊆ t, we have x ∈ t.
    have hx_t : x ∈ t := hε_subset ⟨hx_ball, hx_ne_zero⟩
    -- By mem_principal, the principal filter gives {t | t < 0} ⊆ s.
    rw [mem_principal] at hs_mem
    have hx_s : x ∈ s := hs_mem hx_neg
    -- Hence x ∈ t ∩ s, contradicting t ∩ s = ∅.
    have hx_ts : x ∈ t ∩ s := ⟨hx_t, hx_s⟩
    rw [← h_empty_eq] at hx_ts
    contradiction
  -- Exclusion of the empty set implies that the filter is nontrivial.
  refine ⟨by
    intro h_bot
    have : ∅ ∈ Lneg := by rw [h_bot]; exact Filter.mem_bot
    exact ne_empty this⟩

lemma tendsto_le_lim_of_eventually_le
  {L : Filter ℝ} {g : ℝ → ℝ} {a : ℝ}
  (hL : NeBot L) (hg : Tendsto g L (𝓝 a)) (he : ∀ᶠ t in L, g t ≤ 0) :
  a ≤ 0 := by
  -- Argue by contradiction, assuming a > 0.
  by_contra! h
  have h_pos : 0 < a := h
  -- Construct an open interval containing a as a neighborhood of a.
  have nhds_mem: Ioo (a / 2) (3 * a / 2) ∈ 𝓝 a := by
    refine Ioo_mem_nhds (by linarith) (by linarith)
  -- Since g tends to a, eventually g t lies in this neighborhood.
  have H : ∀ᶠ t in L, g t ∈ Ioo (a / 2) (3 * a / 2) :=
    hg.eventually nhds_mem
  -- In particular, eventually g t > a/2 > 0.
  have H' : ∀ᶠ t in L, a / 2 < g t :=
    H.mono fun x hx => hx.left
  -- But g t ≤ 0 also holds, a contradiction.
  have contradiction : ∀ᶠ t in L, False := by
    filter_upwards [he, H'] with t ht hpos_t
    linarith [ht, hpos_t]
  -- The filter L is nontrivial, so false cannot hold eventually.
  have h_empty : ∅ ∈ L := by
    rw [Filter.eventually_iff] at contradiction
    exact contradiction
  rw [Filter.empty_mem_iff_bot] at h_empty
  exact hL.1 h_empty

lemma tendsto_ge_lim_of_eventually_ge
  {L : Filter ℝ} {g : ℝ → ℝ} {a : ℝ}
  (hL : NeBot L) (hg : Tendsto g L (𝓝 a)) (he : ∀ᶠ t in L, 0 ≤ g t) :
  0 ≤ a := by
  -- Use proof by contradiction.
  by_contra! h
  have h_neg : a < 0 := h
  -- Construct an open interval containing a as a neighborhood of a.
  have nhds_mem : Ioo (3 * a / 2) (a / 2) ∈ 𝓝 a := by
    -- Since a < 0, its left endpoint is less than its right endpoint.
    refine Ioo_mem_nhds (by linarith) (by linarith)
  -- Since g tends to a, eventually g t lies in this neighborhood.
  have H : ∀ᶠ t in L, g t ∈ Ioo (3 * a / 2) (a / 2) :=
    hg.eventually nhds_mem
  -- In particular, eventually g t < a/2 < 0.
  have H' : ∀ᶠ t in L, g t < a/2 :=
    H.mono (fun x hx => hx.right)
  -- But g t ≥ 0 also holds, a contradiction.
  have contradiction : ∀ᶠ t in L, False := by
    filter_upwards [he, H'] with t ht hneg_t
    linarith [ht, hneg_t]
  -- A nontrivial filter cannot satisfy false eventually.
  have h_empty : ∅ ∈ L := by
    rw [Filter.eventually_iff] at contradiction
    exact contradiction
  rw [Filter.empty_mem_iff_bot] at h_empty
  exact hL.1 h_empty

theorem Gateaux_extremum_component_zero
  [FiniteDimensional ℝ E]
  (h_affine : is_affine_set s₀)
  (y₀ : E)
  (hy₀ : y₀ ∈ s₀ ∩ (s : Set E))
  (h_diff : ∀ (h : E), h ∈ s → HasGateauxVariation_nhds J J' y₀ h {t:ℝ | y₀ + t • h ∈ s₀})
  (h_ext : ((∀ y ∈ s₀ ∩ (s : Set E), J y ≤ J y₀) ∨
           (∀ y ∈ s₀ ∩ (s : Set E), J y₀ ≤ J y))) :
  ∀ y ∈ s₀ ∩ (s : Set E), J' (y - y₀) = 0 := by
  intro y hy
  -- let hvec := y - y₀
  set hvec : E := y - y₀ with hvec_def
  by_cases hzero : hvec = 0
  ·
    -- hvec = 0
    have hJ0 := h_diff (0 : E) (Submodule.zero_mem s)
    -- The set equals univ.
    have set_univ : {t : ℝ | y₀ + t • (0 : E) ∈ s₀} = Set.univ := by
     ext t; simp [hy₀.1]
    -- The filter is nontrivial.
    haveI : NeBot (𝓝[≠] (0 : ℝ) ⊓ 𝓟 {t : ℝ | y₀ + t • (0 : E) ∈ s₀}) := by
     rw [set_univ]; simp
     infer_instance
    rw [hzero]
    exact GateauxDeriv_zero_of_hJ J J' y₀ {t | y₀ + t • (0 : E) ∈ s₀} hJ0
  · -- Case hvec ≠ 0.
    -- First show hvec ∈ s (the direction lies in the submodule).
    have hvec_in_s : hvec ∈ (s : Set E) := by
      -- Since hy : y ∈ s₀ ∩ s, we have hy.2 : y ∈ s and hy₀.2 : y₀ ∈ s.
      have y_in_s : y ∈ s := hy.2
      have y0_in_s : y₀ ∈ s := hy₀.2
      -- Submodules are closed under subtraction.
      exact Submodule.sub_mem s y_in_s y0_in_s
    -- Use the affine-set property to rewrite y₀ + t • hvec as (1 - t) • y₀ + t • y.
    have eq_line : ∀ t : ℝ, y₀ + t • hvec = (1 - t) • y₀ + t • y := fun t =>
      calc
        y₀ + t • hvec = y₀ + t • (y - y₀) := by simp [hvec_def]
        _ = (1 - t) • y₀ + t • y := by rw[convex_combo_eq]
    -- Affineness ensures that the entire line lies in s₀.
    have line_mem_s₀ : ∀ t : ℝ, y₀ + t • hvec ∈ s₀ := fun t =>
     -- First rewrite y₀ + t • hvec as an affine combination.
     --let φ_t := (1 - t) • y₀ + t • y
     have h_eq : y₀ + t • hvec = (1 - t) • y₀ + t • y := by
      rw [hvec_def]
      rw [←convex_combo_eq]
      -- Rewrite using the equality and apply the affine-set property.
     h_eq ▸ h_affine y y₀ hy.1 hy₀.1 t
    -- By affineness, y₀ + t • hvec lies in s₀ for every t.
    have set_univ_line : { t : ℝ | y₀ + t • hvec ∈ s₀ } = Set.univ := by
     ext t
     simp
     -- Apply affineness: (1 - t) • y₀ + t • y ∈ s₀.
     have hsum : (1 - t) + t = 1 := by ring
      -- Use h_affine, the affine-set hypothesis for s₀, to show closure under affine combinations.
     rw [eq_line]
     exact h_affine y y₀ hy.1 hy₀.1 t
    -- The principal filter on univ is top, so the filter reduces to 𝓝[≠]0.
    have eqF : (𝓝[≠] (0 : ℝ) ⊓ 𝓟 { t : ℝ | y₀ + t • hvec ∈ s₀ }) = 𝓝[≠] (0 : ℝ) := by
    -- Replace the set by univ and use principal_univ and inf_top_eq.
     rw [set_univ_line, Filter.principal_univ, inf_top_eq]
    -- From h_diff along hvec, the difference quotient tends to J' hvec along 𝓝[≠]0.
    have hGateaux := h_diff hvec (by simpa using hvec_in_s)
    let f := fun t => (J (y₀ + t • hvec) - J y₀) / t
    -- Convert eqF into a ≤ relation for mono_left.
    have leF : 𝓝[≠] (0 : ℝ) ≤ (𝓝[≠] (0 : ℝ) ⊓ 𝓟 { t : ℝ | y₀ + t • hvec ∈ s₀ }) :=
     le_of_eq (Eq.symm eqF)
    -- Use mono_left to replace the source filter of Tendsto by 𝓝[≠]0, eliminating the principal-filter term.
    have tend_f : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 (J' hvec)) :=
     hGateaux.mono_left leF
     -- Extremum inequality: y₀ + t•hvec ∈ s₀∩s for all t, so φ(t) ≤ φ(0) or the reverse.
    have φ_sign : (∀ (t: ℝ), J (y₀ + t • hvec) ≤ J y₀) ∨ (∀ (t: ℝ), J y₀ ≤ J (y₀ + t • hvec)) := by
      cases h_ext with
      | inl h_left =>
        left; intro t
        -- Prove y₀ + t • hvec ∈ s₀ ∩ s, using submodule closure for s.
        have mem_s₀ : y₀ + t • hvec ∈ s₀ := by
         -- Convert set membership to the predicate of the set comprehension.
         change t ∈ {t | y₀ + t • hvec ∈ s₀}
         -- Use set_univ_line.
         rw [set_univ_line]
         exact mem_univ t
        have mem_s : y₀ + t • hvec ∈ (s : Set E) := by
          have : t • hvec ∈ (s : Set E) := Submodule.smul_mem s t (by simpa using hvec_in_s)
          exact Submodule.add_mem s hy₀.2 this
        exact h_left (y₀ + t • hvec) ⟨mem_s₀, mem_s⟩
      | inr h_right =>
        right; intro t
        have mem_s₀ : y₀ + t • hvec ∈ s₀ := by
         change t ∈ {t | y₀ + t • hvec ∈ s₀}
         -- Use set_univ_line.
         rw [set_univ_line]
         exact mem_univ t
        have mem_s : y₀ + t • hvec ∈ (s : Set E) := by
          have : t • hvec ∈ (s : Set E) := Submodule.smul_mem s t (by simpa using hvec_in_s)
          exact Submodule.add_mem s hy₀.2 this
        exact h_right (y₀ + t • hvec) ⟨mem_s₀, mem_s⟩

    -- Right- and left-sided filters.
    let Lpos := 𝓝[≠] (0 : ℝ) ⊓ 𝓟 { t | 0 < t }
    let Lneg := 𝓝[≠] (0 : ℝ) ⊓ 𝓟 { t | t < 0 }

    -- f converges to the same limit along Lpos and Lneg, since both are finer.
    have tend_pos : Tendsto f Lpos (𝓝 (J' hvec)) := by
      apply tend_f.mono_left; exact inf_le_left
    have tend_neg : Tendsto f Lneg (𝓝 (J' hvec)) := by
      apply tend_f.mono_left; exact inf_le_left

    -- Use φ_sign to turn eventual inequalities into inequalities for f.
    -- If φ(t) ≤ φ(0) for all t, then f(t) ≤ 0 for t>0 and f(t) ≥ 0 for t<0; similarly for the reverse inequality.
    have f_Lpos_ge_or_le : (∀ᶠ t in Lpos, 0 ≤ f t) ∨ (∀ᶠ t in Lpos, f t ≤ 0) := by
     cases φ_sign with
     | inl hφ =>
      -- φ(t) ≤ φ(0) ∀ t
      right
      -- For t > 0 in Lpos, f t ≤ 0.
      -- Show Ioi 0 belongs to 𝓝[≠]0 ⊓ principal {t | 0 < t}.
      have pos_set_mem : (Ioi (0 : ℝ)) ∈ Lpos := Ioi_mem_Lpos
      apply Filter.eventually_of_mem pos_set_mem
      intro t htpos
      have tpos : 0 < t := htpos   -- Alternatively, use htpos : t ∈ Ioi 0 directly.
      have num_nonpos := sub_nonpos_of_le (hφ t)
      exact div_le_Lpos num_nonpos tpos
     | inr hφ =>
       -- Case 2: ∀ t, J(y₀) ≤ J(y₀+t•hvec).
       left
       have pos_set_mem : (Ioi (0 : ℝ)) ∈ Lpos := Ioi_mem_Lpos
       apply Filter.eventually_of_mem pos_set_mem
       intro t htpos
       have tpos : 0 < t := htpos   -- Alternatively, use htpos : t ∈ Ioi 0 directly.
       have num_nonneg := sub_nonneg_of_le (hφ t)
       exact div_ge_Lpos num_nonneg tpos

    have f_Lneg_ge_or_le : (∀ᶠ t in Lneg, 0 ≤ f t) ∨ (∀ᶠ t in Lneg, f t ≤ 0) := by
     cases φ_sign with
     | inl hφ =>
       -- Case 1: ∀ t, J(y₀ + t • hvec) ≤ J(y₀). For t < 0 in Lneg the numerator is ≤ 0; division by t gives f t ≥ 0.
       left
       have neg_set_mem : (Iio (0 : ℝ)) ∈ Lneg := Iio_mem_Lneg
       apply Filter.eventually_of_mem neg_set_mem
       intro t htneg
       -- htneg : t ∈ Iio 0  → t < 0
       have t_neg : t < 0 := htneg
       have num_nonpos := sub_nonpos_of_le (hφ t)
       -- Division by a negative number reverses the inequality.
       exact div_le_Lneg num_nonpos t_neg
     | inr hφ =>
       -- Case 2: ∀ t, J(y₀) ≤ J(y₀ + t•hvec). For t < 0 in Lneg the numerator is ≥ 0; division by t gives f t ≤ 0.
       right
       have neg_set_mem : (Iio 0) ∈ Lneg := Iio_mem_Lneg
       apply Filter.eventually_of_mem neg_set_mem
       intro t htneg
       have t_neg : t < 0 := htneg
       have num_nonneg := sub_nonneg_of_le (hφ t)
       -- Division by a negative number reverses the inequality.
       exact div_ge_Lneg num_nonneg t_neg

    have Lpos_nebot : NeBot Lpos := by exact NeBot_filter_Lpos
    have Lneg_nebot : NeBot Lneg := by exact NeBot_filter_Lneg

    cases h_ext with
    | inl h_max =>
      let f_Lpos := Filter.eventually_of_mem Ioi_mem_Lpos (fun t ht =>
       div_le_Lpos
        (sub_nonpos_of_le
         (h_max (y₀ + t • hvec)
           ⟨line_mem_s₀ t, Submodule.add_mem s hy₀.2 (Submodule.smul_mem s t hvec_in_s)⟩)) ht)
      let f_Lneg := Filter.eventually_of_mem Iio_mem_Lneg (fun t ht =>
       div_le_Lneg
        (sub_nonpos_of_le
         (h_max (y₀ + t • hvec)
           ⟨line_mem_s₀ t, Submodule.add_mem s hy₀.2 (Submodule.smul_mem s t hvec_in_s)⟩)) ht)
      have ge_from_neg := tendsto_ge_lim_of_eventually_ge Lneg_nebot tend_neg f_Lneg
      have le_from_pos := tendsto_le_lim_of_eventually_le Lpos_nebot tend_pos f_Lpos
      exact le_antisymm le_from_pos ge_from_neg

    | inr h_min =>
      let f_Lpos := Filter.eventually_of_mem Ioi_mem_Lpos (fun t ht =>
       div_ge_Lpos
        (sub_nonneg_of_le
         (h_min (y₀ + t • hvec)
           ⟨line_mem_s₀ t, Submodule.add_mem s hy₀.2 (Submodule.smul_mem s t hvec_in_s)⟩)) ht)
      let f_Lneg := Filter.eventually_of_mem Iio_mem_Lneg (fun t ht =>
       div_ge_Lneg
        (sub_nonneg_of_le
         (h_min (y₀ + t • hvec)
           ⟨line_mem_s₀ t, Submodule.add_mem s hy₀.2 (Submodule.smul_mem s t hvec_in_s)⟩)) ht)
      have le_from_neg := tendsto_le_lim_of_eventually_le Lneg_nebot tend_neg f_Lneg
      have ge_from_pos := tendsto_ge_lim_of_eventually_ge Lpos_nebot tend_pos f_Lpos
      exact le_antisymm le_from_neg ge_from_pos
