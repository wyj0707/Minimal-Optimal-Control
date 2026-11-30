import OptimalControl.ThreePasteFin
import OptimalControl.Functional

namespace FnSampleVariationProblem

open ThreePasteFin Funcational

variable {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
variable {ι : Type*} {s : Finset ι} {m n p : ℕ}
variable (x : ι → Fin (m + n + p) → α)


variable {R : Type*} [Semiring R]
variable {α : Type*} [AddCommMonoid α] [Module R α]
variable {q m n p : ℕ}

variable (f : (Fin q → α) → (Fin m → α))
variable (g : (Fin q → α) → (Fin n → α))
variable (h : (Fin q → α) → (Fin p → α))


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {E F: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (J : E → ℝ) (J' : E → ℝ) (x h : E) (s : Set ℝ) (s0 : Submodule ℝ E)


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (J : E → ℝ) (J' : E → ℝ)
variable (s : Submodule ℝ E) (s₀ : Set E) (y₀ : E)
variable (k : ℕ)

/-
1. Simplest variational problem (p. 10).
Find a continuously differentiable function x(t):[t0,tf]→Rn
satisfying x(t0)=x0 and reaching the prescribed terminal state x(tf)=xf at the fixed terminal time tf,
while minimizing the performance index J(x)=∫ t in [t0,tf], g(x(t),ẋ(t),t) dt.
Here g is real-valued and twice continuously differentiable; J is a functional from continuously differentiable trajectories [t0,tf]→Rn to R.

-/

/-
Euler–Lagrange equations for the simplest variational problem (p. 107).
The state x(t):[t0,tf]→Rn is continuously differentiable, with initial state x(t0)=x0 at the prescribed initial time t0
and terminal state x(tf)=xf at the prescribed terminal time tf. The real-valued g is twice continuously differentiable.
A necessary condition for x to minimize J(x)=∫ t in [t0,tf], g(x(t),ẋ(t),t) dt
is that the following holds for every t∈[t0,tf].
∂g/∂x ​(x,x˙,t)−d/dt ​(∂g/∂x˙​(x,x˙,t))=0.


-/


open Set MeasureTheory Real Topology ContinuousLinearMap LinearMap ContinuousEval Function Metric
open scoped Interval Filter
noncomputable section

variable {t0 tf : ℝ} (h : t0 ≤ tf)
variable {n : ℕ}
variable {t : ℝ}
variable (x : ℝ → Fin n → ℝ)

noncomputable def xdxt (x : ℝ → Fin n → ℝ) : ℝ → Fin (n + n + 1) → ℝ :=
  Three_fpasteFin x (deriv x) (fun t _ => t)

-- Construct the triple (x+εh, ẋ+εḣ,t): x is the original path, h the variation direction, and ε the perturbation magnitude.
noncomputable def xdxt_at_h (x h: ℝ → Fin n → ℝ) (ε: ℝ) : ℝ → Fin (n + n + 1) → ℝ :=
  Three_fpasteFin (fun t => x t + ε • (h t)) (fun t => deriv x t + ε • (deriv h t)) (fun t _ => t)

noncomputable def F_fun (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (ε t : ℝ): ℝ :=
  g (xdxt_at_h x h ε t)

-- Fréchet derivative of F_fun with respect to ε (directional derivative), in direction (h(t), ḣ(t), 0).
noncomputable def F'_fun (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h: ℝ → Fin n → ℝ) (ε t : ℝ) : ℝ :=
  (fderiv ℝ g (xdxt_at_h x h ε t)) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t)

-- ---------------- Start of one-dimensional variational analysis ----------------

theorem F1_three_fpasteFin_xdxt_at_h_continuous (x h : ℝ → Fin 1 → ℝ) (ε : ℝ)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous fun t => deriv x t)
  (hdot_cont : Continuous fun t => deriv h t) :
    Continuous (@Three_fpasteFin ℝ ℝ 1 1 1 (fun t => x t + ε • h t) (fun t => deriv x t + ε • deriv h t) (fun t _ => t)) := by
  refine continuous_pi fun i => ?_
  unfold Three_fpasteFin funmap_Three
  unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
  split_ifs with h1 h2
  · -- Case 1: h1 and h2 both hold (i < 1).
    exact continuous_apply (⟨i.val, h2⟩ : Fin 1) |>.comp
      (Continuous.add x_cont
        ((continuous_const : Continuous (fun _ : ℝ => ε)).smul h_cont))
  · -- Case 2: h1 holds but h2 does not (1 ≤ i < 2).
    have h_bound : i.val - 1 < 1 := by
      have : i.val < 2 := h1
      have : 1 ≤ i.val := Nat.le_of_not_lt h2
      omega
    exact continuous_apply (⟨i.val - 1, h_bound⟩ : Fin 1) |>.comp
      (Continuous.add xdot_cont
        ((continuous_const : Continuous (fun _ : ℝ => ε)).smul hdot_cont))
  · -- Case 3: h1 does not hold (i ≥ 2).
    have h_bound : i.val - (1 + 1) < 1 := by
      have : i.val < 3 := i.2
      have : 1 + 1 ≤ i.val := Nat.le_of_not_lt h1
      omega
    exact continuous_id

theorem F1_three_fpasteFin_h_continuous (h : ℝ → Fin 1 → ℝ)
  (h_cont : Continuous h)
  (hdot_cont : Continuous fun t => deriv h t):
   Continuous (@Three_fpasteFin ℝ ℝ 1 1 1 h (deriv h) (fun _ _ => 0)) := by
    refine continuous_pi fun i => ?_
    unfold Three_fpasteFin funmap_Three
    unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
    split_ifs with h1 h2
    · -- Case 1: i < 1.
      exact continuous_apply (⟨i.val, h2⟩ : Fin 1) |>.comp h_cont
    · -- Case 2: 1 ≤ i < 2.
      have h_bound : i.val - 1 < 1 := by
        have : i.val < 2 := h1
        have : 1 ≤ i.val := Nat.le_of_not_lt h2
        omega
      exact continuous_apply (⟨i.val - 1, h_bound⟩ : Fin 1) |>.comp hdot_cont
    · -- Case 3: i ≥ 2.
      have h_bound : i.val - (1 + 1) < 1 := by
        have : i.val < 3 := i.2
        have : 1 + 1 ≤ i.val := Nat.le_of_not_lt h1
        omega
      exact continuous_const

/-- For ε near 0, t ↦ F_fun ε t is strongly measurable on the interval. -/
lemma F1_fun_aestronglyMeasurable_near_zero
 (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
 (x_cont : Continuous x) (h_cont : Continuous h)
 (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
 (g_cont : Continuous g):
  ∀ᶠ (ε : ℝ) in 𝓝 (0 : ℝ),
    AEStronglyMeasurable (fun t => F_fun g x h ε t) (volume.restrict (Icc t0 tf)) := by
  apply Filter.Eventually.of_forall
  intro ε
  unfold F_fun xdxt_at_h
  have h_xdxt_cont : Continuous (xdxt_at_h x h ε) := by
    unfold xdxt_at_h
    exact F1_three_fpasteFin_xdxt_at_h_continuous x h ε x_cont h_cont xdot_cont hdot_cont
  -- F_fun g x h ε is continuous as a composition of g and xdxt_at_h x h ε.
  have h_F_cont : Continuous (fun t => g (xdxt_at_h x h ε t)) :=
    Continuous.comp g_cont h_xdxt_cont
  -- A continuous function is strongly measurable on a measurable set.
  have h_F_strongly_measurable :
      StronglyMeasurable (fun t => g (xdxt_at_h x h ε t)) :=
    h_F_cont.stronglyMeasurable
  -- Strong measurability implies almost-everywhere strong measurability for any measure.
  have h_F_aestrongly_measurable :
      AEStronglyMeasurable (fun t => g (xdxt_at_h x h ε t)) (volume.restrict (Icc t0 tf)) :=
    h_F_strongly_measurable.aestronglyMeasurable
  simp_rw [xdxt_at_h] at h_F_aestrongly_measurable
  exact h_F_aestrongly_measurable

-- Use an explicit type annotation.
lemma norm_apply_sub_le_for_Fn (g f : E →L[ℝ] ℝ) (y : E) :
    ‖(g - f) y‖ ≤ ‖g - f‖ * ‖y‖ := by
  -- Specify the type of subtraction explicitly.
  have : (g - f : E →L[ℝ] ℝ) = g - f := rfl
  rw [this]
  exact ContinuousLinearMap.le_opNorm (g - f) y

lemma f_eval_cont (f : E →L[ℝ] ℝ) (x : E):
    ContinuousAt (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) (f, x) := by
  rw [ContinuousAt]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hU'⟩ := hU
  -- Since f is continuous at x, there exists δ₁ > 0.
  have h1 : ∃ δ₁ > 0, ∀ y, dist y x < δ₁ → dist (f y) (f x) < ε/2 := by
    -- As a continuous linear map, f is continuous at x.
    have f_cont_at : ContinuousAt f x := f.continuous.continuousAt
    rw [Metric.continuousAt_iff] at f_cont_at
    exact f_cont_at (ε/2) (by linarith [hε])

  obtain ⟨δ₁, hδ₁_pos, h1⟩ := h1
  -- Choose δ₂ = ε / (2 * max 1 (‖x‖ + δ₁)).
  let M := max 1 (‖x‖ + δ₁)
  let δ₂ := ε / (2 * M)
  have h_pos : 0 < M := by
   refine lt_max_iff.mpr (Or.inl (by norm_num))
  have h2_pos: 0 < 2 * M := by nlinarith
  have hδ₂_pos : 0 < δ₂ := div_pos hε (by nlinarith)

  have h2 : ∀ g : E →L[ℝ] ℝ, dist g f < δ₂ → ∀ y, dist y x < δ₁ → dist (g y) (f y) < ε/2 := by
    intros g hg y hy
    have h_dist_norm : dist (g y) (f y) = ‖(g - f) y‖ := by
     rw [dist_eq_norm]
     -- g y - f y = (g - f) y
     congr
    rw[h_dist_norm]
    -- Use the operator norm bound.
    have h_norm_mul : ‖(g - f) y‖ ≤ ‖g - f‖ * ‖y‖ := norm_apply_sub_le_for_Fn g f y
    -- Obtain a norm inequality from the distance.
    have hg_dist : ‖g - f‖ < δ₂ := by
      simpa [dist_eq_norm] using hg
    have hy_norm : ‖y‖ ≤ ‖x‖ + δ₁ := by
      have : dist y x < δ₁ := hy
      rw [dist_eq_norm] at this
      nlinarith [norm_sub_norm_le y x]
    have hy_norm': ‖y‖ ≤ M := by
      exact le_trans hy_norm (le_max_right _ _)
    by_cases h : ‖y‖ = 0
    ·
      have : ‖(g - f) y‖ = 0 := by
        rw [h] at h_norm_mul
        have : 0 ≤ ‖(g - f) y‖ := norm_nonneg _
        nlinarith
      rw [this]
      linarith [hε]
    ·
      have : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h)
      calc
        ‖(g - f) y‖ ≤ ‖g - f‖ * ‖y‖ := h_norm_mul
        _ < δ₂ * ‖y‖ := by nlinarith
        _ ≤ δ₂ * M := by
          have : 0 ≤ δ₂ := by linarith
          nlinarith
        _ = (ε / (2 * M)) * M := rfl
        _ = ε * (1 / (2 * M)) * M := by ring
        _ = ε * (M / (2 * M)) := by ring
        _ = ε * (1/2) := by
          have : M / (2 * M) = 1/2 := by
            field_simp [show M ≠ 0 from by linarith]
          rw [this]
        _ = ε / 2 := by ring

  -- Choose δ = min δ₁ δ₂.
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Construct an open ball containing (f, x).
  have h_ball : Metric.ball (f, x) δ ∈ 𝓝 (f, x) := Metric.ball_mem_nhds _ hδ_pos
  -- Show that the image of the open ball is contained in U.
  have h_subset : Metric.ball (f, x) δ ⊆ (fun p : (E →L[ℝ] ℝ) × E ↦ p.1 p.2) ⁻¹' U := by
    intro p hp
    rcases p with ⟨g, y⟩
    simp only [Set.mem_preimage]
    rw [Metric.mem_ball, Prod.dist_eq] at hp
    obtain ⟨hg, hy⟩ := max_lt_iff.mp hp
    have hg' : dist g f < δ₂ := by linarith [min_le_right δ₁ δ₂]
    have hy' : dist y x < δ₁ := by linarith [min_le_left δ₁ δ₂]
    have h3 : dist (g y) (f y) < ε/2 := h2 g hg' y hy'
    have h4 : dist (f y) (f x) < ε/2 := h1 y hy'
    -- Use the triangle inequality.
    have : dist (g y) (f x) ≤ dist (g y) (f y) + dist (f y) (f x) := dist_triangle (g y) (f y) (f x)
    have : dist (g y) (f x) < ε := by linarith
    -- Show that g y belongs to U.
    exact hU' (Metric.mem_ball.mpr this)
  have h_preimage : (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) ⁻¹' U ∈ 𝓝 (f, x) :=
  Filter.mem_of_superset h_ball h_subset
  exact Filter.mem_map.mpr h_preimage

/-- Strong measurability of F'_fun. -/
lemma F1_F'_fun_0_aestronglyMeasurable_at0
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_fderiv_cont : Continuous (fderiv ℝ g)):
    AEStronglyMeasurable (fun (t : ℝ) => F'_fun g x h 0 t) (volume.restrict (Icc t0 tf)) := by
  unfold F'_fun
  have h_xdxt_cont : Continuous (xdxt_at_h x h 0) := by
    unfold xdxt_at_h
    exact F1_three_fpasteFin_xdxt_at_h_continuous x h 0 x_cont h_cont xdot_cont hdot_cont
  have h_fderiv_cont : Continuous (fun t => fderiv ℝ g (xdxt_at_h x h 0 t)) :=
    Continuous.comp g_fderiv_cont h_xdxt_cont
  have h_three_fpaste_cont : Continuous (@Three_fpasteFin ℝ ℝ 1 1 1 h (deriv h) (fun _ _ => 0)) := by
    exact F1_three_fpasteFin_h_continuous h h_cont hdot_cont
  have h_F'_cont : Continuous (fun t => (fderiv ℝ g (xdxt_at_h x h 0 t), Three_fpasteFin h (deriv h) (fun _ _ => 0) t)) :=
    Continuous.prodMk h_fderiv_cont h_three_fpaste_cont
  -- Prove continuity of the evaluation map.
  have eval_cont : Continuous fun (p : ((Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ) × (Fin (1 + 1 + 1) → ℝ)) => p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    intro ⟨f, x⟩
    -- Use continuity of continuous linear maps.
    have h3 : ContinuousAt f x := f.continuous.continuousAt
    -- Use properties of the product topology.
    have h1 : ContinuousAt (fun (p : ((Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ) × (Fin (1 + 1 + 1) → ℝ)) => p.1) ⟨f, x⟩ := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun (p : ((Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ) × (Fin (1 + 1 + 1) → ℝ)) => p.2) ⟨f, x⟩ := continuous_snd.continuousAt
    -- Compose continuous functions.
    have h_comp: ContinuousAt (fun (p : ((Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ) × (Fin (1 + 1 + 1) → ℝ)) => (p.1, p.2)) (f, x) :=
      ContinuousAt.prodMk (continuous_fst.continuousAt) (continuous_snd.continuousAt)
    -- Specify types explicitly to avoid inference issues.
    have eval_comp: ContinuousAt (fun (p : ((Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ) × (Fin (1 + 1 + 1) → ℝ)) => p.1 p.2) (f, x) := f_eval_cont f x
    exact eval_comp
  -- F'_fun is continuous.
  have h_F'_fun_cont : Continuous (fun t => F'_fun g x h 0 t) := by
    exact eval_cont.comp h_F'_cont
  -- A continuous function is strongly measurable on any measurable set.
  have h_F'_fun_stronglyMeasurable : StronglyMeasurable (fun t => F'_fun g x h 0 t) :=
    h_F'_fun_cont.stronglyMeasurable
  -- Strong measurability implies almost-everywhere strong measurability for any measure.
  exact h_F'_fun_stronglyMeasurable.aestronglyMeasurable

lemma F1_has_deriv_at_xdxt_at_h_general (x h : ℝ → Fin 1 → ℝ) (ε' t : ℝ) :
    HasDerivAt (fun ε => xdxt_at_h x h ε t) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) ε' := by
  unfold xdxt_at_h
  unfold Three_fpasteFin funmap_Three
  refine hasDerivAt_pi.mpr fun i => ?_
  unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
  -- Use split_ifs to handle all branches.
  split_ifs with h1 h2
  · -- Case 1: h1 and h2 both hold (i < 1).
    have : HasDerivAt (fun (ε:ℝ) => (x t + ε • h t) ⟨i.val, h2⟩)
                      (h t ⟨i.val, h2⟩) (ε':ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h_linear : HasDerivAt (fun ε : ℝ => ε * h t ⟨i.val, h2⟩) (h t ⟨i.val, h2⟩) ε' := by
        simpa using (hasDerivAt_id (ε' : ℝ)).mul_const (h t ⟨i.val, h2⟩)
      simpa only using h_linear.const_add (x t ⟨i.val, h2⟩)
    exact this
  · -- Case 2: h1 holds but h2 does not (1 ≤ i < 2).
    -- Establish the index bound.
    have h_bound : i.val - 1 < 1 := by
      have : i.val < 2 := h1
      have : 1 ≤ i.val := Nat.le_of_not_lt h2
      omega
    -- Derivative of a linear combination: deriv x t + ε • deriv h t.
    have : HasDerivAt (fun (ε:ℝ) => (deriv x t + ε • deriv h t) ⟨i.val - 1, h_bound⟩)
                      (deriv h t ⟨i.val - 1, h_bound⟩) ε' := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h_linear : HasDerivAt (fun ε : ℝ => ε * deriv h t ⟨i.val - 1, h_bound⟩)
                                (deriv h t ⟨i.val - 1, h_bound⟩) ε' := by
        simpa using (hasDerivAt_id (ε' : ℝ)).mul_const (deriv h t ⟨i.val - 1, h_bound⟩)
      simpa only using h_linear.const_add (deriv x t ⟨i.val - 1, h_bound⟩)
    exact this
  · -- Case 3: h1 does not hold (i ≥ 2).
    -- Establish the index bound.
    have h_bound : i.val - (1 + 1) < 1 := by
      have : i.val < 3 := i.2
      have : 1 + 1 ≤ i.val := Nat.le_of_not_lt h1
      omega
    -- The derivative of a constant is zero.
    exact hasDerivAt_const ε' t

theorem F1_F_fun_has_deriv_at_zero
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
  (g_diff : ∀ z, DifferentiableAt ℝ g z) :
  ∀ t ∈ Icc t0 tf, HasDerivAt (fun ε => F_fun g x h ε t) (F'_fun g x h 0 t) 0 := by
  intro t ht
  unfold F_fun F'_fun
  -- Define an auxiliary function.
  let φ : ℝ → Fin (1 + 1 + 1) → ℝ := fun ε => xdxt_at_h x h ε t
  -- Prove differentiability of φ at 0.
  have hφ : HasDerivAt φ (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) 0 :=
    F1_has_deriv_at_xdxt_at_h_general x h 0 t
  -- g is differentiable at φ(0) by g_diff.
  have hg : DifferentiableAt ℝ g (φ 0) := g_diff (φ 0)
  -- Apply the chain rule.
  have chain_rule : HasDerivAt (g ∘ φ) (fderiv ℝ g (φ 0) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hg.hasFDerivAt hφ
  -- Verify that the result matches the goal.
  simp only [Function.comp_def] at chain_rule ⊢
  exact chain_rule

-- Prove that for almost every t ∈ [t0, tf] and every ε ∈ B(0,1),
-- u ↦ F_fun x h g u t is differentiable at ε with derivative F'_fun_eps ε x h g t.
lemma F1_has_deriv_at_F_fun_ae (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h: ℝ → Fin 1 → ℝ)
    (g_diff : ∀ z, DifferentiableAt ℝ g z) :
  ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
    HasDerivAt (fun ε => F_fun g x h ε t) (F'_fun g x h ε t) ε := by
  -- For almost every t ∈ Icc t0 tf and every ε ∈ ball (0 : ℝ) 1.
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
  unfold F_fun F'_fun
  -- Define an auxiliary function.
  let φ : ℝ → Fin (1 + 1 + 1) → ℝ := fun ε => xdxt_at_h x h ε t
  -- Prove differentiability of φ at 0.
  have hφ : HasDerivAt φ (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) ε := by
    unfold φ
    exact F1_has_deriv_at_xdxt_at_h_general x h ε t
  -- Prove differentiability of g at φ(ε).
  have hg_diff : DifferentiableAt ℝ g (φ ε) := g_diff (φ ε)
  -- Apply the chain rule.
  have chain_rule : HasDerivAt (g ∘ φ) (fderiv ℝ g (φ ε) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t)) ε :=
    HasFDerivAt.comp_hasDerivAt ε hg_diff.hasFDerivAt hφ
  simp only [Function.comp_def] at chain_rule ⊢
  exact chain_rule

lemma h_diff_ae_on_Ioc {t0 tf : ℝ} (h_t : t0 ≤ tf)
  (F : ℝ → ℝ → ℝ) (F' : ℝ → ℝ → ℝ)
  (h_diff_ae : ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
    HasDerivAt (fun ε => F ε t) (F' ε t) ε) :
  ∀ᵐ t ∂volume.restrict (Ι t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
    HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
  have h_Ieq: Ι t0 tf = Ioc t0 tf := by
   rw [Set.uIoc_of_le h_t]
  rw[h_Ieq]
  have h_subset : Ioc t0 tf ⊆ Icc t0 tf := Ioc_subset_Icc_self
  exact ae_mono (MeasureTheory.Measure.restrict_mono_set volume h_subset) h_diff_ae

lemma h_bound_ae_on_I {t0 tf : ℝ} (h_t : t0 ≤ tf)
 (F' : ℝ → ℝ → ℝ) (M : ℝ → ℝ)
(h_bound :
  ∀ᵐ t ∂(volume.restrict (Icc t0 tf)), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t) :
  ∀ᵐ t ∂(volume.restrict (Ι t0 tf)), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
  have h_Ieq: Ι t0 tf = Ioc t0 tf := by
   rw [Set.uIoc_of_le h_t]
  rw[h_Ieq]
  have h_subset : Ioc t0 tf ⊆ Icc t0 tf := Ioc_subset_Icc_self
  -- Use restrict_mono_set to transfer the a.e. result from the larger restricted measure to the smaller one.
  exact ae_mono (MeasureTheory.Measure.restrict_mono_set volume h_subset) h_bound

theorem F1_F_fun_integral_hasDerivAt_at_zero
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
  (h_t : t0 ≤ tf)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_cont : Continuous g)
  (g_fderiv_cont : Continuous (fderiv ℝ g))
  (g_diff : ∀ z, DifferentiableAt ℝ g z)
  (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
  (M_bound : ∀ ε t, t ∈ Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
  (integrable_at0 : IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf) :
  HasDerivAt (fun ε => ∫ t in t0..tf, F_fun g x h ε t) (∫ t in t0..tf, F'_fun g x h 0 t) 0:= by
  set F : ℝ → ℝ → ℝ := fun ε t => F_fun g x h ε t
  set F' : ℝ → ℝ → ℝ := fun ε t => F'_fun g x h ε t
  have h_int_le : volume.restrict (Ι t0 tf) ≤ volume.restrict (Icc t0 tf) := by
    calc
      volume.restrict (Ι t0 tf) = volume.restrict (Ioc t0 tf) := by rw [uIoc_of_le (by linarith)]
      _ ≤ volume.restrict (Icc t0 tf) := MeasureTheory.Measure.restrict_mono_set volume Ioc_subset_Icc_self
  -- Almost-everywhere strong measurability in a neighborhood.
  have hF_meas :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Icc t0 tf)) :=
    F1_fun_aestronglyMeasurable_near_zero g x h x_cont h_cont xdot_cont hdot_cont g_cont
  have hF_measI :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Ι t0 tf)) := by
    -- For each ε near 0, transfer measurability from Icc t0 tf to Ι t0 tf.
    filter_upwards [hF_meas] with ε hε
    -- Since Ι t0 tf ⊆ Icc t0 tf, restrict strong measurability to the subset.
    -- Apply monotonicity of measures.
    exact hε.mono_measure h_int_le
  -- Prove integrability of F at ε=0.
  have hF_int : IntervalIntegrable (F 0) volume t0 tf := by
    unfold F
    exact integrable_at0
  -- Almost-everywhere strong measurability of F'_fun.
  have hF'_meas :
    AEStronglyMeasurable (F' (0 : ℝ)) (volume.restrict (Icc t0 tf)) :=
    F1_F'_fun_0_aestronglyMeasurable_at0 g x h x_cont h_cont xdot_cont hdot_cont g_fderiv_cont
  have hF'_measI :
    AEStronglyMeasurable (F' (0 : ℝ)) (volume.restrict (Ι t0 tf)) := by
    exact hF'_meas.mono_measure h_int_le
  have meas_I : MeasurableSet (Ι t0 tf) := by
    have h_Ieq: Ι t0 tf = Ioc t0 tf := by
     rw [Set.uIoc_of_le h_t]
    rw[h_Ieq]
    simp [measurableSet_Ioc]
  -- Prove almost-everywhere pointwise differentiability.
  have h_diff_ae : ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
    unfold F F'
    exact F1_has_deriv_at_F_fun_ae g x h g_diff
  have h_diff_aeI : ∀ᵐ t ∂volume.restrict (Ι t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
    exact h_diff_ae_on_Ioc h_t F F' h_diff_ae
  have h_diff_aeI' : ∀ᵐ t ∂volume, t ∈ Ι t0 tf → ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
   rwa [ae_restrict_iff' meas_I] at h_diff_aeI
  -- Establish the domination condition.
  have h_bound : ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
    exact M_bound ε t ht
  have h_boundI : ∀ᵐ t ∂volume.restrict (Ι t0 tf), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
   exact h_bound_ae_on_I h_t F' M h_bound
  have h_boundI' : ∀ᵐ t ∂volume, t ∈ Ι t0 tf → ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
   rw [ae_restrict_iff' meas_I] at h_boundI
   exact h_boundI
  -- Apply the theorem and extract the derivative conclusion.
  obtain ⟨_, has_deriv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    hF_measI hF_int hF'_measI h_boundI' M_int h_diff_aeI'
  -- Unfold F and F' back into their original expressions.
  unfold F F' at has_deriv
  exact has_deriv

-- 1. Define and expand the perturbed functional J(x+εh).
def J_x_add_εh (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ) (ε : ℝ) (t0 tf : ℝ):=
  ∫ t in t0..tf, F_fun g x h ε t

-- 2. For fixed t, ε ↦ F(ε,t) has derivative F'_fun g x h 0 t at ε=0.
-- Established by F1_F_fun_has_deriv_at_zero.

-- 3. Use dominated convergence for differentiation under the integral with respect to ε.
-- Established by F1_F_fun_integral_hasDerivAt_at_zero.

-- 4. Stationarity φ'(0)=0 implies that the integral of F'_fun at zero vanishes.
theorem F1_F'_fun_integral_at_zero_eq_zero
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
  (h_t : t0 ≤ tf)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_cont : Continuous g)
  (g_fderiv_cont : Continuous (fderiv ℝ g))
  (g_diff : ∀ z, DifferentiableAt ℝ g z)
  (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
  (M_bound : ∀ ε t, t ∈ Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
  (integrable_at0 : IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf)
  (stationary : deriv (fun ε => J_x_add_εh g x h ε t0 tf) (0:ℝ) = (0:ℝ)) :
  ∫ t in t0..tf, F'_fun g x h 0 t = 0 := by
  have h_deriv: HasDerivAt (fun ε => J_x_add_εh g x h ε t0 tf) (∫ t in t0..tf, F'_fun g x h 0 t) 0 := F1_F_fun_integral_hasDerivAt_at_zero g x h h_t x_cont h_cont xdot_cont hdot_cont g_cont g_fderiv_cont g_diff M M_int M_bound integrable_at0
  have h_deriv_eq : deriv (fun ε => J_x_add_εh g x h ε t0 tf) (0:ℝ) = ∫ t in t0..tf, F'_fun g x h 0 t :=  h_deriv.deriv
  rwa [h_deriv_eq] at stationary

-- 5. Expand F'_fun at ε=0 into P(t)h(t)+Q(t)ḣ(t).
/- def J'_x_at_0 (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)(t : ℝ) : (Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ:=
  fderiv ℝ g (xdxt_at_h x h 0 t) -/
def J'_x_at_0 (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x : ℝ → Fin 1 → ℝ) (t : ℝ) :
    (Fin (1 + 1 + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ g (xdxt x t)

-- Choose e_x (index 0) and e_xdot (index 1) as the state and state-derivative basis vectors of the three-dimensional space.
def e_x : Fin (1 + 1 + 1) → ℝ := fun i => if i = (⟨0, by decide⟩ : Fin 3) then 1 else 0
def e_xdot : Fin (1 + 1 + 1) → ℝ := fun i => if i = (⟨1, by decide⟩ : Fin 3) then 1 else 0

/- def e_x2 : Fin (1 + 1 + 1) → ℝ := fun i => if i = (0 : Fin (1 + 1 + 1)) then 1 else 0
def e_xdot2 : Fin (1 + 1 + 1) → ℝ := fun i => if i = (1 : Fin (1 + 1 + 1)) then 1 else 0
-/

/- def P (g : (Fin (1 + 1 + 1) → ℝ) → ℝ)(x h : ℝ → Fin 1 → ℝ)(t : ℝ) : ℝ := (J'_x_at_0 g x h t) e_x
def Q (g : (Fin (1 + 1 + 1) → ℝ) → ℝ)(x h : ℝ → Fin 1 → ℝ)(t : ℝ) : ℝ := (J'_x_at_0 g x h t) e_xdot -/

def P (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x : ℝ → Fin 1 → ℝ) (t : ℝ) : ℝ :=
  (J'_x_at_0 g x t) e_x
def Q (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x : ℝ → Fin 1 → ℝ) (t : ℝ) : ℝ :=
  (J'_x_at_0 g x t) e_xdot

def F1_EulerLagrange_Equation (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x : ℝ → Fin 1 → ℝ) (t : ℝ) : Prop :=
  P g x t - deriv (fun t => Q g x t) t = 0


lemma F1_h_deriv_component_equal (h : ℝ → (Fin 1 → ℝ)) (t : ℝ)
    (h_diff : DifferentiableAt ℝ h t) :
    deriv h t ⟨0, by decide⟩ = deriv (fun t ↦ h t ⟨0, by decide⟩) t := by
  -- Projection onto coordinate 0 (Fin 1 has a single component).
  let π0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, by decide⟩
  -- Since h is differentiable at t, so is π0 ∘ h.
  have h_has_deriv : HasDerivAt h (deriv h t) t := h_diff.hasDerivAt
  -- By the chain rule, the derivative of π0 ∘ h at t is π0 (deriv h t).
  have comp_has_deriv : HasDerivAt (π0 ∘ h) (π0 (deriv h t)) t :=
    π0.hasFDerivAt.comp_hasDerivAt t h_has_deriv
  -- Obtain deriv from HasDerivAt.
  have deriv_comp_eq : deriv (π0 ∘ h) t = π0 (deriv h t) := comp_has_deriv.deriv
  -- Also, π0 ∘ h is fun t ↦ h t ⟨0, by decide⟩.
  have comp_eq : π0 ∘ h = (fun t ↦ h t ⟨0, by decide⟩) := by
    ext x
    simp [π0]
  -- Moreover, π0 (deriv h t) = deriv h t ⟨0, by decide⟩.
  have proj_eq : π0 (deriv h t) = deriv h t ⟨0, by decide⟩ := by
    simp [π0]
  -- Combine all identities.
  rw [comp_eq] at deriv_comp_eq
  rw [deriv_comp_eq, proj_eq]

theorem F1_F'_fun_expand_pointwise
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ) (t : ℝ) (h_diff : DifferentiableAt ℝ h t) :
  F'_fun g x h 0 t = P g x t * (h t ⟨0, by decide⟩) + Q g x t * (deriv (fun t => h t ⟨0, by decide⟩) t) := by
  unfold F'_fun xdxt_at_h P Q J'_x_at_0 xdxt
  have h_deriv_eq : deriv (fun t => h t ⟨0, by decide⟩) t = deriv h t ⟨0, by decide⟩ := by
   symm
   exact F1_h_deriv_component_equal h t h_diff
  rw[h_deriv_eq]
  have h_vector_decomposition :
      Three_fpasteFin h (deriv h) (fun _ _ => 0) t =
      (h t ⟨0, by decide⟩) • e_x + (deriv h t ⟨0, by decide⟩) • e_xdot := by
    ext i
    fin_cases i
    · -- Case i = 0.
      simp [e_x, e_xdot, Three_fpasteFin, funmap_Three, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
    · -- Case i = 1.
      simp [e_x, e_xdot, Three_fpasteFin, funmap_Three, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
    · -- Case i = 2.
      simp [e_x, e_xdot, Three_fpasteFin, funmap_Three, Three_pasteFin, Three_pasteFin_fstsnd_trd]
  rw [h_vector_decomposition]
  -- Apply the properties of the linear map.
  simp [ContinuousLinearMap.map_add, smul_eq_mul]
  ring

-- 6. Integrate the expansion and apply integration by parts to Q*h'.
-- ∫ (P h + Q h') = [Q h]_{t0}^{tf} - ∫ Q' h + ∫ P h = ∫ (P - Q') h + boundary term.
-- Boundary term = Q(tf) h(tf) - Q(t0) h(t0) = 0 since h(t0)=h(tf)=0.
theorem F1_integral_by_parts
  (g : (Fin (1 + 1 + 1) → ℝ) → ℝ) (x h : ℝ → Fin 1 → ℝ)
  (h_t : t0 ≤ tf)
  (h_boundary : h t0 = 0 ∧ h tf = 0)
  (cont_P : ContinuousOn (fun t => P g x t) (Icc t0 tf))
  (cont_Q : ContinuousOn (fun t => Q g x t) (Icc t0 tf))
  (cont_h : ContinuousOn (fun t => h t ⟨0, by decide⟩) (Icc t0 tf))
  (cont_deriv_h : ContinuousOn (fun t => deriv (fun t => h t ⟨0, by decide⟩) t) (Icc t0 tf))
  (diff_Q : ∀ t ∈ Ioo t0 tf, DifferentiableAt ℝ (fun t => Q g x t) t)
  (diff_h : ∀ t ∈ Ioo t0 tf, DifferentiableAt ℝ (fun t => h t ⟨0, by decide⟩) t)
  (int_deriv_Q : IntervalIntegrable (fun t => deriv (fun t => Q g x t) t) volume t0 tf):
    ∫ t in t0..tf, (P g x t * (h t ⟨0, by decide⟩) + Q g x t * (deriv (fun t => h t ⟨0, by decide⟩) t)) =
    ∫ t in t0..tf, ((P g x t - deriv (fun t => Q g x t) t) * (h t ⟨0, by decide⟩)) := by
  have h_int_eq: ([[t0, tf]] : Set ℝ) = Icc t0 tf := Set.uIcc_of_le h_t
  -- Convert ContinuousOn to continuity on the interval.
  have cont_h_interval : ContinuousOn (fun t => h t ⟨0, by decide⟩) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_h
  have cont_Q_interval : ContinuousOn (fun t => Q g x t) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_Q
  have cont_deriv_h_interval : ContinuousOn (fun t => deriv (fun t => h t ⟨0, by decide⟩) t) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_deriv_h
  -- Prove interval integrability of Q and h.
  have int_Q : IntervalIntegrable (fun t => Q g x t) volume t0 tf :=
      cont_Q_interval.intervalIntegrable
  have int_h : IntervalIntegrable (fun t => h t ⟨0, by decide⟩) volume t0 tf :=
      cont_h_interval.intervalIntegrable
  -- Prove integrability of the two terms separately.
  have h_term1 : IntervalIntegrable (fun t => deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) volume t0 tf :=
        IntervalIntegrable.mul_continuousOn int_deriv_Q cont_h_interval
  have h_term2 : IntervalIntegrable (fun t => Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) volume t0 tf :=
        IntervalIntegrable.mul_continuousOn int_Q cont_deriv_h_interval
  have hF'_int : IntervalIntegrable (fun t => deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩ + Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) volume t0 tf := by
    exact h_term1.add h_term2
  -- First show that the integral of Q * deriv_h equals the integral of -(deriv Q) * h.
  have h_int_neg : ∫ t in t0..tf, (Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) =
            -∫ t in t0..tf, (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) := by
   let F : ℝ → ℝ := fun t => Q g x t * h t ⟨0, by decide⟩
   have hF_deriv : ∀ t ∈ Ioo t0 tf, HasDerivAt F (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩ +
                                                Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) t  := by
    intro t ht
    have h_Q : HasDerivAt (fun t => Q g x t) (deriv (fun t => Q g x t) t) t :=
        (diff_Q t ht).hasDerivAt
    have h_h : HasDerivAt (fun t => h t ⟨0, by decide⟩) (deriv (fun t => h t ⟨0, by decide⟩) t) t :=
        (diff_h t ht).hasDerivAt
    exact HasDerivAt.mul h_Q h_h
   have h_cont : ContinuousOn F (Icc t0 tf : Set ℝ) := by
    exact ContinuousOn.mul cont_Q cont_h
   -- If t0 ≤ tf, then [[t0, tf]] = Icc t0 tf.
   have hF_cont : ContinuousOn F ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact ContinuousOn.mul cont_Q cont_h

   -- Apply the fundamental theorem of calculus.
   have h_fun_thm : ∫ t in t0..tf, (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩ + Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) = F tf - F t0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_t h_cont hF_deriv hF'_int
   have hF_t0 : F t0 = 0 := by
      simp [F, h_boundary.1]
   have hF_tf : F tf = 0 := by
      simp [F, h_boundary.2]
   -- Rewrite the fundamental theorem using the boundary values.
   have h_fun_thm_zero : ∫ t in t0..tf,
      (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩ +
       Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) = 0 := by
    rw [h_fun_thm, hF_t0, hF_tf]
    ring
   -- Split the integral into two terms.
   have h_int_split :
   ∫ t in t0..tf, (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩ +
       Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) =
   (∫ t in t0..tf, (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩)) +
   (∫ t in t0..tf, (Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t)) := by
    refine intervalIntegral.integral_add (by simpa using h_term1) (by simpa using h_term2)
   -- Combine both results.
   rw [h_int_split] at h_fun_thm_zero
  -- Rearrange to obtain the desired equality.
   linarith [h_fun_thm_zero]

  have cont_P_interval : ContinuousOn (fun t => P g x t) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_P
  have int_P : IntervalIntegrable (fun t => P g x t) volume t0 tf :=
      cont_P_interval.intervalIntegrable
  have h_int_P_mul_h :
    IntervalIntegrable (fun t => P g x t * h t ⟨0, by decide⟩) volume t0 tf :=
    IntervalIntegrable.mul_continuousOn int_P cont_h_interval
  -- Split the left-hand side into two terms.
  have h_int_split_all :
   ∫ t in t0..tf, (P g x t * (h t ⟨0, by decide⟩) + Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) =
   (∫ t in t0..tf, P g x t * (h t ⟨0, by decide⟩)) + (∫ t in t0..tf, Q g x t * deriv (fun t => h t ⟨0, by decide⟩) t) := by
    exact intervalIntegral.integral_add h_int_P_mul_h h_term2

  rw [h_int_split_all, h_int_neg]
  -- Distribute the negative sign by linearity.
  simp only [←sub_eq_add_neg]

  have h_int_sub_eq : (∫ t in t0..tf, P g x t * h t ⟨0, by decide⟩) -
                       (∫ t in t0..tf, deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) =
                     ∫ t in t0..tf, (P g x t * h t ⟨0, by decide⟩) - (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) := by
   symm
   refine intervalIntegral.integral_sub (by simpa using h_int_P_mul_h) (by simpa using h_term1)

  have h_int_sub_mul_eq : ∫ t in t0..tf, (P g x t * h t ⟨0, by decide⟩) - (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) =
                          ∫ t in t0..tf, (P g x t - deriv (fun t => Q g x t) t) * h t ⟨0, by decide⟩ := by
   apply intervalIntegral.integral_congr
   intro t ht
   show (P g x t * h t ⟨0, by decide⟩) - (deriv (fun t => Q g x t) t * h t ⟨0, by decide⟩) =
       (P g x t - deriv (fun t => Q g x t) t) * h t ⟨0, by decide⟩
   ring
  rw[h_int_sub_eq, h_int_sub_mul_eq]


-- 7. Prove the fundamental lemma of the calculus of variations: continuity, continuity of the derivative, and differentiability.
lemma continuous_ψ_test (t1 δ : ℝ) (hδ : δ > 0) :
  Continuous (fun t => if t ≤ t1 - δ / 2 then 0
                       else if t ≥ t1 + δ / 2 then 0
                       else ((1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2)) := by
  set ψ : ℝ → ℝ := fun t =>
  if t ≤ t1 - δ / 2 then 0
  else if t ≥ t1 + δ / 2 then 0
  else ((1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2)
  with ψ_def

  have ψ_cont : Continuous ψ := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      by_cases hx1 : x < t1 - δ/2
      · -- Case 1: x < t1 - δ/2.
        have h_nhds : ∀ᶠ y in 𝓝 x, y < t1 - δ/2 := by
          refine IsOpen.mem_nhds (isOpen_lt continuous_id continuous_const) hx1
        have h_eventually_eq : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [h_nhds] with y hy
          simp [ψ]
          intro y hy_left
          exfalso
          linarith
        exact ContinuousAt.congr_of_eventuallyEq continuousAt_const h_eventually_eq
      ·
        by_cases hx2 : x > t1 + δ / 2
        · -- Case 2: x > t1 + δ/2.
          have hx_gt_right : x > t1 + δ/2 := by linarith
          set r := (x - (t1 + δ/2)) / 2 with r_def
          have r_pos : 0 < r := by
            rw[r_def]
            exact div_pos (sub_pos.mpr hx_gt_right) (by norm_num : 0 < (2:ℝ))
          have ball_mem : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x r_pos
          have h_nhds: ∀ᶠ y in 𝓝 x, ψ y = 0 := by
            apply Filter.eventually_of_mem ball_mem
            intro y hy
            have : y > t1 + δ / 2 := by
              have hy_bounds := by
                rw [Metric.mem_ball, Real.dist_eq] at hy
                exact abs_lt.mp hy
              linarith
            dsimp [ψ]
            split_ifs
            · linarith
            · linarith
            · linarith
          exact continuousAt_const.congr_of_eventuallyEq h_nhds
        · -- Case 3: x ∈ [t1 - δ/2, t1 + δ/2].
          have inner_cont : ContinuousAt (fun y => ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2)) x := by
            refine ContinuousAt.pow (n := 2) ?_
            refine ContinuousAt.sub ?_ ?_
            · exact continuousAt_const
            · refine ContinuousAt.pow (n := 2) ?_
              refine ContinuousAt.div ?_ ?_ (half_pos hδ).ne'
              · refine ContinuousAt.sub ?_ ?_
                · exact continuousAt_id
                · exact continuousAt_const
              · exact continuousAt_const
          have hx_left_bound : t1 - δ/2 ≤ x := by linarith
          have hx_right_bound : x ≤ t1 + δ/2 := by linarith

          by_cases hx_left_strict : t1 - δ / 2 < x
          ·
            by_cases hx_right_strict : x < t1 + δ / 2
            · -- Subcase 3a: x ∈ (t1 - δ/2, t1 + δ/2).
              let ε := min (x - (t1 - δ/2)) (t1 + δ/2 - x)
              have ε_pos : ε > 0 := by
                apply lt_min_iff.mpr
                constructor <;> linarith
              have h_nhds : ∀ᶠ y in 𝓝 x, ψ y = ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2) := by
                rw [Metric.eventually_nhds_iff_ball]
                refine ⟨ε, ε_pos, fun y hy => ?_⟩
                rw [Real.ball_eq_Ioo] at hy
                have h1 : ¬(y ≤ t1 - δ / 2) := by
                  have le_epsilon : ε ≤ x - (t1 - δ / 2) := by
                    exact min_le_left _ _
                  have left_ge : t1 - δ / 2 ≤ x - ε := by
                    linarith[le_epsilon]
                  have left_lt_y : x - ε < y := (hy.1 : x - ε < y)
                  have gt_bound : t1 - δ / 2 < y := lt_of_le_of_lt left_ge left_lt_y
                  linarith
                have h2 : y < t1 + δ / 2 := by
                  have eps_le : ε ≤ t1 + δ / 2 - x := by
                    dsimp [ε]
                    apply min_le_right
                  have x_plus_eps_le : x + ε ≤ t1 + δ / 2 := by
                    linarith[eps_le]
                  have y_lt_bound : y < t1 + δ / 2 := lt_of_lt_of_le hy.2 x_plus_eps_le
                  exact y_lt_bound
                simp [ψ, h1, h2]
              exact ContinuousAt.congr_of_eventuallyEq inner_cont h_nhds
            · -- Subcase 3b: x = t1 + δ/2.
              have hx_eq_right : x = t1 + δ/2 := by linarith
              have h_val : ψ x = 0 := by
                simp [ψ, hx_eq_right]
              set r := (x - (t1 - δ / 2)) / 2 with r_def
              have r_pos : 0 < r := by
                have : 0 < x - (t1 - δ / 2) := by linarith [hx_left_strict]
                exact (div_pos this (by norm_num : (2 : ℝ) > 0))
              have hr: r = δ/2 := by
                    rw [r_def, hx_eq_right]
                    ring
              have ball_mem : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x r_pos
              have left_nhds : ∀ᶠ y in 𝓝[≤] x, ψ y = ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2) := by
                rw [eventually_nhdsWithin_iff]
                filter_upwards [ball_mem] with y hy_mem hy_le
                rw [Metric.mem_ball, Real.dist_eq] at hy_mem
                have not_lt : ¬(y < t1 - δ/2) := by
                  intro H
                  have h1: dist y x ≥ r := by
                    rw [Real.dist_eq, hx_eq_right, hr]
                    have : y - (t1 + δ/2) < -δ := by
                      linarith
                    have : |y - (t1 + δ/2)| > δ := by
                      rw [abs_of_neg (by linarith : y - (t1 + δ/2) < 0)]
                      linarith
                    linarith
                  rw[Real.dist_eq] at h1
                  linarith [hy_mem, h1]
                have hy_left : t1 - δ/2 ≤ y := by
                  have : x - r = t1 := by
                    rw [hr, hx_eq_right]
                    ring
                  linarith [hy_mem]
                have hy_right : y ≤ t1 + δ/2 := by
                  rw[hr, hx_eq_right] at hy_mem
                  rw[hx_eq_right] at hy_le
                  have := abs_lt.mp hy_mem
                  exact hy_le
                have hy_in_branch : t1 - δ/2 ≤ y ∧ y ≤ t1 + δ/2 :=
                  ⟨by linarith [not_lt], by linarith [hy_mem, hx_eq_right, r_def]⟩
                dsimp [ψ]
                rcases hy_in_branch with ⟨hy_left, hy_right⟩
                have denom_pos : 0 < (δ / 2) := by linarith [hδ]
                have hdiv : (δ / 2) / (δ / 2) = 1 := by
                    field_simp [ne_of_gt denom_pos]
                have h_eq0: 0 = ((1 - (δ / 2 / (δ / 2)) ^ 2) ^ 2) := by
                    simp [hdiv]
                by_cases h : y ≥ t1 + δ/2
                · -- Case 1: y ≥ t1 + δ/2.
                  have h_eq : y = t1 + δ/2 := by linarith
                  simp [ h_eq]
                  exact h_eq0
                · -- Case 2: y < t1 + δ/2.
                  have hy_gt : t1 - δ / 2 < y := by
                    by_contra hle
                    push Not at hle
                    have dist_lower_bound : |y - x| ≥ δ := by
                      rw [hx_eq_right]
                      have : y ≤ t1 - δ/2 := hle
                      have : y - (t1 + δ/2) ≤ -δ := by linarith
                      rw [abs_of_nonpos (by linarith : y - (t1 + δ/2) ≤ 0)]
                      linarith
                    have dist_upper_bound : |y - x| < δ/2 := by
                      rw [hr] at hy_mem
                      exact hy_mem
                    linarith [dist_lower_bound, dist_upper_bound]
                  simp [h]
                  intro
                  linarith

              have right_nhds : ∀ᶠ y in 𝓝[≥] x, ψ y = 0 := by
                filter_upwards [self_mem_nhdsWithin] with y hy
                rw [hx_eq_right] at hy
                by_cases h : y > t1 + δ/2
                · -- y > t1 + δ/2
                 simp [ψ]
                 intro _ _
                 linarith
                · -- y = t1 + δ/2
                 have : y = t1 + δ/2 := by
                  have hy_ge : t1 + δ / 2 ≤ y := hy
                  have hy_le : y ≤ t1 + δ / 2 := le_of_not_gt (by simpa using h)
                  exact le_antisymm hy_le hy_ge
                 simp [ψ, this]
              have h_point : ψ x = ((1 - ((x - t1) / (δ / 2)) ^ 2) ^ 2) := by
                rw [hx_eq_right]
                have : ¬(t1 + δ/2 < t1 - δ/2) := by linarith
                have : t1 + δ/2 ≤ t1 + δ/2 := by linarith
                simp [ψ]
                have denom_pos : 0 < (δ / 2) := by linarith [hδ]
                have hdiv : (δ / 2) / (δ / 2) = 1 := by
                  field_simp [ne_of_gt denom_pos]
                have h_eq0: 0 = ((1 - ((δ / 2) / (δ / 2)) ^ 2) ^ 2) := by
                  simp [hdiv]
                exact h_eq0
              have left_cont : ContinuousWithinAt ψ (Set.Iic x) x := by
                have h1: ContinuousWithinAt (fun y => ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2)) (Set.Iic x) x := inner_cont.continuousWithinAt
                exact h1.congr_of_eventuallyEq left_nhds h_point
              have right_cont : ContinuousWithinAt ψ (Set.Ici x) x := by
                have h2: ContinuousWithinAt (fun _ => (0 : ℝ)) (Set.Ici x) x := continuousWithinAt_const
                exact h2.congr_of_eventuallyEq right_nhds h_val
              exact continuousAt_iff_continuous_left_right.mpr ⟨left_cont, right_cont⟩
          · -- Subcase 3c: x = t1 - δ/2.
              have hx_eq_left : x = t1 - δ/2 := by linarith
              have h_val : ψ x = 0 := by
                simp [ψ, hx_eq_left]
              set r := (t1 + δ/2 - x) / 2 with r_def
              have r_pos : 0 < r := by
                have : 0 < t1 + δ/2 - x := by linarith [hx_right_bound]
                exact (div_pos this (by norm_num : (2 : ℝ) > 0))
              have hr : r = δ/2 := by
                rw [r_def, hx_eq_left]
                ring
              have ball_mem : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x r_pos
              have left_nhds : ∀ᶠ y in 𝓝[≤] x, ψ y = 0 := by
                filter_upwards [self_mem_nhdsWithin] with y hy
                have h1: y ≤ x := hy
                rw [hx_eq_left] at h1
                by_cases h : y < t1 - δ/2
                · simp [ψ]
                  intro _ _
                  linarith
                ·
                  have : y = t1 - δ/2 := by
                    have hy_ge : t1 - δ / 2 ≤ y := le_of_not_gt (by simpa using h)
                    have hy_le : y ≤ t1 - δ / 2 := h1
                    exact le_antisymm hy_le hy_ge
                  simp [ψ, this]
              have denom_pos : 0 < (δ / 2) := by linarith [hδ]
              have hdiv : (δ / 2) / (δ / 2) = 1 := by
                field_simp [ne_of_gt denom_pos]
              have hdiv_neg : -(δ / 2) / (δ / 2) = -1 := by
                have := congrArg Neg.neg hdiv
                simpa [neg_div] using this
              have right_nhds : ∀ᶠ y in 𝓝[≥] x, ψ y = ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2) := by
                rw [eventually_nhdsWithin_iff]
                filter_upwards [ball_mem] with y hy_mem hy_le
                rw [Metric.mem_ball, Real.dist_eq] at hy_mem
                have hy_ge_left : y ≥ t1 - δ/2 := by
                  simpa [hx_eq_left] using hy_le
                by_cases h : y ≥ t1 + δ/2
                · -- Case 1: y ≥ t1 + δ/2.
                  have dist_lower_bound : |y - x| ≥ δ := by
                    rw [hx_eq_left]
                    have : y - (t1 - δ/2) ≥ δ := by linarith
                    rw [abs_of_nonneg (by linarith : 0 ≤ y - (t1 - δ/2))]
                    linarith
                  have dist_upper_bound : |y - x| < δ/2 := by
                    rw [hr] at hy_mem
                    exact hy_mem
                  linarith [dist_lower_bound, dist_upper_bound]
                · -- Case 2: y < t1 + δ/2.
                  by_cases h1 : y ≤ t1 - δ/2
                  · -- Subcase 2a: y ≤ t1 - δ/2.
                    have : y = t1 - δ/2 := by linarith
                    simp [ψ_def, this]
                    rw[hdiv_neg]
                    norm_num
                  · -- Subcase 2b: y > t1 - δ/2.
                    have h2 : ¬y ≥ t1 + δ/2 := h
                    simp [ψ_def, h1, h2]
              have h_point : ψ x = ((1 - ((x - t1) / (δ / 2)) ^ 2) ^ 2) := by
                rw [hx_eq_left,ψ_def]
                have : ((1 - (((t1 - δ/2) - t1) / (δ / 2)) ^ 2) ^ 2) = ((1 - ((-(δ/2))/(δ/2)) ^ 2) ^ 2) := by ring
                rw [this]
                rw [hdiv_neg]
                norm_num
              have left_cont : ContinuousWithinAt ψ (Set.Iic x) x := by
                have const_cont : ContinuousWithinAt (fun _ => (0 : ℝ)) (Set.Iic x) x := continuousWithinAt_const
                exact const_cont.congr_of_eventuallyEq left_nhds h_val
              have right_cont : ContinuousWithinAt ψ (Set.Ici x) x := by
                have inner_cont_within : ContinuousWithinAt (fun y => ((1 - ((y - t1) / (δ / 2)) ^ 2) ^ 2)) (Set.Ici x) x := inner_cont.continuousWithinAt
                exact inner_cont_within.congr_of_eventuallyEq right_nhds h_point
              exact continuousAt_iff_continuous_left_right.mpr ⟨left_cont, right_cont⟩
  exact ψ_cont


lemma continuous_ψ_test_val_deriv (t1 δ : ℝ) (hδ : δ > 0) :
  Continuous (fun t =>
    if t < t1 - δ/2 then 0
    else if t > t1 + δ/2 then 0
    else if t = t1 - δ/2 ∨ t = t1 + δ/2 then 0
    else -4 * (t - t1) * (1 - ((t - t1)/(δ/2))^2) / ((δ/2)^2)) := by
  set ψ_deriv : ℝ → ℝ := fun t =>
    if t < t1 - δ/2 then 0
    else if t > t1 + δ/2 then 0
    else if t = t1 - δ/2 ∨ t = t1 + δ/2 then 0
    else -4 * (t - t1) * (1 - ((t - t1)/(δ/2))^2) / ((δ/2)^2)
  with ψ_deriv_def
  have ψ_deriv_cont : Continuous ψ_deriv := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx1 : x < t1 - δ/2
    · -- On the left interval, the function is constant zero.
      have h_nhds: ∀ᶠ y in 𝓝 x, y < t1 - δ/2 := by
        exact IsOpen.mem_nhds (isOpen_lt continuous_id continuous_const) hx1
      have h_cont: ContinuousAt (fun _ => (0 : ℝ)) x := continuousAt_const
      refine h_cont.congr_of_eventuallyEq ?_
      filter_upwards [h_nhds] with y hy
      simp [ψ_deriv, hy]
    · by_cases hx2 : x > t1 + δ/2
      · -- On the right interval, the function is constant zero.
        have h_nhds: ∀ᶠ y in 𝓝 x, y > t1 + δ/2 := by
          exact IsOpen.mem_nhds (isOpen_lt continuous_const continuous_id) hx2
        have h_cont: ContinuousAt (fun _ => (0 : ℝ)) x := continuousAt_const
        refine h_cont.congr_of_eventuallyEq ?_
        filter_upwards [h_nhds] with y hy
        simp [ψ_deriv, hy]
      · -- On the middle interval.
        have h_nhds_and: t1 - δ/2 ≤ x ∧ x ≤ t1 + δ/2 := by
          constructor <;> linarith
        rcases h_nhds_and with ⟨hx_lower, hx_upper⟩
        have inner_cont : Continuous (fun t => -4 * (t - t1) * (1 - ((t - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2)) := by
          have h_denom_ne_zero : (δ / 2) ^ 2 ≠ 0 := by
            nlinarith [hδ]
          have h_sub_cont : Continuous (fun t => t - t1) := Continuous.sub continuous_id continuous_const
          have h_div_cont : Continuous (fun t => (t - t1) / (δ / 2)) := h_sub_cont.div_const (δ / 2)
          have h_sq_cont : Continuous (fun t => ((t - t1) / (δ / 2)) ^ 2) := Continuous.pow h_div_cont 2
          have h_one_minus_cont : Continuous (fun t => 1 - ((t - t1) / (δ / 2)) ^ 2) := Continuous.sub continuous_const h_sq_cont
          have h_neg_mul_cont : Continuous (fun t => -4 * (t - t1)) := Continuous.mul continuous_const h_sub_cont
          have h_product_cont : Continuous (fun t => -4 * (t - t1) * (1 - ((t - t1) / (δ / 2)) ^ 2)) := Continuous.mul h_neg_mul_cont h_one_minus_cont
          exact h_product_cont.div_const ((δ / 2) ^ 2)
        have inner_cont_at : ContinuousAt (fun y => -4 * (y - t1) * (1 - ((y - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2)) x := by
          exact inner_cont.continuousAt
        by_cases hx_left_strict : t1 - δ / 2 < x
        ·
          by_cases hx_right_strict : x < t1 + δ / 2
          · -- Subcase 3a: x ∈ (t1 - δ/2, t1 + δ/2).
            let ε := min (x - (t1 - δ/2)) (t1 + δ/2 - x)
            have ε_pos : ε > 0 := by
              apply lt_min_iff.mpr
              constructor <;> linarith
            have h_nhds : ∀ᶠ y in 𝓝 x, ψ_deriv y = -4 * (y - t1) * (1 - ((y - t1)/(δ/2))^2) / ((δ/2)^2) := by
              rw [Metric.eventually_nhds_iff_ball]
              refine ⟨ε, ε_pos, fun y hy => ?_⟩
              rw [Real.ball_eq_Ioo] at hy
              have h1 : ¬(y ≤ t1 - δ / 2) := by
                have le_epsilon : ε ≤ x - (t1 - δ / 2) := by
                  exact min_le_left _ _
                have left_ge : t1 - δ / 2 ≤ x - ε := by
                  linarith[le_epsilon]
                have left_lt_y : x - ε < y := (hy.1 : x - ε < y)
                have gt_bound : t1 - δ / 2 < y := lt_of_le_of_lt left_ge left_lt_y
                linarith
              have h2 : y < t1 + δ / 2 := by
                have eps_le : ε ≤ t1 + δ / 2 - x := by
                  dsimp [ε]
                  apply min_le_right
                have x_plus_eps_le : x + ε ≤ t1 + δ / 2 := by
                  linarith[eps_le]
                have y_lt_bound : y < t1 + δ / 2 := lt_of_lt_of_le hy.2 x_plus_eps_le
                exact y_lt_bound
              simp [ψ_deriv]
              have hy_gt_left : y > t1 - δ / 2 := by
                exact lt_of_not_ge h1
              have hy_not_right : ¬ t1 + δ / 2 < y := by
                exact not_lt.mpr (le_of_lt h2)
              simp [not_lt_of_ge hy_gt_left.le, hy_not_right, h2.ne]
              intro hy_eq; exact (not_le_of_gt hy_gt_left) (le_of_eq hy_eq) |> False.elim
            exact ContinuousAt.congr_of_eventuallyEq inner_cont_at h_nhds
          · -- At the right boundary.
            have hx_eq_right : x = t1 + δ/2 := by linarith
            have h_val : ψ_deriv x = 0 := by
              simp [ψ_deriv, hx_eq_right]
            set r := (x - (t1 - δ / 2)) / 2 with r_def
            have r_pos : 0 < r := by
              have : 0 < x - (t1 - δ / 2) := by linarith [hx_left_strict]
              exact (div_pos this (by norm_num : (2 : ℝ) > 0))
            have hr: r = δ/2 := by
              rw [r_def, hx_eq_right]
              ring
            have ball_mem : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x r_pos
            have left_nhds : ∀ᶠ y in 𝓝[≤] x, ψ_deriv y = -4 * (y - t1) * (1 - ((y - t1)/(δ/2))^2) / ((δ/2)^2) := by
              rw [eventually_nhdsWithin_iff]
              filter_upwards [ball_mem] with y hy_mem hy_le
              rw [Metric.mem_ball, Real.dist_eq] at hy_mem
              have not_lt : ¬(y < t1 - δ/2) := by
                intro H
                have h1: dist y x ≥ r := by
                  rw [Real.dist_eq, hx_eq_right, hr]
                  have : y - (t1 + δ/2) < -δ := by
                    linarith
                  have : |y - (t1 + δ/2)| > δ := by
                    rw [abs_of_neg (by linarith : y - (t1 + δ/2) < 0)]
                    linarith
                  linarith
                rw[Real.dist_eq] at h1
                linarith [hy_mem, h1]
              have hy_left : t1 - δ/2 ≤ y := by
                have : x - r = t1 := by
                  rw [hr, hx_eq_right]
                  ring
                linarith [hy_mem]
              have hy_right : y ≤ t1 + δ/2 := by
                rw[hr, hx_eq_right] at hy_mem
                rw[hx_eq_right] at hy_le
                have := abs_lt.mp hy_mem
                exact hy_le
              have hy_in_branch : t1 - δ/2 ≤ y ∧ y ≤ t1 + δ/2 :=
                ⟨by linarith [not_lt], by linarith [hy_mem, hx_eq_right, r_def]⟩
              dsimp [ψ_deriv]
              rcases hy_in_branch with ⟨hy_left, hy_right⟩
              have denom_pos : 0 < (δ / 2) := by linarith [hδ]
              have hdiv : (δ / 2) / (δ / 2) = 1 := by
                field_simp [ne_of_gt denom_pos]
              have h_eq0: 0 = -(4 * (δ / 2) * (1 - (δ / 2 / (δ / 2)) ^ 2)) / (δ / 2) ^ 2 := by
                simp [hdiv]
              by_cases h : y ≥ t1 + δ/2
              · -- Case 1: y ≥ t1 + δ/2.
                have h_eq : y = t1 + δ/2 := by linarith
                simp [ h_eq]
                exact h_eq0
              · -- Case 2: y < t1 + δ/2.
                have hy_gt : t1 - δ / 2 < y := by
                  by_contra hle
                  push Not at hle
                  have dist_lower_bound : |y - x| ≥ δ := by
                    rw [hx_eq_right]
                    have : y ≤ t1 - δ/2 := hle
                    have : y - (t1 + δ/2) ≤ -δ := by linarith
                    rw [abs_of_nonpos (by linarith : y - (t1 + δ/2) ≤ 0)]
                    linarith
                  have dist_upper_bound : |y - x| < δ/2 := by
                    rw [hr] at hy_mem
                    exact hy_mem
                  linarith [dist_lower_bound, dist_upper_bound]
                simp [not_lt]
                have hy_not_right : ¬ t1 + δ/2 < y := by
                  intro hlt
                  exact h (le_of_lt hlt)
                have hy_ne_left : y ≠ t1 - δ/2 := by
                  intro hy_eq
                  have hy_le_left : y ≤ t1 - δ/2 := le_of_eq hy_eq
                  have hy_not_le_left : ¬ y ≤ t1 - δ/2 := by
                    exact not_le_of_gt hy_gt
                  exact hy_not_le_left hy_le_left
                have hy_ne_right : y ≠ t1 + δ/2 := by
                  intro hy_eq
                  have hy_ge_right : y ≥ t1 + δ/2 := le_of_eq hy_eq.symm
                  exact h hy_ge_right
                simp [hy_not_right, hy_ne_left, hy_ne_right]
            have right_nhds : ∀ᶠ y in 𝓝[≥] x, ψ_deriv y = 0 := by
              filter_upwards [self_mem_nhdsWithin] with y hy
              rw [hx_eq_right] at hy
              by_cases h : y > t1 + δ/2
              · -- y > t1 + δ/2
                simp [ψ_deriv, h]
              · -- y = t1 + δ/2
                have : y = t1 + δ/2 := by
                 have hy_ge : t1 + δ / 2 ≤ y := hy
                 have hy_le : y ≤ t1 + δ / 2 := le_of_not_gt (by simpa using h)
                 exact le_antisymm hy_le hy_ge
                simp [ψ_deriv, this]
            have h_point : ψ_deriv x = -4 * (x - t1) * (1 - ((x - t1)/(δ/2))^2) / ((δ/2)^2) := by
              rw [hx_eq_right]
              have : ¬(t1 + δ/2 < t1 - δ/2) := by linarith
              have : t1 + δ/2 ≤ t1 + δ/2 := by linarith
              simp [ψ_deriv]
              have denom_pos : 0 < (δ / 2) := by linarith [hδ]
              have hdiv : (δ / 2) / (δ / 2) = 1 := by
                field_simp [ne_of_gt denom_pos]
              have h_eq0: 0 = -(4 * (δ / 2) * (1 - (δ / 2 / (δ / 2)) ^ 2)) / (δ / 2) ^ 2 := by
                simp [hdiv]
              exact h_eq0
            have left_cont : ContinuousWithinAt ψ_deriv (Set.Iic x) x := by
              have h1: ContinuousWithinAt (fun y => -4 * (y - t1) * (1 - ((y - t1)/(δ/2))^2) / ((δ/2)^2)) (Set.Iic x) x := inner_cont.continuousWithinAt
              exact h1.congr_of_eventuallyEq left_nhds h_point
            have right_cont : ContinuousWithinAt ψ_deriv (Set.Ici x) x := by
              have h2: ContinuousWithinAt (fun _ => (0 : ℝ)) (Set.Ici x) x := continuousWithinAt_const
              exact h2.congr_of_eventuallyEq right_nhds h_val
            exact continuousAt_iff_continuous_left_right.mpr ⟨left_cont, right_cont⟩
        · -- At the left boundary.
          have hx_eq_left : x = t1 - δ/2 := by linarith
          have h_val : ψ_deriv x = 0 := by
            simp [ψ_deriv, hx_eq_left]
          set r := (t1 + δ/2 - x) / 2 with r_def
          have r_pos : 0 < r := by
            have : 0 < t1 + δ/2 - x := by linarith [hx_upper]
            exact (div_pos this (by norm_num : (2 : ℝ) > 0))
          have hr : r = δ/2 := by
            rw [r_def, hx_eq_left]
            ring
          have ball_mem : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x r_pos
          have left_nhds : ∀ᶠ y in 𝓝[≤] x, ψ_deriv y = 0 := by
            filter_upwards [self_mem_nhdsWithin] with y hy
            have h1: y ≤ x := hy
            rw [hx_eq_left] at h1
            by_cases h : y < t1 - δ/2
            · simp [ψ_deriv, h]
            ·
              have : y = t1 - δ/2 := by
                have hy_ge : t1 - δ / 2 ≤ y := le_of_not_gt (by simpa using h)
                have hy_le : y ≤ t1 - δ / 2 := h1
                exact le_antisymm hy_le hy_ge
              simp [ψ_deriv, this]
          have denom_pos : 0 < (δ / 2) := by linarith [hδ]
          have hdiv : (δ / 2) / (δ / 2) = 1 := by
            field_simp [ne_of_gt denom_pos]
          have hdiv_neg : -(δ / 2) / (δ / 2) = -1 := by
            have := congrArg Neg.neg hdiv
            simpa [neg_div] using this
          have right_nhds : ∀ᶠ y in 𝓝[≥] x, ψ_deriv y = -4 * (y - t1) * (1 - ((y - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) := by
            rw [eventually_nhdsWithin_iff]
            filter_upwards [ball_mem] with y hy_mem hy_le
            rw [Metric.mem_ball, Real.dist_eq] at hy_mem
            have hy_ge_left : y ≥ t1 - δ/2 := by
              simpa [hx_eq_left] using hy_le
            by_cases h : y ≥ t1 + δ/2
            · -- Case 1: y ≥ t1 + δ/2.
              have dist_lower_bound : |y - x| ≥ δ := by
                rw [hx_eq_left]
                have : y - (t1 - δ/2) ≥ δ := by linarith
                rw [abs_of_nonneg (by linarith : 0 ≤ y - (t1 - δ/2))]
                linarith
              have dist_upper_bound : |y - x| < δ/2 := by
                rw [hr] at hy_mem
                exact hy_mem
              linarith [dist_lower_bound, dist_upper_bound]
            · -- Case 2: y < t1 + δ/2.
              by_cases h1 : y ≤ t1 - δ/2
              · -- Subcase 2a: y ≤ t1 - δ/2.
                have : y = t1 - δ/2 := by linarith
                simp [ψ_deriv, this]
                rw[hdiv_neg]
                norm_num
              · -- Subcase 2b: y > t1 - δ/2.
                have hy_left  : ¬ (y < t1 - δ/2) := by
                  have hy_gt : y > t1 - δ/2 := lt_of_not_ge h1
                  exact not_lt_of_ge hy_gt.le
                have hy_right : ¬ (t1 + δ/2 < y) := by
                  have hy_lt : y < t1 + δ/2 := lt_of_not_ge h
                  exact not_lt_of_ge hy_lt.le
                have hy_ne : ¬ (y = t1 - δ/2 ∨ y = t1 + δ/2) := by
                  intro hEq
                  rcases hEq with hEq | hEq
                  ·
                    have : y ≤ t1 - δ/2 := le_of_eq hEq
                    exact h1 this
                  ·
                    have : y ≥ t1 + δ/2 := ge_of_eq hEq
                    exact h this
                simp [ψ_deriv]
                simp [hy_left, hy_right, hy_ne]
          have h_point : ψ_deriv x = -4 * (x - t1) * (1 - ((x - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) := by
            rw [hx_eq_left, ψ_deriv_def]
            have : -4 * (t1 - δ / 2 - t1) * (1 - ((t1 - δ / 2 - t1) / (δ / 2)) ^ 2) / (δ / 2) ^ 2 = -4 * (- δ / 2) * (1 - (-(δ / 2) / (δ / 2)) ^ 2) / (δ / 2) ^ 2 := by ring
            rw [this]
            rw [hdiv_neg]
            norm_num
          have left_cont : ContinuousWithinAt ψ_deriv (Set.Iic x) x := by
            have const_cont : ContinuousWithinAt (fun _ => (0 : ℝ)) (Set.Iic x) x := continuousWithinAt_const
            exact const_cont.congr_of_eventuallyEq left_nhds h_val
          have right_cont : ContinuousWithinAt ψ_deriv (Set.Ici x) x := by
            have inner_cont_within : ContinuousWithinAt (fun y => -4 * (y - t1) * (1 - ((y - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2)) (Set.Ici x) x := inner_cont.continuousWithinAt
            exact inner_cont_within.congr_of_eventuallyEq right_nhds h_point
          exact continuousAt_iff_continuous_left_right.mpr ⟨left_cont, right_cont⟩
  exact ψ_deriv_cont

lemma continuous_ψ_test_deriv (t1 δ : ℝ) (hδ : δ > 0) :
    Continuous (deriv (fun t : ℝ =>
      if t ≤ t1 - δ/2 then 0
      else if t ≥ t1 + δ/2 then 0
      else ((1 - ((t - t1) / (δ/2))^2)^2))) := by
  set ψ : ℝ → ℝ := fun t =>
    if t ≤ t1 - δ/2 then 0
    else if t ≥ t1 + δ/2 then 0
    else ((1 - ((t - t1) / (δ/2))^2)^2)
  with ψ_def
  -- First compute the derivative, including the boundary points.
  have deriv_eq : deriv ψ = fun t =>
    if t < t1 - δ/2 then 0
    else if t > t1 + δ/2 then 0
    else if t = t1 - δ/2 ∨ t = t1 + δ/2 then 0
    else -4 * (t - t1) * (1 - ((t - t1)/(δ/2))^2) / ((δ/2)^2) := by
    ext t
    have h_inner_hasderiv : HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) (-4 * (t - t1) * (1 - ((t - t1)/(δ/2))^2) / ((δ/2)^2)) t := by
      have h1: HasDerivAt (fun t => t - t1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t1
      have h2: HasDerivAt (fun t => (t - t1) / (δ / 2)) (1 / (δ / 2)) t := by
        simpa using h1.div_const (δ / 2)
      have h3: HasDerivAt (fun t => ((t - t1) / (δ / 2)) ^ 2) (2 * ((t - t1) / (δ / 2)) * (1 / (δ / 2))) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h2.fun_pow 2
      have h4: HasDerivAt (fun t => 1 - ((t - t1) / (δ / 2)) ^ 2) (-(2 * ((t - t1) / (δ / 2)) * (1 / (δ / 2)))) t := by
        simpa using h3.const_sub 1
      have h5: HasDerivAt (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) (2 * (1 - ((t - t1) / (δ / 2)) ^ 2) * (-(2 * ((t - t1) / (δ / 2)) * (1 / (δ / 2))))) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h4.fun_pow 2
      have h6: 2 * (1 - ((t - t1) / (δ / 2)) ^ 2) * (-(2 * ((t - t1) / (δ / 2)) * (1 / (δ / 2)))) =
                -4 * (t - t1) * (1 - ((t - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) := by
        field_simp [show δ/2 ≠ 0 from by linarith [hδ] ]
        ring
      rw [h6] at h5
      exact h5
    have h_inner_deriv : deriv (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) t =
                         -4 * (t - t1) * (1 - ((t - t1)/(δ/2))^2) / ((δ/2)^2) := by
      rw [h_inner_hasderiv.deriv]
    by_cases h1 : t < t1 - δ/2
    · -- Case 1: t < t1 - δ/2.
      have h_nhds : ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        refine Metric.eventually_nhds_iff.mpr ⟨(t1 - δ/2 - t)/2, by linarith, fun y hy => ?_⟩
        rw [Real.dist_eq] at hy
        have : |y - t| < (t1 - δ/2 - t)/2 := hy
        have : y < t1 - δ/2 := by
          rw [abs_lt] at this
          linarith [this.2]
        simp [ψ_def]
        intro
        linarith
      have : deriv ψ t = deriv (fun _ => (0 : ℝ)) t := h_nhds.deriv_eq
      rw [this, deriv_const]
      simp [h1]
    · by_cases h2 : t > t1 + δ/2
      · -- Case 2: t > t1 + δ/2.
        have h_nhds : ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          refine Metric.eventually_nhds_iff.mpr ⟨(t - (t1 + δ/2))/2, by linarith, fun y hy => ?_⟩
          rw [Real.dist_eq] at hy
          have : |y - t| < (t - (t1 + δ/2))/2 := hy
          have : y > t1 + δ/2 := by
            rw [abs_lt] at this
            linarith [this.1]
          simp [ψ_def]
          intro _ _
          linarith
        have : deriv ψ t = deriv (fun _ => (0 : ℝ)) t := h_nhds.deriv_eq
        rw [this, deriv_const]
        simp [h2]
      · -- Case 3: t ∈ [t1 - δ/2, t1 + δ/2].
        by_cases h3 : t = t1 - δ/2 ∨ t = t1 + δ/2
        · -- Subcase 3a: boundary points.
          rcases h3 with (h3_left | h3_right)
          · -- t = t1 - δ/2
            have h_left_deriv: deriv ψ (t1 - δ/2) = 0 := by
              -- The derivative at the boundary is zero.
              have left_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Iic (t1 - δ/2)) (t1 - δ/2) := by
                have hl1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (t1 - δ/2) := hasDerivAt_const (t1 - δ/2) (0 : ℝ)
                have hl2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic (t1 - δ/2)) (t1 - δ/2) := hl1.hasDerivWithinAt
                have hl3: ∀ x ∈ Set.Iic (t1 - δ/2), ψ x = 0 := by
                  intro x hx
                  simp [ψ_def]
                  intro ht1 ht2
                  exfalso
                  have : x ≤ t1 - δ/2 := hx
                  linarith
                have hl4 : ψ (t1 - δ/2) = (0 : ℝ) := by
                  simp [ψ_def]
                exact hl2.congr hl3 hl4
              have right_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Ici (t1 - δ/2)) (t1 - δ/2) := by
                have hr1: HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) 0 (t1 - δ/2) := by
                  rw [h3_left] at h_inner_hasderiv
                  have : -4 * ((t1 - δ/2) - t1) * (1 - (((t1 - δ/2) - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) = 0 := by
                    field_simp
                    ring
                  rwa [this] at h_inner_hasderiv
                have hr2 : HasDerivWithinAt (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) 0 (Set.Ici (t1 - δ/2)) (t1 - δ/2) := hr1.hasDerivWithinAt
                have hr3 : ψ =ᶠ[𝓝[Set.Ici (t1 - δ/2)] (t1 - δ/2)] (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) := by
                  have mem_nhds : Metric.ball (t1 - δ/2) (δ/2) ∩ Set.Ici (t1 - δ/2) ∈ 𝓝[Set.Ici (t1 - δ/2)] (t1 - δ/2) := by
                    refine Filter.inter_mem ?_ self_mem_nhdsWithin
                    exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
                  refine Filter.mem_of_superset mem_nhds ?_
                  intro x hx
                  rcases hx with ⟨hx_ball, hx_ci⟩
                  rw [Metric.mem_ball, Real.dist_eq] at hx_ball
                  have dist_lt : |x - (t1 - δ/2)| < δ/2 := hx_ball
                  rw [abs_lt] at dist_lt
                  have x_ge : x ≥ t1 - δ/2 := hx_ci
                  by_cases h : x ≤ t1 - δ/2
                  · -- Case 1: x = t1 - δ/2.
                    have x_eq : x = t1 - δ/2 := by linarith
                    simp [x_eq, ψ_def]
                    field_simp
                    ring
                  · -- Case 2: x > t1 - δ/2.
                    have x_lt_t1 : x < t1 := by linarith [dist_lt.2]
                    have not_ge : ¬x ≥ t1 + δ/2 := by linarith
                    simp [ψ_def, h, not_ge]
                have hr4 : ψ (t1 - δ/2) = (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) (t1 - δ/2) := by
                  simp [ψ_def]
                  field_simp
                  ring
                exact hr2.congr_of_eventuallyEq hr3 hr4
              have hr5: HasDerivAt ψ 0 (t1 - δ/2) := by
                have h_union : HasDerivWithinAt ψ 0 (Set.Iic (t1 - δ/2) ∪ Set.Ici (t1 - δ/2)) (t1 - δ/2) := HasDerivWithinAt.union left_deriv right_deriv
                have h_univ : Set.Iic (t1 - δ/2) ∪ Set.Ici (t1 - δ/2) = Set.univ := by
                  ext x
                  simp
                rw [h_univ] at h_union
                rwa [hasDerivWithinAt_univ] at h_union
              rw [hr5.deriv]
            simp [h3_left, h_left_deriv]
          · -- t = t1 + δ/2
            have h_right_deriv: deriv ψ (t1 + δ/2) = 0 := by
              have left_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Iic (t1 + δ/2)) (t1 + δ/2) := by
                have hl1 : HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) 0 (t1 + δ/2) := by
                  rw [h3_right] at h_inner_hasderiv
                  have deriv_zero : -4 * ((t1 + δ/2) - t1) * (1 - (((t1 + δ/2) - t1)/(δ/2))^2) / ((δ/2)^2) = 0 := by
                    field_simp
                    ring
                  rwa [deriv_zero] at h_inner_hasderiv
                have hl2 : HasDerivWithinAt (fun t => (1 - ((t - t1)/(δ/2))^2)^2) 0 (Set.Iic (t1 + δ/2)) (t1 + δ/2) := hl1.hasDerivWithinAt
                have hl3 : ψ =ᶠ[𝓝[Set.Iic (t1 + δ/2)] (t1 + δ/2)] (fun t => (1 - ((t - t1)/(δ/2))^2)^2) := by
                  have mem_nhds : Metric.ball (t1 + δ/2) (δ/2) ∩ Set.Iic (t1 + δ/2) ∈ 𝓝[Set.Iic (t1 + δ/2)] (t1 + δ/2) := by
                    refine Filter.inter_mem ?_ self_mem_nhdsWithin
                    exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
                  refine Filter.mem_of_superset mem_nhds ?_
                  intro x hx
                  rcases hx with ⟨hx_ball, hx_ci⟩
                  rw [Metric.mem_ball, Real.dist_eq] at hx_ball
                  have dist_lt : |x - (t1 + δ/2)| < δ/2 := hx_ball
                  rw [abs_lt] at dist_lt
                  have x_le : x ≤ t1 + δ/2 := hx_ci
                  have hx_lower : x > t1 - δ / 2 := by
                    linarith [dist_lt.1]
                  rw [ψ_def]
                  by_cases h : x ≥ t1 + δ/2
                  · -- Case 1: x = t1 + δ/2.
                    have x_eq : x = t1 + δ/2 := by linarith
                    simp [x_eq]
                    field_simp
                    norm_num
                  · -- Case 2: x < t1 + δ/2.
                    have x_lt_t1 : x > t1 := by linarith [dist_lt.1]
                    have not_ge : ¬x ≥ t1 + δ/2 := by linarith
                    simp [ h]
                    intro
                    linarith
                have hl4 : ψ (t1 + δ/2) = (fun t => (1 - ((t - t1)/(δ/2))^2)^2) (t1 + δ/2) := by
                  simp [ψ_def]
                  field_simp
                  norm_num
                exact hl2.congr_of_eventuallyEq hl3 hl4
              have right_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Ici (t1 + δ/2)) (t1 + δ/2) := by
                have hr1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (t1 + δ/2) := hasDerivAt_const (t1 + δ/2) (0 : ℝ)
                have hr2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici (t1 + δ/2)) (t1 + δ/2) := hr1.hasDerivWithinAt
                have hr3 : ∀ x ∈ Set.Ici (t1 + δ/2), ψ x = 0 := by
                  intro x hx
                  simp [ψ_def]
                  intro ht1 ht2
                  exfalso
                  have : x ≥ t1 + δ/2 := hx
                  linarith
                have hr4 : ψ (t1 + δ/2) = (0 : ℝ) := by
                  simp [ψ_def]
                exact hr2.congr hr3 hr4
              have hr5 : HasDerivAt ψ 0 (t1 + δ/2) := by
                have h_union : HasDerivWithinAt ψ 0 (Set.Iic (t1 + δ/2) ∪ Set.Ici (t1 + δ/2)) (t1 + δ/2) := HasDerivWithinAt.union left_deriv right_deriv
                have h_univ : Set.Iic (t1 + δ/2) ∪ Set.Ici (t1 + δ/2) = Set.univ := by
                  ext x
                  simp
                rw [h_univ] at h_union
                rwa [hasDerivWithinAt_univ] at h_union
              rw [hr5.deriv]
            simp [h3_right, h_right_deriv]
        · -- Subcase 3b: interior of the open interval.
          have : t1 - δ/2 < t ∧ t < t1 + δ/2 := by
            have left_lt : t1 - δ/2 < t := by
              by_cases h : t1 - δ/2 < t
              · exact h
              ·
                have upper_bound : t ≤ t1 - δ/2 := by linarith
                have lower_bound : t ≥ t1 - δ/2 := by
                  rw [not_lt] at h1
                  exact h1
                have eq : t = t1 - δ/2 := by linarith
                exfalso
                exact h3 (Or.inl eq)
            have right_lt : t < t1 + δ/2 := by
              by_cases h : t < t1 + δ/2
              · exact h
              ·
                have ge : t ≥ t1 + δ/2 := by linarith
                have le : t ≤ t1 + δ/2 := by
                  rw [not_lt] at h2
                  exact h2
                have eq : t = t1 + δ/2 := by linarith
                exfalso
                exact h3 (Or.inr eq)
            exact ⟨left_lt, right_lt⟩

          have h_nhds : ψ =ᶠ[𝓝 t] (fun t => (1 - ((t - t1)/(δ/2))^2)^2) := by
            refine Metric.eventually_nhds_iff.mpr ⟨min (t - (t1 - δ/2)) (t1 + δ/2 - t), by
                    apply lt_min_iff.mpr; constructor <;> linarith, fun y hy => ?_⟩
            rw [Real.dist_eq] at hy
            have h_min: |y - t| < min (t - (t1 - δ/2)) (t1 + δ/2 - t) := hy
            have h_bounds : |y - t| < t - (t1 - δ/2) ∧ |y - t| < t1 + δ/2 - t := by
              rwa [lt_min_iff] at h_min
            rcases h_bounds with ⟨hy_left, hy_right⟩
            have h1' : ¬y ≤ t1 - δ/2 := by
              intro H
              have h_neq: |y - t| ≥ t - (t1 - δ/2) := by
                have : y - t ≤ - (t - (t1 - δ/2)) := by linarith
                rw [abs_of_nonpos (by linarith : y - t ≤ 0)]
                linarith
              linarith [hy_left, h_neq]
            have h2' : ¬y ≥ t1 + δ/2 := by
              intro H
              have h_neq: |y - t| ≥ t1 + δ/2 - t := by
                have : y - t ≥ t1 + δ/2 - t := by linarith
                rw [abs_of_nonneg (by linarith : 0 ≤ y - t)]
                linarith
              linarith [hy_right, h_neq]
            simp [ψ_def, h1', h2']
          have h_deriv: deriv ψ t = deriv (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) t := h_nhds.deriv_eq
          rw [h_deriv]

          simp [h1, h2, h3]
          simpa using h_inner_deriv
  rw [deriv_eq]
  -- Prove continuity of the derivative after differentiation.
  exact continuous_ψ_test_val_deriv t1 δ hδ

lemma differentiable_ψ_test (t1 δ : ℝ) (hδ : δ > 0) :
  Differentiable ℝ (fun t : ℝ =>
      if t ≤ t1 - δ/2 then 0
      else if t ≥ t1 + δ/2 then 0
      else ((1 - ((t - t1) / (δ/2))^2)^2)) := by
  set ψ : ℝ → ℝ := fun t =>
    if t ≤ t1 - δ/2 then 0
    else if t ≥ t1 + δ/2 then 0
    else ((1 - ((t - t1) / (δ/2))^2)^2)
  with ψ_def
  have h1 : ∀ t, t ≤ t1 - δ/2 → ψ t = 0 := by
    intro t ht
    simp [ψ_def, ht]
  have h2 : ∀ t, t ≥ t1 + δ/2 → ψ t = 0 := by
    intro t ht
    simp [ψ_def, ht]
  have h3 : ∀ t, t ∈ Set.Ioo (t1 - δ/2) (t1 + δ/2) → ψ t = (1 - ((t - t1) / (δ/2))^2)^2 := by
    intro t ht
    rw [Set.mem_Ioo] at ht
    rcases ht with ⟨ht_left, ht_right⟩
    simp [ψ_def, not_le_of_gt ht_left, not_le_of_gt ht_right]
  -- Differentiability on the left interval.
  have diff_left : DifferentiableOn ℝ ψ (Set.Iio (t1 - δ/2)) := by
    refine (differentiableOn_const (c := 0)).congr fun x hx => ?_
    rw [Set.mem_Iio] at hx
    exact h1 x (by linarith)
  -- Differentiability on the right interval.
  have diff_right : DifferentiableOn ℝ ψ (Set.Ioi (t1 + δ/2)) := by
    refine (differentiableOn_const (c := 0)).congr fun x hx => ?_
    rw [Set.mem_Ioi] at hx
    exact h2 x (by linarith)
  -- Differentiability on the middle interval.
  have diff_mid : DifferentiableOn ℝ ψ (Set.Ioo (t1 - δ/2) (t1 + δ/2)) := by
    have poly_diff : DifferentiableOn ℝ (fun t => (1 - ((t - t1) / (δ/2))^2)^2) (Set.Ioo (t1 - δ/2) (t1 + δ/2)) := by
      intro x hx
      apply DifferentiableAt.differentiableWithinAt
      have h1' : DifferentiableAt ℝ (fun t => t - t1) x := DifferentiableAt.sub differentiableAt_id (differentiableAt_const t1)
      have h2' : DifferentiableAt ℝ (fun t => ((t - t1) / (δ/2))) x := DifferentiableAt.div_const h1' (δ/2)
      have h3' : DifferentiableAt ℝ (fun t => ((t - t1) / (δ/2)) ^ 2) x := DifferentiableAt.pow h2' (n := 2)
      have h4' : DifferentiableAt ℝ (fun t => 1 - ((t - t1) / (δ/2)) ^ 2) x := DifferentiableAt.const_sub h3' (1 : ℝ)
      exact DifferentiableAt.pow h4' (n := 2)
    refine poly_diff.congr h3
  -- Differentiability at t1 - δ/2.
  have h4_left_bound : DifferentiableAt ℝ ψ (t1 - δ/2) := by
    have left_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Iic (t1 - δ/2)) (t1 - δ/2) := by
      have hl1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (t1 - δ/2) := hasDerivAt_const (t1 - δ/2) (0 : ℝ)
      have hl2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic (t1 - δ/2)) (t1 - δ/2) := hl1.hasDerivWithinAt
      have hl3: ∀ x ∈ Set.Iic (t1 - δ/2), ψ x = 0 := by
        intro x hx
        simp [ψ_def]
        intro ht1 ht2
        exfalso
        have : x ≤ t1 - δ/2 := hx
        linarith
      have hl4 : ψ (t1 - δ/2) = (0 : ℝ) := by
        simp [ψ_def]
      exact hl2.congr hl3 hl4
    have right_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Ici (t1 - δ/2)) (t1 - δ/2) := by
      have hr1: HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) 0 (t1 - δ/2) := by
        have h_inner_hasderiv : HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) (-4 * ((t1 - δ / 2) - t1) * (1 - (((t1 - δ / 2) - t1)/(δ/2))^2) / ((δ/2)^2)) (t1 - δ / 2) := by
          have h1: HasDerivAt (fun t => t - t1) 1 (t1 - δ / 2) := by
            simpa using (hasDerivAt_id (t1 - δ / 2)).sub_const t1
          have h2: HasDerivAt (fun t => (t - t1) / (δ / 2)) (1 / (δ / 2)) (t1 - δ / 2) := by
            simpa using h1.div_const (δ / 2)
          have h3: HasDerivAt (fun t => ((t - t1) / (δ / 2)) ^ 2) (2 * (((t1 - δ / 2) - t1) / (δ / 2)) * (1 / (δ / 2))) (t1 - δ / 2) := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h2.fun_pow 2
          have h4: HasDerivAt (fun t => 1 - ((t - t1) / (δ / 2)) ^ 2) (-(2 * (((t1 - δ / 2) - t1) / (δ / 2)) * (1 / (δ / 2)))) (t1 - δ / 2) := by
            simpa using h3.const_sub 1
          have h5: HasDerivAt (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) (2 * (1 - (((t1 - δ / 2) - t1) / (δ / 2)) ^ 2) * (-(2 * (((t1 - δ / 2) - t1) / (δ / 2)) * (1 / (δ / 2))))) (t1 - δ / 2) := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h4.fun_pow 2
          have h6: 2 * (1 - (((t1 - δ / 2) - t1) / (δ / 2)) ^ 2) * (-(2 * (((t1 - δ / 2) - t1) / (δ / 2)) * (1 / (δ / 2)))) =
                -4 * ((t1 - δ / 2) - t1) * (1 - (((t1 - δ / 2) - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) := by
            field_simp [show δ/2 ≠ 0 from by linarith [hδ] ]
            ring
          rw [h6] at h5
          exact h5
        have : -4 * ((t1 - δ/2) - t1) * (1 - (((t1 - δ/2) - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) = 0 := by
          field_simp
          ring
        rwa [this] at h_inner_hasderiv
      have hr2 : HasDerivWithinAt (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) 0 (Set.Ici (t1 - δ/2)) (t1 - δ/2) := hr1.hasDerivWithinAt
      have hr3 : ψ =ᶠ[𝓝[Set.Ici (t1 - δ/2)] (t1 - δ/2)] (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) := by
        have mem_nhds : Metric.ball (t1 - δ/2) (δ/2) ∩ Set.Ici (t1 - δ/2) ∈ 𝓝[Set.Ici (t1 - δ/2)] (t1 - δ/2) := by
          refine Filter.inter_mem ?_ self_mem_nhdsWithin
          exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
        refine Filter.mem_of_superset mem_nhds ?_
        intro x hx
        rcases hx with ⟨hx_ball, hx_ci⟩
        rw [Metric.mem_ball, Real.dist_eq] at hx_ball
        have dist_lt : |x - (t1 - δ/2)| < δ/2 := hx_ball
        rw [abs_lt] at dist_lt
        have x_ge : x ≥ t1 - δ/2 := hx_ci
        by_cases h : x ≤ t1 - δ/2
        · -- Case 1: x = t1 - δ/2.
          have x_eq : x = t1 - δ/2 := by linarith
          simp [x_eq, ψ_def]
          field_simp
          ring
        · -- Case 2: x > t1 - δ/2.
          have x_lt_t1 : x < t1 := by linarith [dist_lt.2]
          have not_ge : ¬x ≥ t1 + δ/2 := by linarith
          simp [ψ_def, h, not_ge]
      have hr4 : ψ (t1 - δ/2) = (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) (t1 - δ/2) := by
          simp [ψ_def]
          field_simp
          ring
      exact hr2.congr_of_eventuallyEq hr3 hr4
    have hr5: HasDerivAt ψ 0 (t1 - δ/2) := by
      have h_union : HasDerivWithinAt ψ 0 (Set.Iic (t1 - δ/2) ∪ Set.Ici (t1 - δ/2)) (t1 - δ/2) := HasDerivWithinAt.union left_deriv right_deriv
      have h_univ : Set.Iic (t1 - δ/2) ∪ Set.Ici (t1 - δ/2) = Set.univ := by
        ext x
        simp
      rw [h_univ] at h_union
      rwa [hasDerivWithinAt_univ] at h_union
    exact hr5.differentiableAt
  -- At t1 + δ/2.
  have h5_right_bound : DifferentiableAt ℝ ψ (t1 + δ/2) := by
    have left_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Iic (t1 + δ/2)) (t1 + δ/2) := by
      have hl1 : HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) 0 (t1 + δ/2) := by
        have h_inner_hasderiv : HasDerivAt (fun t : ℝ => (1 - ((t - t1)/(δ/2))^2)^2) (-4 * ((t1 + δ/2) - t1) * (1 - (((t1 + δ/2) - t1)/(δ/2))^2) / ((δ/2)^2)) (t1 + δ/2) := by
          have h1: HasDerivAt (fun t => t - t1) 1 (t1 + δ/2) := by
            simpa using (hasDerivAt_id (t1 + δ / 2)).sub_const t1
          have h2: HasDerivAt (fun t => (t - t1) / (δ / 2)) (1 / (δ / 2)) (t1 + δ/2) := by
            simpa using h1.div_const (δ / 2)
          have h3: HasDerivAt (fun t => ((t - t1) / (δ / 2)) ^ 2) (2 * (((t1 + δ/2) - t1) / (δ / 2)) * (1 / (δ / 2))) (t1 + δ/2) := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h2.fun_pow 2
          have h4: HasDerivAt (fun t => 1 - ((t - t1) / (δ / 2)) ^ 2) (-(2 * (((t1 + δ/2) - t1) / (δ / 2)) * (1 / (δ / 2)))) (t1 + δ/2) := by
            simpa using h3.const_sub 1
          have h5: HasDerivAt (fun t => (1 - ((t - t1) / (δ / 2)) ^ 2) ^ 2) (2 * (1 - (((t1 + δ/2) - t1) / (δ / 2)) ^ 2) * (-(2 * (((t1 + δ/2) - t1) / (δ / 2)) * (1 / (δ / 2))))) (t1 + δ/2) := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h4.fun_pow 2
          have h6: 2 * (1 - (((t1 + δ/2) - t1) / (δ / 2)) ^ 2) * (-(2 * (((t1 + δ/2) - t1) / (δ / 2)) * (1 / (δ / 2)))) =
                -4 * ((t1 + δ/2) - t1) * (1 - (((t1 + δ/2) - t1) / (δ / 2)) ^ 2) / ((δ / 2) ^ 2) := by
            field_simp [show δ/2 ≠ 0 from by linarith [hδ] ]
            ring
          rw [h6] at h5
          exact h5
        have deriv_zero : -4 * ((t1 + δ/2) - t1) * (1 - (((t1 + δ/2) - t1)/(δ/2))^2) / ((δ/2)^2) = 0 := by
          field_simp
          ring
        rwa [deriv_zero] at h_inner_hasderiv
      have hl2 : HasDerivWithinAt (fun t => (1 - ((t - t1)/(δ/2))^2)^2) 0 (Set.Iic (t1 + δ/2)) (t1 + δ/2) := hl1.hasDerivWithinAt
      have hl3 : ψ =ᶠ[𝓝[Set.Iic (t1 + δ/2)] (t1 + δ/2)] (fun t => (1 - ((t - t1)/(δ/2))^2)^2) := by
        have mem_nhds : Metric.ball (t1 + δ/2) (δ/2) ∩ Set.Iic (t1 + δ/2) ∈ 𝓝[Set.Iic (t1 + δ/2)] (t1 + δ/2) := by
          refine Filter.inter_mem ?_ self_mem_nhdsWithin
          exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
        refine Filter.mem_of_superset mem_nhds ?_
        intro x hx
        rcases hx with ⟨hx_ball, hx_ci⟩
        rw [Metric.mem_ball, Real.dist_eq] at hx_ball
        have dist_lt : |x - (t1 + δ/2)| < δ/2 := hx_ball
        rw [abs_lt] at dist_lt
        have x_le : x ≤ t1 + δ/2 := hx_ci
        have hx_lower : x > t1 - δ / 2 := by
          linarith [dist_lt.1]
        rw [ψ_def]
        by_cases h : x ≥ t1 + δ/2
        · -- Case 1: x = t1 + δ/2.
          have x_eq : x = t1 + δ/2 := by linarith
          simp [x_eq]
          field_simp
          norm_num
        · -- Case 2: x < t1 + δ/2.
          have x_lt_t1 : x > t1 := by linarith [dist_lt.1]
          have not_ge : ¬x ≥ t1 + δ/2 := by linarith
          simp [ h]
          intro
          linarith
      have hl4 : ψ (t1 + δ/2) = (fun t => (1 - ((t - t1)/(δ/2))^2)^2) (t1 + δ/2) := by
        simp [ψ_def]
        field_simp
        norm_num
      exact hl2.congr_of_eventuallyEq hl3 hl4
    have right_deriv : HasDerivWithinAt ψ (0 : ℝ) (Set.Ici (t1 + δ/2)) (t1 + δ/2) := by
      have hr1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (t1 + δ/2) := hasDerivAt_const (t1 + δ/2) (0 : ℝ)
      have hr2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici (t1 + δ/2)) (t1 + δ/2) := hr1.hasDerivWithinAt
      have hr3 : ∀ x ∈ Set.Ici (t1 + δ/2), ψ x = 0 := by
        intro x hx
        simp [ψ_def]
        intro ht1 ht2
        exfalso
        have : x ≥ t1 + δ/2 := hx
        linarith
      have hr4 : ψ (t1 + δ/2) = (0 : ℝ) := by
        simp [ψ_def]
      exact hr2.congr hr3 hr4
    have hr5 : HasDerivAt ψ 0 (t1 + δ/2) := by
      have h_union : HasDerivWithinAt ψ 0 (Set.Iic (t1 + δ/2) ∪ Set.Ici (t1 + δ/2)) (t1 + δ/2) := HasDerivWithinAt.union left_deriv right_deriv
      have h_univ : Set.Iic (t1 + δ/2) ∪ Set.Ici (t1 + δ/2) = Set.univ := by
        ext x
        simp
      rw [h_univ] at h_union
      rwa [hasDerivWithinAt_univ] at h_union
    exact hr5.differentiableAt

  intro x
  by_cases h : x < t1 - δ/2
  · exact diff_left.differentiableAt (IsOpen.mem_nhds isOpen_Iio h)
  · by_cases h' : x > t1 + δ/2
    · exact diff_right.differentiableAt (IsOpen.mem_nhds isOpen_Ioi h')
    · by_cases h'' : x = t1 - δ / 2
      · rw [h'']; exact h4_left_bound
      · by_cases h''' : x = t1 + δ/2
        · rw [h''']; exact h5_right_bound
        ·
          have hx_in_branch : t1 - δ/2 < x ∧ x < t1 + δ/2 := by
            constructor
            · by_contra! H
              have : x = t1 - δ/2 := by linarith
              exact h'' this
            · by_contra! H
              have : x = t1 + δ/2 := by linarith
              exact h''' this
          rcases hx_in_branch with ⟨hx_left, hx_right⟩
          exact diff_mid.differentiableAt (IsOpen.mem_nhds isOpen_Ioo ⟨hx_left, hx_right⟩)


-- Core theorem: fundamental lemma of the calculus of variations for the simplest variational and optimal control problems.
theorem variation_fundamental_lemma_LT_closed_interval
  (t0 tf : ℝ) (h_t_lt : t0 < tf) (φ : ℝ → ℝ)
  (φ_cont : ContinuousOn φ (Set.Icc t0 tf))
  (h_integral_zero : ∀ (ψ : ℝ → ℝ),
    Continuous ψ → Continuous (deriv ψ) → Differentiable ℝ ψ → (ψ t0 = 0 ∧ ψ tf = 0) →
    ∫ t in t0..tf, φ t * ψ t = 0):
    ∀ t ∈ Set.Icc t0 tf, φ t = 0 := by
  have h_t_le : t0 ≤ tf := le_of_lt h_t_lt

  have h_open : ∀ t ∈ Set.Ioo t0 tf, φ t = 0 := by
    by_cases h : ∀ t ∈ Set.Ioo t0 tf, φ t = 0
    · exact h
    · push Not at h
      rcases h with ⟨t1, ht1, hφ_ne_zero⟩
      have h_cont_at : ContinuousAt φ t1 := by
        have : Set.Ioo t0 tf ∈ 𝓝 t1 := by
          exact IsOpen.mem_nhds isOpen_Ioo ht1
        exact φ_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioo t0 tf, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht1⟩)
      rcases Metric.continuousAt_iff.mp h_cont_at (|φ t1|/2) (by linarith [abs_pos.mpr hφ_ne_zero])
        with ⟨δ1, δ1_pos, hδ1⟩
      have dist_to_boundary_pos : 0 < min (t1 - t0) (tf - t1) := by
        apply lt_min_iff.mpr
        constructor <;> linarith [ht1.1, ht1.2]

      -- Choose δ sufficiently small.
      let δ := min δ1 (min (t1 - t0) (tf - t1))
      have δ_pos : δ > 0 := lt_min_iff.mpr ⟨δ1_pos, dist_to_boundary_pos⟩
      have hδ : ∀ t, dist t t1 < δ → dist (φ t) (φ t1) < |φ t1|/2 := by
        intro t ht
        apply hδ1
        exact lt_of_lt_of_le ht (min_le_left _ _)

      -- Ensure that the neighborhood lies in (t0, tf).
      have hδ_bound : t1 - δ/2 > t0 ∧ t1 + δ/2 < tf := by
        constructor
        · have : δ ≤ t1 - t0 := by
            calc
              δ ≤ min (t1 - t0) (tf - t1) := min_le_right _ _
              _ ≤ t1 - t0 := min_le_left _ _
          linarith
        · have : δ ≤ tf - t1 := by
            calc
              δ ≤ min (t1 - t0) (tf - t1) := min_le_right _ _
              _ ≤ tf - t1 := min_le_right _ _
          linarith

      -- Construct a compactly supported test function.
      let ψ_t : ℝ → ℝ := fun t =>
       if t ≤ t1 - δ/2 then 0
       else if t ≥ t1 + δ/2 then 0
       else ((1 - (((t - t1) / (δ/2)))^2)^2)

      -- Prove continuity of ψ.
      have ψ_cont : Continuous ψ_t :=
        continuous_ψ_test t1 δ δ_pos

      -- Prove continuity of the derivative of ψ.
      have ψ_deriv_cont : Continuous (deriv ψ_t) :=
        continuous_ψ_test_deriv t1 δ δ_pos

      -- Prove differentiability of ψ.
      have ψ_diff : Differentiable ℝ ψ_t :=
        differentiable_ψ_test t1 δ δ_pos

      -- Verify the boundary conditions for ψ.
      have ψ_boundary : ψ_t t0 = 0 ∧ ψ_t tf = 0 := by
        constructor
        · dsimp [ψ_t] at *
          have : t0 ≤ t1 - δ/2 := le_of_lt hδ_bound.left
          simp [ this]
        · dsimp [ψ_t] at *
          have : tf ≥ t1 + δ/2 := by linarith
          simp [ this]

      have ψ_nonzero : ∃ t ∈ Set.Ioo t0 tf, ψ_t t ≠ 0 := by
        refine ⟨t1, ht1, ?_⟩
        simp [ψ_t]
        have : t1 - δ/2 < t1 ∧ t1 < t1 + δ/2 := by
          constructor <;> linarith [δ_pos]
        simp [ δ_pos]

      -- This contradicts the integral hypothesis.
      have h_zero : ∫ t in t0..tf, φ t * ψ_t t = 0 :=
        h_integral_zero ψ_t ψ_cont ψ_deriv_cont ψ_diff ψ_boundary

      by_cases h : φ t1 > 0
      ·
       have pos_on_interval : ∀ t, t ∈ Set.Ioo (t1 - δ/2) (t1 + δ/2) → φ t * ψ_t t > 0 := by
        intro t ht
        have : dist t t1 < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have hφ_bound : dist (φ t) (φ t1) < |φ t1|/2 := hδ t this
        rw [Real.dist_eq, abs_lt] at hφ_bound
        have ⟨hl, hr⟩ := hφ_bound
        have habs : |φ t1| = φ t1 := abs_of_pos h
        have hφ_sign : 0 < φ t := by
          linarith [hl, h]
        have hψ_pos : 0 < ψ_t t := by
          simp [ψ_t, not_le_of_gt ht.1, not_le_of_gt ht.2]
          have h_lt_1: |(t - t1)/(δ/2)| < 1 := by
            rw [abs_lt]
            have h1: - (δ / 2) < t - t1 ∧ t - t1 < δ / 2 := by
              constructor
              · linarith [ht.left]
              · linarith [ht.right]
            have ⟨hl, hr⟩ := h1
            have denom_pos : 0 < δ / 2 := by linarith [δ_pos]
            have h2: -(δ / 2) / (δ / 2) = -1 := by
              rw [neg_div, div_self (ne_of_gt denom_pos)]
            have h3: -(δ / 2) / (δ / 2) = -1 := by
              rw [neg_div, div_self (ne_of_gt denom_pos)]
            have h_div : -1 < (t - t1) / (δ / 2) ∧ (t - t1) / (δ / 2) < 1 := by
              constructor
              · have hl' := (div_lt_div_iff_of_pos_right denom_pos).mpr hl
                rw [h2] at hl'
                exact hl'
              · have hr' := (div_lt_div_iff_of_pos_right denom_pos).mpr hr
                simp [div_self (ne_of_gt denom_pos)] at hr'
                exact hr'
            exact h_div

          have h_bounds : -1 < (t - t1) / (δ / 2) ∧ (t - t1) / (δ / 2) < 1 := abs_lt.mp h_lt_1
          set u := (t - t1) / (δ / 2) with hu
          have hu_abs : |u| < 1 := abs_lt.mpr h_bounds
          by_cases h_abs_zero : |u| = 0
          · -- Case |u| = 0.
            have : u = 0 := by simpa [hu] using (abs_eq_zero.1 h_abs_zero)
            simp [this]
          ·
            have h_lt_one : u^2 < 1 := by
              have h_mul : |u| * |u| < 1 * 1 := by
                have h1 : |u| < 1 := hu_abs
                have h3 : |u| ≤ 1 := le_of_lt h1
                have h2 : (0 : ℝ) ≤ |u| := abs_nonneg u
                have h_pos : 0 < |u| := by
                  have h_ne : 0 ≠ |u| := by
                    exact ne_comm.mp h_abs_zero
                  exact lt_of_le_of_ne h2 h_ne
                exact mul_lt_mul h1 h3 h_pos (by linarith)
              simpa [pow_two] using h_mul
            have h_gt_0 : 1 - u^2 > 0 := by
              have := sub_pos.mpr h_lt_one
              simpa using this
            have h_ne0 : 1 - u^2 ≠ 0 := by linarith
            have h_sq_pos : 0 < (1 - u^2)^2 := by
              exact pow_two_pos_of_ne_zero h_ne0
            exact h_sq_pos
        exact mul_pos hφ_sign hψ_pos

       have h_int_pos : 0 < ∫ t in t0..tf, φ t * ψ_t t := by
        have h_nn : 0 ≤ᶠ[ae volume] (fun t : ℝ => φ t * ψ_t t) := by
          refine MeasureTheory.ae_of_all volume (fun t => ?_)
          by_cases h : t ∈ Set.Icc t0 tf
          ·
            by_cases h' : t ∈ Set.Ioo (t1 - δ/2) (t1 + δ/2)
            · exact (pos_on_interval t h').le
            ·
              simp [ψ_t]
              by_cases h1 : t ≤ t1 - δ/2
              · simp [h1]
              · push Not at h1
                have : t ≥ t1 + δ/2 := by
                  rw [mem_Ioo] at h'
                  push Not at h'
                  exact h' h1
                simp[this]
          · have : ψ_t t = 0 := by
              simp [ψ_t]
              by_cases h1 : t ≤ t1 - δ/2
              · simp [h1]
              · push Not at h1
                have : t ≥ t1 + δ/2 := by
                  by_contra! H
                  have : t ∈ Set.Icc t0 tf := ⟨by linarith, by linarith⟩
                  exact h this
                simp [this]
            simp [this]
        have h_int : IntervalIntegrable (fun t : ℝ => φ t * ψ_t t) volume t0 tf := by
          have : ContinuousOn (fun t : ℝ => φ t * ψ_t t) (Set.uIcc t0 tf) := by
            rw [Set.uIcc_of_le (by linarith)]
            exact ContinuousOn.mul φ_cont ψ_cont.continuousOn
          exact this.intervalIntegrable
        have h_support_pos : 0 < volume (support (fun t : ℝ => φ t * ψ_t t) ∩ Set.Ioc t0 tf) := by
          have : Set.Ioo (t1 - δ/2) (t1 + δ/2) ⊆ support (fun t : ℝ => φ t * ψ_t t) ∩ Set.Ioc t0 tf := by
            intro t ht
            have hpos : φ t * ψ_t t > 0 := pos_on_interval t ht
            have hmem : t ∈ Set.Ioc t0 tf := ⟨by linarith [ht.1], by linarith [ht.2]⟩
            exact ⟨mem_support.mpr (ne_of_gt hpos), hmem⟩
          have h_vol_pos : 0 < volume (Set.Ioo (t1 - δ/2) (t1 + δ/2)) := by
            rw [Real.volume_Ioo]
            have : t1 - δ/2 < t1 + δ/2 := by linarith
            simp [ δ_pos]
          exact h_vol_pos.trans_le (measure_mono this)
        rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae h_nn h_int]
        exact ⟨h_t_lt, h_support_pos⟩
       linarith [h_zero, h_int_pos]

      · push Not at h
        have : φ t1 < 0 := lt_of_le_of_ne h hφ_ne_zero
        have habs : |φ t1| = -φ t1 := abs_of_neg this
        have neg_on_interval : ∀ t, t ∈ Set.Ioo (t1 - δ/2) (t1 + δ/2) → φ t * ψ_t t < 0 := by
          intro t ht
          have : dist t t1 < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.1, ht.2]
          have hφ_bound : dist (φ t) (φ t1) < |φ t1|/2 := hδ t this
          rw [Real.dist_eq, abs_lt] at hφ_bound
          have ⟨hl, hr⟩ := hφ_bound
          have hφ_sign: φ t < 0 := by
            rw [habs] at hφ_bound
            linarith
          have hψ_pos : ψ_t t > 0 := by
            simp [ψ_t, not_le_of_gt ht.1, not_le_of_gt ht.2]
            have : |(t - t1)/(δ/2)| < 1 := by
              rw [abs_lt]
              have h1: - (δ / 2) < t - t1 ∧ t - t1 < δ / 2 := by
               constructor
               · linarith [ht.left]
               · linarith [ht.right]
              have ⟨hl, hr⟩ := h1
              have denom_pos : 0 < δ / 2 := by linarith [δ_pos]
              have h2: -(δ / 2) / (δ / 2) = -1 := by
                rw [neg_div, div_self (ne_of_gt denom_pos)]
              have h3: -(δ / 2) / (δ / 2) = -1 := by
                rw [neg_div, div_self (ne_of_gt denom_pos)]
              have h_div : -1 < (t - t1) / (δ / 2) ∧ (t - t1) / (δ / 2) < 1 := by
               constructor
               · have hl' := (div_lt_div_iff_of_pos_right denom_pos).mpr hl
                 rw [h2] at hl'
                 exact hl'
               · have hr' := (div_lt_div_iff_of_pos_right denom_pos).mpr hr
                 simp [div_self (ne_of_gt denom_pos)] at hr'
                 exact hr'
              exact h_div
            have h_bounds : -1 < (t - t1) / (δ / 2) ∧ (t - t1) / (δ / 2) < 1 := abs_lt.mp this

            set u := (t - t1) / (δ / 2) with hu
            have hu_abs : |u| < 1 := abs_lt.mpr h_bounds
            by_cases h_abs_zero : |u| = 0
            · -- Case |u| = 0.
              have : u = 0 := by simpa [hu] using (abs_eq_zero.1 h_abs_zero)
              simp [this]
            ·
              have h_lt_one : u^2 < 1 := by
                have h_mul : |u| * |u| < 1 * 1 := by
                  have h1 : |u| < 1 := hu_abs
                  have h3 : |u| ≤ 1 := le_of_lt h1
                  have h2 : (0 : ℝ) ≤ |u| := abs_nonneg u
                  have h_pos : 0 < |u| := by
                    have h_ne : 0 ≠ |u| := by
                      exact ne_comm.mp h_abs_zero
                    exact lt_of_le_of_ne h2 h_ne
                  exact mul_lt_mul h1 h3 h_pos (by linarith)
                simpa [pow_two] using h_mul
              have h_gt_0 : 1 - u^2 > 0 := by
                have := sub_pos.mpr h_lt_one
                simpa using this
              have h_ne0 : 1 - u^2 ≠ 0 := by linarith
              have h_sq_pos : 0 < (1 - u^2)^2 := by
                exact pow_two_pos_of_ne_zero h_ne0
              exact h_sq_pos
          exact mul_neg_of_neg_of_pos hφ_sign hψ_pos

        have h_int_neg : ∫ t in t0..tf, φ t * ψ_t t < 0 := by
          have : 0 < ∫ t in t0..tf, - (φ t * ψ_t t) := by
            have h_nn : 0 ≤ᶠ[ae volume] (fun t : ℝ => - (φ t * ψ_t t)) := by
              refine MeasureTheory.ae_of_all volume fun t => ?_
              by_cases h : t ∈ Set.Icc t0 tf
              · have : φ t * ψ_t t ≤ 0 := by
                  by_cases h' : t ∈ Set.Ioo (t1 - δ/2) (t1 + δ/2)
                  · linarith [neg_on_interval t h']
                  ·
                    simp [ψ_t]
                    by_cases h'' : t ≤ t1 - δ/2
                    · simp [h'']
                    · push Not at h''
                      have : t ≥ t1 + δ/2 := by
                        rw [mem_Ioo] at h'
                        push Not at h'
                        exact h' h''
                      simp [this]
                have := neg_nonneg.mpr this
                exact this
              · simp [ψ_t]
                by_cases h' : t ≤ t1 - δ/2
                · simp [h']
                · push Not at h'
                  have : t ≥ t1 + δ/2 := by
                   by_contra! H
                   have : t ∈ Set.Icc t0 tf := ⟨by linarith, by linarith⟩
                   exact h this
                  simp [this]

            have h_int : IntervalIntegrable (fun t : ℝ => - (φ t * ψ_t t)) volume t0 tf := by
              have h_cont : ContinuousOn (fun t => φ t * ψ_t t) (Set.uIcc t0 tf) := by
                rw [Set.uIcc_of_le h_t_le]
                exact ContinuousOn.mul φ_cont ψ_cont.continuousOn
              have h_int_pos : IntervalIntegrable (fun t => φ t * ψ_t t) volume t0 tf := h_cont.intervalIntegrable
              exact h_int_pos.neg
            have h_support_pos : 0 < volume (support (fun t : ℝ => - (φ t * ψ_t t)) ∩ Set.Ioc t0 tf) := by
              have : Set.Ioo (t1 - δ/2) (t1 + δ/2) ⊆ support (fun t : ℝ => - (φ t * ψ_t t)) ∩ Set.Ioc t0 tf := by
                intro t ht
                have hneg : φ t * ψ_t t < 0 := neg_on_interval t ht
                have hmem : t ∈ Set.Ioc t0 tf := ⟨by linarith [ht.1], by linarith [ht.2]⟩
                have : - (φ t * ψ_t t) > 0 := by linarith
                exact ⟨mem_support.mpr (by linarith), hmem⟩
              have h_vol_pos : 0 < volume (Set.Ioo (t1 - δ/2) (t1 + δ/2)) := by
                rw [Real.volume_Ioo]
                have : t1 - δ/2 < t1 + δ/2 := by linarith
                simp [ δ_pos]
              exact h_vol_pos.trans_le (measure_mono this)
            have h_pos : 0 < ∫ t in t0..tf, - (φ t * ψ_t t) := by
              rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae h_nn h_int]
              exact ⟨h_t_lt, h_support_pos⟩
            rw [intervalIntegral.integral_neg] at h_pos
            linarith

          rw [intervalIntegral.integral_neg] at this
          linarith
        linarith [h_zero, h_int_neg]

  intro t ht
  rcases ht with ⟨ht_left, ht_right⟩
  by_cases h_in_open : t ∈ Set.Ioo t0 tf
  · exact h_open t h_in_open
  ·
    have h_boundry : t = t0 ∨ t = tf := by
      rcases em (t = t0) with (rfl|h)
      · left; rfl
      · right
        have : t0 < t := by
          have h' : t0 ≠ t := by simpa [ne_comm] using h
          exact lt_of_le_of_ne ht_left h'
        have h_cases := lt_or_eq_of_le ht_right
        have h_not_lt : ¬ t < tf := by
          intro hlt
          exact h_in_open ⟨this, hlt⟩
        exact h_cases.resolve_left h_not_lt
    rcases h_boundry with (h_eq_t0 | h_eq_tf)
    · -- Initial endpoint case: t = t0.
      rw [h_eq_t0]
      -- Extend the interior result to the left endpoint by continuity.
      have h_cont_at : ContinuousWithinAt φ (Set.Icc t0 tf) t0 :=
        φ_cont t0 (by
        constructor
        · exact le_refl t0
        · exact h_t_le)
      -- Construct a sequence approaching t0 from the right.
      have mem_closure : t0 ∈ closure (Set.Ioo t0 tf) := by
        rw [closure_Ioo h_t_lt.ne]
        exact ⟨le_refl t0, h_t_le⟩
      -- Use continuity to show that the value at the endpoint is also zero.
      have h_tend: Filter.Tendsto φ (𝓝[Set.Ioo t0 tf] t0) (𝓝 (φ t0)) :=
        h_cont_at.mono_left (nhdsWithin_mono _ (Set.Ioo_subset_Icc_self))
      have interior_zero : ∀ᶠ s in 𝓝[Set.Ioo t0 tf] t0, φ s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs using h_open s hs
      have h_tend_zero : Filter.Tendsto φ (𝓝[Set.Ioo t0 tf] t0) (𝓝 0) := by
        have : (fun _ => (0 : ℝ)) =ᶠ[𝓝[Set.Ioo t0 tf] t0] φ := by
          filter_upwards [interior_zero] with x hx
          simp [hx]
        exact Filter.Tendsto.congr' this tendsto_const_nhds
      have ne_bot : (𝓝[Set.Ioo t0 tf] t0).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot] at mem_closure
        exact mem_closure
      have h_φ_t0: φ t0 = 0 := tendsto_nhds_unique h_tend h_tend_zero
      exact h_φ_t0
    · -- Terminal endpoint case: t = tf.
      rw [h_eq_tf]
      -- Extend the interior result to the right endpoint by continuity.
      have h_cont_at : ContinuousWithinAt φ (Set.Icc t0 tf) tf :=
        φ_cont tf (by
          constructor
          · exact h_t_le
          · exact le_refl tf)
      -- Construct a sequence approaching tf from the left.
      have mem_closure : tf ∈ closure (Set.Ioo t0 tf) := by
        rw [closure_Ioo h_t_lt.ne]
        exact ⟨h_t_le, le_refl tf⟩
      -- Use continuity to show that the value at the endpoint is also zero.
      have h_tend: Filter.Tendsto φ (𝓝[Set.Ioo t0 tf] tf) (𝓝 (φ tf)) :=
        h_cont_at.mono_left (nhdsWithin_mono _ (Set.Ioo_subset_Icc_self))
      have interior_zero : ∀ᶠ s in 𝓝[Set.Ioo t0 tf] tf, φ s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs using h_open s hs
      -- Construct a limit tending to zero.
      have h_tend_zero : Filter.Tendsto φ (𝓝[Set.Ioo t0 tf] tf) (𝓝 0) := by
        have : (fun _ => (0 : ℝ)) =ᶠ[𝓝[Set.Ioo t0 tf] tf] φ := by
          filter_upwards [interior_zero] with x hx
          simp [hx]
        exact Filter.Tendsto.congr' this tendsto_const_nhds
      -- Prove that the filter is nontrivial.
      have ne_bot : (𝓝[Set.Ioo t0 tf] tf).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot] at mem_closure
        exact mem_closure
      have h_eq_zero : φ tf = 0 := tendsto_nhds_unique h_tend h_tend_zero
      exact h_eq_zero

theorem F1_Samplest_Variation_Euler_Lagrange_equation_LT_closd_interval (g : (Fin (1 + 1 + 1) → ℝ) → ℝ)
    (x : ℝ → Fin 1 → ℝ) (t0 tf : ℝ)
    (h_t_lt : t0 < tf)
    (x_cont : Continuous x)
    (xdot_cont : Continuous (deriv x))
    (g_cont : Continuous g)
    (g_fderiv_cont : Continuous (fderiv ℝ g))
    (g_diff : ∀ (z : Fin (1 + 1 + 1) → ℝ), DifferentiableAt ℝ g z)
    (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
    (M_bound : ∀ (h : ℝ → Fin 1 → ℝ) (ε t : ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h →
        t ∈ Set.Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
    (integrable_at0 : ∀ (h : ℝ → Fin 1 → ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h → (h t0 = 0 ∧ h tf = 0) →
        IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf)
    (h_stationary : ∀ (h : ℝ → Fin 1 → ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h → (h t0 = 0 ∧ h tf = 0) →
        deriv (fun ε => J_x_add_εh g x h ε t0 tf) 0 = 0)
    (P_cont_on : ContinuousOn (fun t => P g x t) (Set.Icc t0 tf))
    (Q_cont_on : ContinuousOn (fun t => Q g x t) (Set.Icc t0 tf))
    (Q_cont_deriv : ContinuousOn (fun t => deriv (fun t => Q g x t) t) (Set.Icc t0 tf))
    (Q_diff: ∀ t ∈ Set.Ioo t0 tf, DifferentiableAt ℝ (fun t => Q g x t) t)
    (Q_int_deriv : IntervalIntegrable (fun t => deriv (fun t => Q g x t) t) volume t0 tf) :
    ∀ t ∈ Set.Icc t0 tf, F1_EulerLagrange_Equation g x t := by
  have h_t_le : t0 ≤ tf := le_of_lt h_t_lt
  unfold F1_EulerLagrange_Equation
  set φ : ℝ → ℝ := fun t => P g x t - deriv (fun t => Q g x t) t with hφ_def

  have φ_cont : ContinuousOn φ (Set.Icc t0 tf) := by
    rw [hφ_def]
    refine ContinuousOn.sub P_cont_on Q_cont_deriv

  have h_integral_zero : ∀ (ψ : ℝ → ℝ),
      Continuous ψ →
      Continuous (deriv ψ) →
      Differentiable ℝ ψ →
      (ψ t0 = 0 ∧ ψ tf = 0) →
      ∫ t in t0..tf, φ t * ψ t = 0 := by
    intro ψ ψ_cont ψ_deriv_cont ψ_diff ψ_boundary
    let h_vec : ℝ → Fin 1 → ℝ := fun t _ => ψ t

    have h_vec_cont : Continuous h_vec := by
      rw [continuous_pi_iff]
      intro i
      simp [h_vec]
      exact ψ_cont
    have h_vec_diff : Differentiable ℝ h_vec := by
      refine differentiable_pi.mpr fun i => ?_
      simp [h_vec]
      exact ψ_diff
    have deriv_compt_eq : ∀ t i, deriv h_vec t i = deriv ψ t := by
      intro t i
      rw [deriv_pi]
      simp [h_vec] at ⊢
      simpa using ψ_diff.differentiableAt
    have h_vec_deriv_cont : Continuous (deriv h_vec) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      refine continuousAt_pi.mpr fun i => ?_
      have : (fun y => deriv h_vec y i) = deriv ψ := by
        ext t
        exact deriv_compt_eq t i
      rw [this]
      exact ψ_deriv_cont.continuousAt
    have h_vec_boundary : h_vec t0 = 0 ∧ h_vec tf = 0 := by
      constructor <;> ext i <;> simp [h_vec, ψ_boundary.left, ψ_boundary.right]
    have stationary_h_vec : deriv (fun ε => J_x_add_εh g x h_vec ε t0 tf) 0 = 0 :=
      h_stationary h_vec h_vec_cont h_vec_deriv_cont h_vec_diff h_vec_boundary
    have M_bound_vec : ∀ (ε t : ℝ), t ∈ Set.Icc t0 tf → ‖F'_fun g x h_vec ε t‖ ≤ M t := by
      intro ε t ht
      exact M_bound h_vec ε t h_vec_cont h_vec_deriv_cont h_vec_diff ht
    have integrable_at0_vec : IntervalIntegrable (fun t => F_fun g x h_vec 0 t) volume t0 tf :=
      integrable_at0 h_vec h_vec_cont h_vec_deriv_cont h_vec_diff h_vec_boundary
    have h1_vec : ∫ t in t0..tf, F'_fun g x h_vec 0 t = 0 :=
      F1_F'_fun_integral_at_zero_eq_zero g x h_vec h_t_le x_cont h_vec_cont xdot_cont h_vec_deriv_cont
      g_cont g_fderiv_cont g_diff M M_int M_bound_vec integrable_at0_vec stationary_h_vec
    have h2_vec : ∀ t, F'_fun g x h_vec 0 t = P g x t * ψ t + Q g x t * deriv ψ t := by
      intro t
      have : F'_fun g x h_vec 0 t = P g x t * (h_vec t ⟨0, by decide⟩) + Q g x t * deriv (fun t => h_vec t ⟨0, by decide⟩) t :=
      F1_F'_fun_expand_pointwise g x h_vec t (h_vec_diff t)
      simp [h_vec] at this
      exact this
    have h3_vec : ∫ t in t0..tf, F'_fun g x h_vec 0 t =
                  ∫ t in t0..tf, (P g x t * ψ t + Q g x t * deriv ψ t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [h2_vec t]
    rw [h3_vec] at h1_vec
    have h4_vec : ∫ t in t0..tf, (P g x t * ψ t + Q g x t * deriv ψ t) =
                  ∫ t in t0..tf, (P g x t - deriv (fun t => Q g x t) t) * ψ t := by
      refine F1_integral_by_parts g x h_vec h_t_le h_vec_boundary P_cont_on Q_cont_on ?_ ?_ Q_diff ?_ Q_int_deriv
      ·
        have h_vec_cont_on : ContinuousOn (fun t => h_vec t ⟨0, by decide⟩) (Set.Icc t0 tf) := by
          intro t ht
          refine ContinuousAt.continuousWithinAt ?_
          show ContinuousAt (fun t' => ψ t') t
          exact ψ_cont.continuousAt
        exact h_vec_cont_on
      ·
        have h_vec_deriv_cont_on : ContinuousOn (fun t => deriv (fun t => h_vec t ⟨0, by decide⟩) t) (Set.Icc t0 tf) := by
          intro t ht
          refine ContinuousAt.continuousWithinAt ?_
          have : ContinuousAt (deriv ψ) t := ψ_deriv_cont.continuousAt
          have deriv_eq : deriv (fun t' => h_vec t' ⟨0, by decide⟩) = deriv ψ := by
            ext t'
            simp [h_vec]
          rw [deriv_eq]
          exact this
        exact h_vec_deriv_cont_on
      ·
        have h_vec_diff_at : ∀ t ∈ Set.Ioo t0 tf, DifferentiableAt ℝ (fun t => h_vec t ⟨0, by decide⟩) t := by
          intro t ht
          simp [h_vec]
          exact ψ_diff.differentiableAt
        exact h_vec_diff_at
    rw [h4_vec] at h1_vec
    rw [hφ_def]
    exact h1_vec

  -- Apply the fundamental lemma to obtain the result on the open interval.
  have h_open_interval : ∀ t ∈ Set.Icc t0 tf, φ t = 0 :=
    variation_fundamental_lemma_LT_closed_interval t0 tf h_t_lt φ φ_cont h_integral_zero

  rw[hφ_def] at h_open_interval
  exact h_open_interval


-- ---------------- End of one-dimensional variational analysis ----------------

-- 1. Define and expand the perturbed functional J(x+εh).
-- Standard form of the functional J.
def Fn_J_x_add_εh (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (ε : ℝ) (t0 tf :ℝ):=
  ∫ t in t0..tf, F_fun g x h ε t

-- Fréchet form of the variation of J.
noncomputable def Fn_J'_x_add_εh (g : (Fin (n + n + 1) → ℝ) → ℝ)
    (x h : ℝ → Fin n → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in t0..tf, F'_fun g x h ε t

noncomputable def Fn_J_x_at_0 (g : (Fin (n + n + 1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (t0 tf : ℝ) : ℝ :=
  ∫ t in t0..tf, g (xdxt x t)

-- Gâteaux derivative: derivative of J(x) = ∫_{t0}^{tf} g(xdxt x t) dt at x along h.
-- This directional derivative describes the rate of change of the functional in a specified direction.
noncomputable def Fn_J'_x_at_0 (g : (Fin (n + n + 1) → ℝ) → ℝ)
    (x h : ℝ → Fin n → ℝ) (t0 tf : ℝ) : ℝ :=
  ∫ t in t0..tf, F'_fun g x h 0 t

-- Fréchet derivative: the linear derivative of g at xdxt x t.
-- It represents the best first-order linear approximation of the function at that point.
def Fn_g'_x_at_0 (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) :
    (Fin (n + n + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ g (xdxt x t)

-- 2. For fixed t, ε ↦ F(ε,t) has derivative F'_fun g x h 0 t at ε=0.

-- 3. Use dominated convergence for differentiation under the integral with respect to ε.
-- Prove Fn_F_fun_integral_hasDerivAt_at_zero.

theorem Fn_three_fpasteFin_xdxt_at_h_continuous (x h : ℝ → Fin n → ℝ) (ε : ℝ)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous fun t => deriv x t)
  (hdot_cont : Continuous fun t => deriv h t) :
    Continuous (@Three_fpasteFin ℝ ℝ n n 1 (fun t => x t + ε • h t) (fun t => deriv x t + ε • deriv h t) (fun t _ => t)) := by
  refine continuous_pi fun i => ?_
  unfold Three_fpasteFin funmap_Three
  unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
  split_ifs with h1 h2
  · -- Case 1: h1 and h2 both hold (i < 1).
    exact continuous_apply (⟨i.val, h2⟩ : Fin n) |>.comp
      (Continuous.add x_cont
        ((continuous_const : Continuous (fun _ : ℝ => ε)).smul h_cont))
  · -- Case 2: h1 holds but h2 does not (1 ≤ i < 2).
    have h_bound : i.val - n < n := by
      have : i.val < n+n := h1
      have : n ≤ i.val := Nat.le_of_not_lt h2
      omega
    exact continuous_apply (⟨i.val - n, h_bound⟩ : Fin n) |>.comp
      (Continuous.add xdot_cont
        ((continuous_const : Continuous (fun _ : ℝ => ε)).smul hdot_cont))
  · -- Case 3: h1 does not hold (i ≥ 2).
    have h_bound : i.val - (n + n) < 1 := by
      have : i.val < (n + n + 1) := i.2
      have : n + n ≤ i.val := Nat.le_of_not_lt h1
      omega
    exact continuous_id

theorem Fn_three_fpasteFin_h_continuous (h : ℝ → Fin n → ℝ)
  (h_cont : Continuous h)
  (hdot_cont : Continuous fun t => deriv h t):
   Continuous (@Three_fpasteFin ℝ ℝ n n 1 h (deriv h) (fun _ _ => 0)) := by
    refine continuous_pi fun i => ?_
    unfold Three_fpasteFin funmap_Three
    unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
    split_ifs with h1 h2
    · -- Case 1: i < 1.
      exact continuous_apply (⟨i.val, h2⟩ : Fin n) |>.comp h_cont
    · -- Case 2: 1 ≤ i < 2.
      have h_bound : i.val - n < n := by
        have : i.val < (n + n) := h1
        have : n ≤ i.val := Nat.le_of_not_lt h2
        omega
      exact continuous_apply (⟨i.val - n, h_bound⟩ : Fin n) |>.comp hdot_cont
    · -- Case 3: i ≥ 2.
      have h_bound : i.val - (n + n) < 1 := by
        have : i.val < (n + n + 1) := i.2
        have : n + n ≤ i.val := Nat.le_of_not_lt h1
        omega
      exact continuous_const

/-- For ε near 0, t ↦ F_fun ε t is strongly measurable on the interval. -/
lemma Fn_fun_aestronglyMeasurable_near_zero
 (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ)
 (x_cont : Continuous x) (h_cont : Continuous h)
 (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
 (g_cont : Continuous g):
  ∀ᶠ (ε : ℝ) in 𝓝 (0 : ℝ),
    AEStronglyMeasurable (fun t => F_fun g x h ε t) (volume.restrict (Icc t0 tf)) := by
  apply Filter.Eventually.of_forall
  intro ε
  unfold F_fun xdxt_at_h
  have h_xdxt_cont : Continuous (xdxt_at_h x h ε) := by
    unfold xdxt_at_h
    exact Fn_three_fpasteFin_xdxt_at_h_continuous x h ε x_cont h_cont xdot_cont hdot_cont
  -- F_fun g x h ε is continuous as a composition of g and xdxt_at_h x h ε.
  have h_F_cont : Continuous (fun t => g (xdxt_at_h x h ε t)) :=
    Continuous.comp g_cont h_xdxt_cont
  -- A continuous function is strongly measurable on a measurable set.
  have h_F_strongly_measurable :
      StronglyMeasurable (fun t => g (xdxt_at_h x h ε t)) :=
    h_F_cont.stronglyMeasurable
  -- Strong measurability implies almost-everywhere strong measurability for any measure.
  have h_F_aestrongly_measurable :
      AEStronglyMeasurable (fun t => g (xdxt_at_h x h ε t)) (volume.restrict (Icc t0 tf)) :=
    h_F_strongly_measurable.aestronglyMeasurable
  simp_rw [xdxt_at_h] at h_F_aestrongly_measurable
  exact h_F_aestrongly_measurable

/-- Strong measurability of F'_fun. -/
lemma Fn_F'_fun_0_aestronglyMeasurable_at0
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_fderiv_cont : Continuous (fderiv ℝ g)):
    AEStronglyMeasurable (fun (t : ℝ) => F'_fun g x h 0 t) (volume.restrict (Icc t0 tf)) := by
  unfold F'_fun
  have h_xdxt_cont : Continuous (xdxt_at_h x h 0) := by
    unfold xdxt_at_h
    exact Fn_three_fpasteFin_xdxt_at_h_continuous x h 0 x_cont h_cont xdot_cont hdot_cont
  have h_fderiv_cont : Continuous (fun t => fderiv ℝ g (xdxt_at_h x h 0 t)) :=
    Continuous.comp g_fderiv_cont h_xdxt_cont
  have h_three_fpaste_cont : Continuous (@Three_fpasteFin ℝ ℝ n n 1 h (deriv h) (fun _ _ => 0)) := by
    exact Fn_three_fpasteFin_h_continuous h h_cont hdot_cont
  have h_F'_cont : Continuous (fun t => (fderiv ℝ g (xdxt_at_h x h 0 t), Three_fpasteFin h (deriv h) (fun _ _ => 0) t)) :=
    Continuous.prodMk h_fderiv_cont h_three_fpaste_cont
  -- Prove continuity of the evaluation map.
  have eval_cont : Continuous fun (p : ((Fin (n + n + 1) → ℝ) →L[ℝ] ℝ) × (Fin (n + n + 1) → ℝ)) => p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    intro ⟨f, x⟩
    -- Use continuity of continuous linear maps.
    have h3 : ContinuousAt f x := f.continuous.continuousAt
    -- Use properties of the product topology.
    have h1 : ContinuousAt (fun (p : ((Fin (n + n + 1) → ℝ) →L[ℝ] ℝ) × (Fin (n + n + 1) → ℝ)) => p.1) ⟨f, x⟩ := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun (p : ((Fin (n + n + 1) → ℝ) →L[ℝ] ℝ) × (Fin (n + n + 1) → ℝ)) => p.2) ⟨f, x⟩ := continuous_snd.continuousAt
    -- Compose continuous functions.
    have h_comp: ContinuousAt (fun (p : ((Fin (n + n + 1) → ℝ) →L[ℝ] ℝ) × (Fin (n + n + 1) → ℝ)) => (p.1, p.2)) (f, x) :=
      ContinuousAt.prodMk (continuous_fst.continuousAt) (continuous_snd.continuousAt)
    -- Specify types explicitly to avoid inference issues.
    have eval_comp: ContinuousAt (fun (p : ((Fin (n + n + 1) → ℝ) →L[ℝ] ℝ) × (Fin (n + n + 1) → ℝ)) => p.1 p.2) (f, x) := f_eval_cont f x
    exact eval_comp
  -- F'_fun is continuous.
  have h_F'_fun_cont : Continuous (fun t => F'_fun g x h 0 t) := by
    exact eval_cont.comp h_F'_cont
  -- A continuous function is strongly measurable on any measurable set.
  have h_F'_fun_stronglyMeasurable : StronglyMeasurable (fun t => F'_fun g x h 0 t) :=
    h_F'_fun_cont.stronglyMeasurable
  -- Strong measurability implies almost-everywhere strong measurability for any measure.
  exact h_F'_fun_stronglyMeasurable.aestronglyMeasurable

lemma Fn_has_deriv_at_xdxt_at_h_general (x h : ℝ → Fin n → ℝ) (ε' t : ℝ) :
    HasDerivAt (fun ε => xdxt_at_h x h ε t) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) ε' := by
  unfold xdxt_at_h
  unfold Three_fpasteFin funmap_Three
  refine hasDerivAt_pi.mpr fun i => ?_
  unfold Three_pasteFin Three_pasteFin_fstsnd_trd pasteFin
  -- Use split_ifs to handle all branches.
  split_ifs with h1 h2
  · -- Case 1: h1 and h2 both hold (i < 1).
    have : HasDerivAt (fun (ε:ℝ) => (x t + ε • h t) ⟨i.val, h2⟩)
                      (h t ⟨i.val, h2⟩) (ε':ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h_linear : HasDerivAt (fun ε : ℝ => ε * h t ⟨i.val, h2⟩) (h t ⟨i.val, h2⟩) ε' := by
        simpa using (hasDerivAt_id (ε' : ℝ)).mul_const (h t ⟨i.val, h2⟩)
      simpa only using h_linear.const_add (x t ⟨i.val, h2⟩)
    exact this
  · -- Case 2: h1 holds but h2 does not (1 ≤ i < 2).
    -- Establish the index bound.
    have h_bound : i.val - n < n := by
      have : i.val < (n + n) := h1
      have : n ≤ i.val := Nat.le_of_not_lt h2
      omega
    -- Derivative of a linear combination: deriv x t + ε • deriv h t.
    have : HasDerivAt (fun (ε:ℝ) => (deriv x t + ε • deriv h t) ⟨i.val - n, h_bound⟩)
                      (deriv h t ⟨i.val - n, h_bound⟩) ε' := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h_linear : HasDerivAt (fun ε : ℝ => ε * deriv h t ⟨i.val - n, h_bound⟩)
                                (deriv h t ⟨i.val - n, h_bound⟩) ε' := by
        simpa using (hasDerivAt_id (ε' : ℝ)).mul_const (deriv h t ⟨i.val - n, h_bound⟩)
      simpa only using h_linear.const_add (deriv x t ⟨i.val - n, h_bound⟩)
    exact this
  · -- Case 3: h1 does not hold (i ≥ (n + n)).
    -- Establish the index bound.
    have h_bound : i.val - (n + n) < 1 := by
      have : i.val < (n + n + 1) := i.2
      have : n + n ≤ i.val := Nat.le_of_not_lt h1
      omega
    -- The derivative of a constant is zero.
    exact hasDerivAt_const ε' t

-- Prove that for almost every t ∈ [t0, tf] and every ε ∈ B(0,1),
-- u ↦ F_fun x h g u t is differentiable at ε with derivative F'_fun_eps ε x h g t.
lemma Fn_has_deriv_at_F_fun_ae (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h: ℝ → Fin n → ℝ)
    (g_diff : ∀ z, DifferentiableAt ℝ g z) :
  ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
    HasDerivAt (fun ε => F_fun g x h ε t) (F'_fun g x h ε t) ε := by
  -- For almost every t ∈ Icc t0 tf and every ε ∈ ball (0 : ℝ) 1.
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
  unfold F_fun F'_fun
  -- Define an auxiliary function.
  let φ : ℝ → Fin (n + n + 1) → ℝ := fun ε => xdxt_at_h x h ε t
  -- Prove differentiability of φ at 0.
  have hφ : HasDerivAt φ (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) ε := by
    unfold φ
    exact Fn_has_deriv_at_xdxt_at_h_general x h ε t
  -- Prove differentiability of g at φ(ε).
  have hg_diff : DifferentiableAt ℝ g (φ ε) := g_diff (φ ε)
  -- Apply the chain rule.
  have chain_rule : HasDerivAt (g ∘ φ) (fderiv ℝ g (φ ε) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t)) ε :=
    HasFDerivAt.comp_hasDerivAt ε hg_diff.hasFDerivAt hφ
  simp only [Function.comp_def] at chain_rule ⊢
  exact chain_rule

theorem Fn_F_fun_integral_hasDerivAt_at_zero
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ)
  (h_t : t0 ≤ tf)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_cont : Continuous g)
  (g_fderiv_cont : Continuous (fderiv ℝ g))
  (g_diff : ∀ z, DifferentiableAt ℝ g z)
  (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
  (M_bound : ∀ ε t, t ∈ Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
  (integrable_at0 : IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf) :
  HasDerivAt (fun ε => ∫ t in t0..tf, F_fun g x h ε t) (∫ t in t0..tf, F'_fun g x h 0 t) 0:= by
  set F : ℝ → ℝ → ℝ := fun ε t => F_fun g x h ε t
  set F' : ℝ → ℝ → ℝ := fun ε t => F'_fun g x h ε t
  have h_int_le : volume.restrict (Ι t0 tf) ≤ volume.restrict (Icc t0 tf) := by
    calc
      volume.restrict (Ι t0 tf) = volume.restrict (Ioc t0 tf) := by rw [uIoc_of_le (by linarith)]
      _ ≤ volume.restrict (Icc t0 tf) := MeasureTheory.Measure.restrict_mono_set volume Ioc_subset_Icc_self
  -- Almost-everywhere strong measurability in a neighborhood.
  have hF_meas :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Icc t0 tf)) :=
    Fn_fun_aestronglyMeasurable_near_zero g x h x_cont h_cont xdot_cont hdot_cont g_cont
  have hF_measI :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Ι t0 tf)) := by
    -- For each ε near 0, transfer measurability from Icc t0 tf to Ι t0 tf.
    filter_upwards [hF_meas] with ε hε
    -- Since Ι t0 tf ⊆ Icc t0 tf, restrict strong measurability to the subset.
    -- Apply monotonicity of measures.
    exact hε.mono_measure h_int_le
  -- Prove integrability of F at ε=0.
  have hF_int : IntervalIntegrable (F 0) volume t0 tf := by
    unfold F
    exact integrable_at0
  -- Almost-everywhere strong measurability of F'_fun.
  have hF'_meas :
    AEStronglyMeasurable (F' (0 : ℝ)) (volume.restrict (Icc t0 tf)) :=
    Fn_F'_fun_0_aestronglyMeasurable_at0 g x h x_cont h_cont xdot_cont hdot_cont g_fderiv_cont
  have hF'_measI :
    AEStronglyMeasurable (F' (0 : ℝ)) (volume.restrict (Ι t0 tf)) := by
    exact hF'_meas.mono_measure h_int_le
  have meas_I : MeasurableSet (Ι t0 tf) := by
    have h_Ieq: Ι t0 tf = Ioc t0 tf := by
     rw [Set.uIoc_of_le h_t]
    rw[h_Ieq]
    simp [measurableSet_Ioc]
  -- Prove almost-everywhere pointwise differentiability.
  have h_diff_ae : ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
    unfold F F'
    exact Fn_has_deriv_at_F_fun_ae g x h g_diff
  have h_diff_aeI : ∀ᵐ t ∂volume.restrict (Ι t0 tf), ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
    exact h_diff_ae_on_Ioc h_t F F' h_diff_ae
  have h_diff_aeI' : ∀ᵐ t ∂volume, t ∈ Ι t0 tf → ∀ ε ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun ε => F ε t) (F' ε t) ε := by
   rwa [ae_restrict_iff' meas_I] at h_diff_aeI
  -- Establish the domination condition.
  have h_bound : ∀ᵐ t ∂volume.restrict (Icc t0 tf), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
    exact M_bound ε t ht
  have h_boundI : ∀ᵐ t ∂volume.restrict (Ι t0 tf), ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
   exact h_bound_ae_on_I h_t F' M h_bound
  have h_boundI' : ∀ᵐ t ∂volume, t ∈ Ι t0 tf → ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε t‖ ≤ M t := by
   rw [ae_restrict_iff' meas_I] at h_boundI
   exact h_boundI
  -- Apply the theorem and extract the derivative conclusion.
  obtain ⟨_, has_deriv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    hF_measI hF_int hF'_measI h_boundI' M_int h_diff_aeI'
  -- Unfold F and F' back into their original expressions.
  unfold F F' at has_deriv
  exact has_deriv


-- 4. Stationarity φ'(0)=0 implies that the integral of F'_fun at zero vanishes.
theorem Fn_F'_fun_integral_at_zero_eq_zero
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ)
  (h_t : t0 ≤ tf)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_cont : Continuous g)
  (g_fderiv_cont : Continuous (fderiv ℝ g))
  (g_diff : ∀ z, DifferentiableAt ℝ g z)
  (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
  (M_bound : ∀ ε t, t ∈ Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
  (integrable_at0 : IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf)
  (stationary : deriv (fun ε => Fn_J_x_add_εh g x h ε t0 tf) (0:ℝ) = (0:ℝ)) :
  ∫ t in t0..tf, F'_fun g x h 0 t = 0 := by
  have h_deriv: HasDerivAt (fun ε => Fn_J_x_add_εh g x h ε t0 tf) (∫ t in t0..tf, F'_fun g x h 0 t) 0 :=
    Fn_F_fun_integral_hasDerivAt_at_zero g x h h_t x_cont h_cont xdot_cont hdot_cont g_cont g_fderiv_cont g_diff M M_int M_bound integrable_at0
  have h_deriv_eq : deriv (fun ε => Fn_J_x_add_εh g x h ε t0 tf) (0:ℝ) = ∫ t in t0..tf, F'_fun g x h 0 t :=  h_deriv.deriv
  rwa [h_deriv_eq] at stationary

-- 5. Expand F'_fun at ε=0 into P(t)h(t)+Q(t)ḣ(t).

-- Family of basis vectors for position components.
def Fn_e_x_basis (k : Fin n) : Fin (n + n + 1) → ℝ :=
  fun i => if i = ⟨k.val, by omega⟩ then 1 else 0
-- Family of basis vectors for velocity components.
def Fn_e_xdot_basis (k : Fin n) : Fin (n + n + 1) → ℝ :=
  fun i => if i = ⟨n + k.val, by omega⟩ then 1 else 0

def Fn_P (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n) : ℝ :=
  (Fn_g'_x_at_0 g x t) (Fn_e_x_basis k)

def Fn_Q (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n) : ℝ :=
  (Fn_g'_x_at_0 g x t) (Fn_e_xdot_basis k)

def Fn_EulerLagrange_Equation (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) (k : Fin n) : Prop :=
  Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t = 0

theorem Fn_F'_fun_expand_pointwise
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ)  (ψ : ℝ → ℝ) (k : Fin n)
  (ψ_diff : Differentiable ℝ ψ):
  F'_fun g x (fun t i => if i = k then ψ t else 0) 0 t = Fn_P g x t k * ψ t + Fn_Q g x t k * (deriv ψ t) := by
  let h_vec_k : ℝ → Fin n → ℝ := fun t i => if i = k then ψ t else 0
  rw [F'_fun]
  have xdxt_at_h_zero : xdxt_at_h x h_vec_k 0 t = xdxt x t := by
    simp [xdxt_at_h, Three_fpasteFin, xdxt]
  rw [xdxt_at_h_zero]
  have three_fpaste_decomposition :
      Three_fpasteFin h_vec_k (deriv h_vec_k) (fun _ _ => 0) t =
      ψ t • Fn_e_x_basis k + deriv ψ  t • Fn_e_xdot_basis k := by
    ext i
    simp [Three_fpasteFin, Fn_e_x_basis, Fn_e_xdot_basis, funmap_Three, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
    -- Split into three cases according to index i.
    by_cases h1 : (i : ℕ) < n
    · have h11 : (i : ℕ) < n + n := by omega
      simp [h1, h_vec_k, h11]
      by_cases h12 : (⟨i, h1⟩ : Fin n) = k
      · subst h12
        simp
        by_cases h13 : i = ⟨n + (i : ℕ), by omega⟩
        · exfalso
          have index_eq := congr_arg Fin.val h13
          simp at index_eq
          omega
        · simp [h13]
      · simp [h12]
        by_cases h13 : i = ⟨n + (i : ℕ), by omega⟩
        · exfalso
          have index_eq := congr_arg Fin.val h13
          simp at index_eq
          omega
        · by_cases h14 : i = ⟨(k : ℕ), by omega⟩
          · -- Derive a contradiction if the indices are equal.
            exfalso
            have index_eq := congr_arg Fin.val h14
            simp at index_eq
            have : (⟨i, h1⟩ : Fin n) = k := Fin.ext index_eq
            contradiction
          · by_cases h15 : i = ⟨n + (k : ℕ), by omega⟩
            · -- Derive a contradiction if the indices are equal.
              exfalso
              have index_eq := congr_arg Fin.val h15
              simp at index_eq
              omega
            · simp [ h14, h15]
    · by_cases h2 : (i : ℕ) < 2*n
      · -- Velocity component.
        simp [h1, h_vec_k]
        by_cases h21 : i = ⟨n + (k : ℕ), by omega⟩
        · simp [h21]
          have deriv_pi_eq : deriv h_vec_k t k = deriv (fun t => h_vec_k t k) t := by
            rw [deriv_pi (h := fun i => ?_)]
            by_cases h4 : i = k
            · subst h4
              simp [h_vec_k]
              exact ψ_diff t
            · simp [h_vec_k, h4]
          have deriv_component_eq  : deriv (fun t => h_vec_k t k) t = deriv ψ t := by
            simp [h_vec_k]
          rw [deriv_pi_eq, deriv_component_eq]
          have : n > 0 := by
            have := k.2
            omega
          simp
          intro
          linarith
        · simp [h21]
          have h21 : (i : ℕ) < n + n := by omega
          simp [h21]
          by_cases h5 : i = ⟨(k : ℕ), by omega⟩
          · -- Derive a contradiction if the indices are equal.
            exfalso
            have index_eq := congr_arg Fin.val h5
            simp at index_eq
            omega
          · simp [h5]
            have h_bound : (i : ℕ) - n < n := by
              have : (i : ℕ) < 2 * n := h2
              omega
            let j : Fin n := ⟨(i : ℕ) - n, h_bound⟩
            have j_ne_k : j ≠ k := by
              intro h
              have : (j : ℕ) = (k : ℕ) := congr_arg Fin.val h
              simp [j] at this
              have h_contra : (i : ℕ) = n + (k : ℕ) := by omega
              have h_upper : n + (k : ℕ) < n + n + 1 := by
                have : (k : ℕ) < n := k.2
                omega
              let ik : Fin (n + n + 1) := ⟨n + (k : ℕ), h_upper⟩
              have h_eq : i = ik := Fin.ext h_contra
              omega
            calc
              deriv (fun t i => if i = k then ψ t else 0) t j = deriv (fun t => if j = k then ψ t else 0) t := by
                rw [deriv_pi]
                intro i'
                by_cases h_eq : i' = k
                · -- If i' = k, the function simplifies to ψ.
                  simp [h_eq]
                  exact ψ_diff t
                · -- If i' ≠ k, the function is constant zero.
                  simp [h_eq]
              _ = deriv (fun _ => (0 : ℝ)) t := by
                simp [j_ne_k]
              _ = 0 := by rw [deriv_const]
      · -- Time component.
        simp [h1]
        have hi : (i : ℕ) = 2 * n := by
          have : (i : ℕ) < n + n + 1 := i.2
          omega
        have not_lt : ¬(i : ℕ) < n + n := by
          rw [hi]
          omega
        simp [not_lt]
        have h31 : i ≠ ⟨(k : ℕ), by omega⟩ := by
          intro h
          have : (i : ℕ) = (k : ℕ) := congr_arg Fin.val h
          rw [hi] at this
          have : (k : ℕ) < n := k.2
          omega
        have h32 : i ≠ ⟨n + (k : ℕ), by omega⟩ := by
          intro h
          have : (i : ℕ) = n + (k : ℕ) := congr_arg Fin.val h
          rw [hi] at this
          have : (k : ℕ) < n := k.2
          omega
        simp [h31, h32]
  rw [three_fpaste_decomposition]
  -- Apply the properties of the linear map.
  simp [ContinuousLinearMap.map_add, smul_eq_mul]
  unfold Fn_P Fn_Q Fn_g'_x_at_0
  ring


-- 6. Integrate the expansion and apply integration by parts to Q*h'.
-- ∫ (P h + Q h') = [Q h]_{t0}^{tf} - ∫ Q' h + ∫ P h = ∫ (P - Q') h + boundary term.
-- Boundary term = Q(tf) h(tf) - Q(t0) h(t0) = 0 since h(t0)=h(tf)=0.
theorem Fn_integral_by_parts
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x : ℝ → Fin n → ℝ) (ψ : ℝ → ℝ)
  (h_t : t0 ≤ tf)
  (cont_P : ∀ k, ContinuousOn (fun t => Fn_P g x t k) (Icc t0 tf))
  (cont_Q : ∀ k, ContinuousOn (fun t => Fn_Q g x t k) (Icc t0 tf))
  (diff_Q : ∀ k, ∀ t ∈ Ioo t0 tf, DifferentiableAt ℝ (fun t => Fn_Q g x t k) t)
  (int_deriv_Q : ∀ k, IntervalIntegrable (fun t => deriv (fun t => Fn_Q g x t k) t) volume t0 tf)
  (ψ_cont : Continuous ψ)
  (ψ_deriv_cont : Continuous (deriv ψ))
  (ψ_diff : Differentiable ℝ ψ)
  (ψ_boundary : ψ t0 = 0 ∧ ψ tf = 0) :
  ∀ k, ∫ t in t0..tf, (Fn_P g x t k * ψ t + Fn_Q g x t k * deriv ψ t) =
        ∫ t in t0..tf, ((Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t) * ψ t) := by
  intro k
  have h_int_eq: ([[t0, tf]] : Set ℝ) = Icc t0 tf := Set.uIcc_of_le h_t

  have cont_Q_interval : ContinuousOn (fun t => Fn_Q g x t k) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_Q k
  have cont_ψ_interval : ContinuousOn ψ ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact ψ_cont.continuousOn
  have cont_deriv_ψ_interval : ContinuousOn (fun t => deriv ψ t) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact ψ_deriv_cont.continuousOn
  -- Prove interval integrability of Q and h.
  have int_Q : IntervalIntegrable (fun t => Fn_Q g x t k) volume t0 tf :=
      cont_Q_interval.intervalIntegrable
  have int_h : IntervalIntegrable (fun t => ψ t) volume t0 tf :=
      cont_ψ_interval.intervalIntegrable
  -- Prove integrability of the two terms separately.
  have h_term1 : IntervalIntegrable (fun t => deriv (fun t => Fn_Q g x t k) t * ψ t) volume t0 tf :=
        IntervalIntegrable.mul_continuousOn (int_deriv_Q k) cont_ψ_interval
  have h_term2 : IntervalIntegrable (fun t => Fn_Q g x t k * deriv ψ t) volume t0 tf :=
        IntervalIntegrable.mul_continuousOn int_Q cont_deriv_ψ_interval
  have hF'_int : IntervalIntegrable (fun t => deriv (fun t => Fn_Q g x t k) t * ψ t + Fn_Q g x t k * deriv ψ t) volume t0 tf := by
    exact h_term1.add h_term2
  -- First show that the integral of Q * deriv_h equals the integral of -(deriv Q) * h.
  have h_int_neg : ∫ t in t0..tf, (Fn_Q g x t k * deriv ψ t) =
            -∫ t in t0..tf, (deriv (fun t => Fn_Q g x t k) t * ψ t) := by
   let F : ℝ → ℝ := fun t => Fn_Q g x t k * ψ t
   have hF_deriv : ∀ t ∈ Ioo t0 tf, HasDerivAt F (deriv (fun t => Fn_Q g x t k) t * ψ t + Fn_Q g x t k * deriv ψ t) t  := by
    intro t ht
    have h_Q : HasDerivAt (fun t => Fn_Q g x t k) (deriv (fun t => Fn_Q g x t k) t) t :=
        (diff_Q k t ht).hasDerivAt
    have h_ψ : HasDerivAt (fun t => ψ t) (deriv ψ t) t := (ψ_diff t).hasDerivAt
    exact HasDerivAt.mul h_Q h_ψ
   have h_cont : ContinuousOn F (Icc t0 tf : Set ℝ) := by
    rw [h_int_eq] at cont_ψ_interval
    exact ContinuousOn.mul (cont_Q k) cont_ψ_interval
   -- If t0 ≤ tf, then [[t0, tf]] = Icc t0 tf.
   have hF_cont : ContinuousOn F ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq] at ⊢ cont_ψ_interval
    exact ContinuousOn.mul (cont_Q k) cont_ψ_interval

   -- Apply the fundamental theorem of calculus.
   have h_fun_thm : ∫ t in t0..tf, (deriv (fun t => Fn_Q g x t k) t * ψ t + Fn_Q g x t k * deriv ψ t) = F tf - F t0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_t h_cont hF_deriv hF'_int
   have hF_t0 : F t0 = 0 := by
      simp [F, ψ_boundary.1]
   have hF_tf : F tf = 0 := by
      simp [F, ψ_boundary.2]
   -- Rewrite the fundamental theorem using the boundary values.
   have h_fun_thm_zero : ∫ t in t0..tf,
      (deriv (fun t => Fn_Q g x t k) t * ψ t + Fn_Q g x t k * deriv ψ t) = 0 := by
    rw [h_fun_thm, hF_t0, hF_tf]
    ring
   -- Split the integral into two terms.
   have h_int_split :
   ∫ t in t0..tf, (deriv (fun t => Fn_Q g x t k) t * ψ t + Fn_Q g x t k * deriv ψ t) =
   (∫ t in t0..tf, (deriv (fun t => Fn_Q g x t k) t * ψ t)) + (∫ t in t0..tf, (Fn_Q g x t k * deriv ψ t)) := by
    refine intervalIntegral.integral_add (by simpa using h_term1) (by simpa using h_term2)
   -- Combine both results.
   rw [h_int_split] at h_fun_thm_zero
  -- Rearrange to obtain the desired equality.
   linarith [h_fun_thm_zero]

  have cont_P_interval : ContinuousOn (fun t => Fn_P g x t k) ([[t0, tf]] : Set ℝ) := by
    rw [h_int_eq]
    exact cont_P k
  have int_P : IntervalIntegrable (fun t => Fn_P g x t k) volume t0 tf :=
      cont_P_interval.intervalIntegrable
  have h_int_P_mul_h :
    IntervalIntegrable (fun t => Fn_P g x t k * ψ t) volume t0 tf :=
    IntervalIntegrable.mul_continuousOn int_P cont_ψ_interval
  -- Split the left-hand side into two terms.
  have h_int_split_all :
   ∫ t in t0..tf, (Fn_P g x t k * ψ t) + Fn_Q g x t k * deriv ψ t =
   (∫ t in t0..tf, Fn_P g x t k * ψ t) + (∫ t in t0..tf, Fn_Q g x t k * deriv ψ t) := by
    exact intervalIntegral.integral_add h_int_P_mul_h h_term2

  rw [h_int_split_all, h_int_neg]
  -- Distribute the negative sign by linearity.
  simp only [←sub_eq_add_neg]

  have h_int_sub_eq : (∫ t in t0..tf, Fn_P g x t k * ψ t) -
                      (∫ t in t0..tf, deriv (fun t => Fn_Q g x t k) t * ψ t) =
                     ∫ t in t0..tf, (Fn_P g x t k * ψ t) - (deriv (fun t => Fn_Q g x t k) t * ψ t) := by
   symm
   refine intervalIntegral.integral_sub (by simpa using h_int_P_mul_h) (by simpa using h_term1)

  have h_int_sub_mul_eq : ∫ t in t0..tf, (Fn_P g x t k * ψ t) - (deriv (fun t => Fn_Q g x t k) t * ψ t) =
                          ∫ t in t0..tf, (Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t) * ψ t := by
   apply intervalIntegral.integral_congr
   intro t ht
   show (Fn_P g x t k * ψ t) - (deriv (fun t => Fn_Q g x t k) t * ψ t) =
        (Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t) * ψ t
   ring
  rw[h_int_sub_eq, h_int_sub_mul_eq]

theorem Fn_Samplest_Variation_Euler_Lagrange_equation_LT_closd_interval
    (g : (Fin (n + n + 1) → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (t0 tf : ℝ)
    (h_t_lt : t0 < tf)
    (x_cont : Continuous x)
    (xdot_cont : Continuous (deriv x))
    (g_cont : Continuous g)
    (g_fderiv_cont : Continuous (fderiv ℝ g))
    (g_diff : ∀ (z : Fin (n + n + 1) → ℝ), DifferentiableAt ℝ g z)
    (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
    (M_bound : ∀ (h : ℝ → Fin n → ℝ) (ε t : ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h →
        t ∈ Set.Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
    (integrable_at0 : ∀ (h : ℝ → Fin n → ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h → (h t0 = 0 ∧ h tf = 0) →
        IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf)
    (h_stationary : ∀ (h : ℝ → Fin n → ℝ),
      Continuous h → Continuous (deriv h) → Differentiable ℝ h → (h t0 = 0 ∧ h tf = 0) →
        deriv (fun ε => Fn_J_x_add_εh g x h ε t0 tf) 0 = 0)
    (P_cont_on : ∀ k, ContinuousOn (fun t => Fn_P g x t k) (Set.Icc t0 tf))
    (Q_cont_on : ∀ k, ContinuousOn (fun t => Fn_Q g x t k) (Set.Icc t0 tf))
    (Q_cont_deriv : ∀ k, ContinuousOn (fun t => deriv (fun t => Fn_Q g x t k) t) (Set.Icc t0 tf))
    (Q_diff: ∀ k, ∀ t ∈ Set.Ioo t0 tf, DifferentiableAt ℝ (fun t => Fn_Q g x t k) t)
    (Q_int_deriv : ∀ k, IntervalIntegrable (fun t => deriv (fun t => Fn_Q g x t k) t) volume t0 tf) :
    ∀ (k : Fin n) (t : ℝ), t ∈ Set.Icc t0 tf → Fn_EulerLagrange_Equation g x t k := by

  intro k t ht
  have h_t_le : t0 ≤ tf := le_of_lt h_t_lt
  unfold Fn_EulerLagrange_Equation
  set φ : ℝ → ℝ := fun t => Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t with hφ_def
  have φ_cont : ContinuousOn φ (Set.Icc t0 tf) := by
      rw [hφ_def]
      refine ContinuousOn.sub (P_cont_on k) (Q_cont_deriv k)

  have h_integral_zero : ∀ (ψ : ℝ → ℝ),
        Continuous ψ →
        Continuous (deriv ψ) →
        Differentiable ℝ ψ →
        (ψ t0 = 0 ∧ ψ tf = 0) →
        ∫ t in t0..tf, φ t * ψ t = 0 := by
      intro ψ ψ_cont ψ_deriv_cont ψ_diff ψ_boundary
      let h_vec_k : ℝ → Fin n → ℝ := fun t i => if i = k then ψ t else 0

      have h_vec_cont : Continuous h_vec_k := by
        rw [continuous_pi_iff]
        intro i
        simp [h_vec_k]
        by_cases h : i = k
        · -- Case 1: i = k.
          subst h
          simpa using ψ_cont
        · -- Case 2: i ≠ k, so the function is identically zero.
          simp [h]
          exact continuous_const
      have h_vec_diff : Differentiable ℝ h_vec_k := by
        refine differentiable_pi.mpr fun i => ?_
        simp [h_vec_k]
        by_cases h : i = k
        · subst h
          simpa using ψ_diff
        · simp [h]
      have h_vec_comp_diff : ∀ (t : ℝ) (i : Fin n), DifferentiableAt ℝ (fun x => h_vec_k x i) t := by
        intro t i
        by_cases h : i = k
        · subst h
          simp [h_vec_k]
          exact ψ_diff t
        · simp [h_vec_k, h]
      have deriv_compt_eq : ∀ t i, deriv (fun t => h_vec_k t i) t = if i = k then deriv ψ t else 0 := by
        intro t i
        by_cases h : i = k
        · subst h
          simp [h_vec_k]
        · simp [h_vec_k, h]
      have hderiv_vec: ∀ (t : ℝ) (i : Fin n), deriv (fun s => h_vec_k s i) t = deriv h_vec_k t i := by
        intro t i
        rw [deriv_pi]
        intro j
        simpa using h_vec_comp_diff t j
      have h_vec_deriv_cont : Continuous (deriv h_vec_k) := by
        refine continuous_iff_continuousAt.mpr fun x => ?_
        refine continuousAt_pi.mpr fun i => ?_
        by_cases h : i = k
        · subst h
          have : ContinuousAt (fun y => deriv h_vec_k y i) x := by
            rw [show (fun y => deriv h_vec_k y i) = deriv ψ from ?_]
            exact ψ_deriv_cont.continuousAt
            have function_equality : (fun y => deriv h_vec_k y i) = deriv ψ := by
              ext y
              calc
                (fun y => deriv h_vec_k y i) y = deriv h_vec_k y i := rfl
                _ = deriv (fun s => h_vec_k s i) y := by rw [hderiv_vec y i]
                _ = if i = i then deriv ψ y else 0 := by rw [deriv_compt_eq y i]
                _ = deriv ψ y := by simp
            exact function_equality
          exact this
        ·
          have : ContinuousAt (fun y => deriv h_vec_k y i) x := by
            rw [show (fun y => deriv h_vec_k y i) = fun _ => 0 from ?_]
            exact continuousAt_const
            have function_equality : (fun y => deriv h_vec_k y i) = fun x => 0 := by
              ext y
              calc
                (fun y => deriv h_vec_k y i) y = deriv h_vec_k y i := rfl
                _ = deriv (fun s => h_vec_k s i) y := by rw [hderiv_vec y i]
                _ = if i = k then deriv ψ y else 0 := by rw [deriv_compt_eq y i]
                _ = 0 := by simp [h]
                _ = (fun x => 0) y := rfl
            exact function_equality
          exact this
      have h_vec_boundary : h_vec_k t0 = 0 ∧ h_vec_k tf = 0 := by
        constructor <;> ext i <;> simp [h_vec_k, ψ_boundary.left, ψ_boundary.right]
      have stationary_h_vec : deriv (fun ε => Fn_J_x_add_εh g x h_vec_k ε t0 tf) 0 = 0 :=
        h_stationary h_vec_k h_vec_cont h_vec_deriv_cont h_vec_diff h_vec_boundary
      have M_bound_vec : ∀ (ε t : ℝ), t ∈ Set.Icc t0 tf → ‖F'_fun g x h_vec_k ε t‖ ≤ M t := by
        intro ε t ht
        exact M_bound h_vec_k ε t h_vec_cont h_vec_deriv_cont h_vec_diff ht
      have integrable_at0_vec : IntervalIntegrable (fun t => F_fun g x h_vec_k 0 t) volume t0 tf :=
        integrable_at0 h_vec_k h_vec_cont h_vec_deriv_cont h_vec_diff h_vec_boundary
      have h1_vec : ∫ t in t0..tf, F'_fun g x h_vec_k 0 t = 0 :=

        Fn_F'_fun_integral_at_zero_eq_zero g x h_vec_k h_t_le x_cont h_vec_cont xdot_cont h_vec_deriv_cont
        g_cont g_fderiv_cont g_diff M M_int M_bound_vec integrable_at0_vec stationary_h_vec
      have h2_vec : ∀ t, F'_fun g x h_vec_k 0 t = Fn_P g x t k * ψ t + Fn_Q g x t k * deriv ψ t := by
        intro t
        have h_exp_pointwise: F'_fun g x h_vec_k 0 t = Fn_P g x t k * (h_vec_k t k) + Fn_Q g x t k * deriv (fun t => h_vec_k t k) t := by
          have h1 : h_vec_k t k = ψ t := by simp [h_vec_k]
          have h2 : deriv (fun t => h_vec_k t k) t = deriv ψ t := by
            have : (fun t => h_vec_k t k) = ψ := by
              ext s
              simp [h_vec_k]
            rw [this]
          rw [h1, h2]
          exact Fn_F'_fun_expand_pointwise g x t ψ k ψ_diff
        simp [h_vec_k] at h_exp_pointwise
        exact h_exp_pointwise
      have h3_vec : ∫ t in t0..tf, F'_fun g x h_vec_k 0 t =
                    ∫ t in t0..tf, (Fn_P g x t k * ψ t + Fn_Q g x t k * deriv ψ t) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [h2_vec t]
      rw [h3_vec] at h1_vec
      have h4_vec : ∫ t in t0..tf, (Fn_P g x t k * ψ t + Fn_Q g x t k * deriv ψ t) =
                    ∫ t in t0..tf, (Fn_P g x t k - deriv (fun t => Fn_Q g x t k) t) * ψ t := by
        refine Fn_integral_by_parts g x ψ h_t_le P_cont_on Q_cont_on Q_diff Q_int_deriv ψ_cont ψ_deriv_cont ψ_diff ψ_boundary k
      rw [h4_vec] at h1_vec
      rw [hφ_def]
      exact h1_vec
  -- Apply the fundamental lemma to obtain the result on the open interval.
  have h_open_interval : ∀ t ∈ Set.Icc t0 tf, φ t = 0 :=
    variation_fundamental_lemma_LT_closed_interval t0 tf h_t_lt φ φ_cont h_integral_zero

  rw[hφ_def] at h_open_interval
  exact h_open_interval t ht

-- ---------------- End of finite-dimensional variational analysis ----------------

def HasGateauxVariation_in_real {n : ℕ} (J : (ℝ → Fin n → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (s : Set ℝ) (J' : ℝ) : Prop :=
  Filter.Tendsto (λ t : ℝ => (J (x + t • h) - J x) / t) (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 J')

def HasGateauxVariation_for_functional (g : (Fin (n + n + 1) → ℝ) → ℝ)
    (x h : ℝ → Fin n → ℝ) (s : Set ℝ) (t0 tf : ℝ) : Prop :=
  Filter.Tendsto (λ t : ℝ => (Fn_J_x_at_0 g (x + t • h) t0 tf - Fn_J_x_at_0 g x t0 tf) / t)
          (𝓝[≠] 0 ⊓ 𝓟 s) (𝓝 (Fn_J'_x_at_0 g x h t0 tf))

lemma xdxt_at_h_eq_xdxt (x h : ℝ → Fin n → ℝ) (t : ℝ)
   (x_smooth : Differentiable ℝ x) (h_smooth : Differentiable ℝ h) :
    xdxt (x + t • h) = xdxt_at_h x h t:= by
  unfold xdxt_at_h xdxt
  congr! 1
  have h1 : (x + t • h) = (fun t_1 => x t_1 + t • h t_1) := by
    ext t_1; simp
  have deriv_eq : deriv (fun t_1 => x t_1 + t • h t_1) = (fun t_1 => deriv x t_1 + t • deriv h t_1) := by
    have hx : Differentiable ℝ fun t_1 => x t_1 := x_smooth
    have hh : Differentiable ℝ fun t_1 => h t_1 := h_smooth
    funext t_1
    have hx_at : DifferentiableAt ℝ (fun u => x u) t_1 := hx t_1
    have hh_at : DifferentiableAt ℝ (fun u => h u) t_1 := hh t_1
    have h_deriv : deriv (fun u => x u + t • h u) t_1 = deriv x t_1 + t • deriv h t_1 := by
      have hth_at : DifferentiableAt ℝ (fun u => t • h u) t_1 := by
        convert hh_at.const_smul t using 1 <;> rfl
      rw [deriv_fun_add hx_at hth_at, deriv_fun_const_smul t hh_at]
    exact h_deriv
  rw[h1, deriv_eq]

lemma xdxt_at_h_zero_eq_xdxt
  (x h : ℝ → Fin n → ℝ) :
  xdxt_at_h x h 0 = xdxt x := by
  unfold xdxt_at_h xdxt
  ext t
  unfold Three_fpasteFin funmap_Three
  congr! 1
  · -- First component: (fun t => x t + 0 • h t) = x.
    ext s
    simp
  · -- Second component: (fun t => deriv x t + 0 • deriv h t) = deriv x.
    ext s
    simp

-- The following results connect three representations in variational calculus: the Gâteaux variation (limit), functional derivative, and integral representation.
-- Theorem 1: implication from the Gâteaux variation to the derivative of the integral.
theorem gateaux_variation_imp_integral_deriv
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (t0 tf : ℝ)
  (h_t : t0 ≤ tf)
  (x_cont : Continuous x) (h_cont : Continuous h)
  (xdot_cont : Continuous (deriv x)) (hdot_cont : Continuous (deriv h))
  (g_cont : Continuous g)
  (g_fderiv_cont : Continuous (fderiv ℝ g))
  (g_diff : ∀ z, DifferentiableAt ℝ g z)
  (x_smooth : Differentiable ℝ x) (h_smooth : Differentiable ℝ h)
  (M : ℝ → ℝ) (M_int : IntervalIntegrable M volume t0 tf)
  (M_bound : ∀ ε t, t ∈ Icc t0 tf → ‖F'_fun g x h ε t‖ ≤ M t)
  (integrable_at0 : IntervalIntegrable (fun t => F_fun g x h 0 t) volume t0 tf):
    HasGateauxVariation_in_real (fun x' => Fn_J_x_at_0 g x' t0 tf) x h Set.univ (Fn_J'_x_at_0 g x h t0 tf) := by
  unfold HasGateauxVariation_in_real

  have func_eq : ∀ t, Fn_J_x_at_0 g (x + t • h) t0 tf = Fn_J_x_add_εh g x h t t0 tf := by
    intro t
    unfold Fn_J_x_at_0 Fn_J_x_add_εh F_fun
    congr! with s
    exact xdxt_at_h_eq_xdxt x h t x_smooth h_smooth
  simp_rw [func_eq]
  have zero_eq : Fn_J_x_add_εh g x h 0 t0 tf = Fn_J_x_at_0 g x t0 tf := by
    unfold Fn_J_x_add_εh Fn_J_x_at_0 F_fun
    congr! with t
    unfold xdxt_at_h xdxt
    simp
  have filter_eq : 𝓝[≠] 0 ⊓ 𝓟 Set.univ = 𝓝[≠] 0 := by simp
  have target_eq :
    Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_at_0 g x t0 tf) / t)
        (𝓝[≠] 0 ⊓ 𝓟 Set.univ) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) =
    Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_add_εh g x h 0 t0 tf) / t)
        (𝓝[≠] 0) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) := by
    rw [zero_eq]
    simp [Filter.principal_univ]
  rw [target_eq]

  have has_deriv_at_integral : HasDerivAt (fun ε => ∫ t in t0..tf, F_fun g x h ε t) (∫ t in t0..tf, F'_fun g x h 0 t) 0 :=
    Fn_F_fun_integral_hasDerivAt_at_zero g x h h_t x_cont h_cont xdot_cont hdot_cont g_cont g_fderiv_cont g_diff M M_int M_bound integrable_at0
  have h_tendsto : Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_add_εh g x h 0 t0 tf) / t)
      (𝓝[≠] 0) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) := by
    unfold Fn_J_x_add_εh Fn_J'_x_at_0
    have h_tendsto_slope : Filter.Tendsto (slope (fun ε => ∫ t in t0..tf, F_fun g x h ε t) 0)
        (𝓝[≠] 0) (𝓝 (∫ t in t0..tf, F'_fun g x h 0 t)) := by
      rw [hasDerivAt_iff_tendsto_slope] at has_deriv_at_integral
      exact has_deriv_at_integral
    have slope_eq :
      (fun t => ((∫ (t₁ : ℝ) in t0..tf, F_fun g x h t t₁) - ∫ (t : ℝ) in t0..tf, F_fun g x h 0 t) / t)
      = slope (fun ε => ∫ (t : ℝ) in t0..tf, F_fun g x h ε t) 0 := by
      funext t
      simp [slope]
      simp [div_eq_mul_inv, mul_comm]
    rw [slope_eq]
    exact h_tendsto_slope
  exact h_tendsto

-- Theorem 2: relationship between Gâteaux and Fréchet derivatives.
-- Fn_J'_x_at_0 g x h t0 tf denotes the Gâteaux derivative; Fn_g'_x_at_0 g x t denotes the Fréchet derivative.
-- The Gâteaux derivative of J at x along h equals the integral of the Fréchet derivative along the path applied to the direction formed by h and its derivative.
-- This is the standard variational relationship: the derivative of the functional is represented by an integral of local derivatives.
theorem gateaux_equals_frechet_integral
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (t0 tf : ℝ) :
    Fn_J'_x_at_0 g x h t0 tf = ∫ t in t0..tf, (Fn_g'_x_at_0 g x t) (Three_fpasteFin h (deriv h) (fun _ _ => 0) t) := by
  unfold Fn_J'_x_at_0 F'_fun Fn_g'_x_at_0
  congr! with t
  unfold xdxt_at_h Three_fpasteFin funmap_Three xdxt
  simp
  ext s
  rfl

-- Theorem 3: equivalence between the Gâteaux variation and the derivative of the integral.
theorem gateaux_variation_eq_integral_deriv
  (g : (Fin (n + n + 1) → ℝ) → ℝ) (x h : ℝ → Fin n → ℝ) (t0 tf : ℝ)
  (x_smooth : Differentiable ℝ x) (h_smooth : Differentiable ℝ h) :
    HasDerivAt (fun ε => ∫ t in t0..tf, F_fun g x h ε t) (∫ t in t0..tf, F'_fun g x h 0 t) 0  ↔
    HasGateauxVariation_in_real (fun x' => Fn_J_x_at_0 g x' t0 tf) x h Set.univ (Fn_J'_x_at_0 g x h t0 tf ) := by

  have func_eq : ∀ t, Fn_J_x_at_0 g (x + t • h) t0 tf = Fn_J_x_add_εh g x h t t0 tf := by
      intro t
      unfold Fn_J_x_at_0 Fn_J_x_add_εh F_fun
      congr! with s
      exact xdxt_at_h_eq_xdxt x h t x_smooth h_smooth
  have zero_eq : Fn_J_x_add_εh g x h 0 t0 tf = Fn_J_x_at_0 g x t0 tf := by
      unfold Fn_J_x_add_εh Fn_J_x_at_0 F_fun
      congr! with t
      unfold xdxt_at_h xdxt
      simp
  have target_eq :
      Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_at_0 g x t0 tf) / t)
        (𝓝[≠] 0 ⊓ 𝓟 Set.univ) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) =
      Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_add_εh g x h 0 t0 tf) / t)
        (𝓝[≠] 0) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) := by
      rw [zero_eq]
      simp [Filter.principal_univ]

  constructor
  · intro has_deriv_at_integral
    unfold HasGateauxVariation_in_real
    simp_rw [func_eq]
    rw [target_eq]
    have h_tendsto : Filter.Tendsto (λ t : ℝ => (Fn_J_x_add_εh g x h t t0 tf - Fn_J_x_add_εh g x h 0 t0 tf) / t)
      (𝓝[≠] 0) (𝓝 (Fn_J'_x_at_0 g x h t0 tf)) := by
      unfold Fn_J_x_add_εh Fn_J'_x_at_0
      have h_tendsto_slope : Filter.Tendsto (slope (fun ε => ∫ t in t0..tf, F_fun g x h ε t) 0)
        (𝓝[≠] 0) (𝓝 (∫ t in t0..tf, F'_fun g x h 0 t)) := by
        rw [hasDerivAt_iff_tendsto_slope] at has_deriv_at_integral
        exact has_deriv_at_integral
      have slope_eq :
      (fun t => ((∫ (t₁ : ℝ) in t0..tf, F_fun g x h t t₁) - ∫ (t : ℝ) in t0..tf, F_fun g x h 0 t) / t)
      = slope (fun ε => ∫ (t : ℝ) in t0..tf, F_fun g x h ε t) 0 := by
        funext t
        simp [slope]
        simp [div_eq_mul_inv, mul_comm]
      rw [slope_eq]
      exact h_tendsto_slope
    exact h_tendsto
  · intro has_gateaux_variation
    unfold HasGateauxVariation_in_real at has_gateaux_variation
    rw [hasDerivAt_iff_tendsto_slope]
    unfold Fn_J_x_at_0 Fn_J'_x_at_0 at has_gateaux_variation
    have slope_eq :
      (fun t => ((∫ (t_1 : ℝ) in t0..tf, F_fun g x h t t_1) - ∫ (t : ℝ) in t0..tf, F_fun g x h 0 t) / t)
      = slope (fun ε => ∫ (t : ℝ) in t0..tf, F_fun g x h ε t) 0 := by
        funext t
        simp [slope]
        simp [div_eq_mul_inv, mul_comm]
    rw [← slope_eq]
    have filter_eq : 𝓝[≠] (0 : ℝ) ⊓ 𝓟 (Set.univ : Set ℝ) = 𝓝[≠] (0 : ℝ) := by simp
    rw [filter_eq] at has_gateaux_variation

    have expr_equiv :
    (fun t => ((∫ (t_1 : ℝ) in t0..tf, F_fun g x h t t_1) - ∫ (t : ℝ) in t0..tf, F_fun g x h 0 t) / t) =
    (fun t => ((fun x' => ∫ (t : ℝ) in t0..tf, g (xdxt x' t)) (x + t • h) - (fun x' => ∫ (t : ℝ) in t0..tf, g (xdxt x' t)) x) / t) := by
      ext t
      simp
      have F_fun_eq1 : ∀ t s, F_fun g x h t s = g (xdxt (x + t • h) s) := by
        intro t s
        unfold F_fun
        congr!
        rw [← xdxt_at_h_eq_xdxt]
        exact x_smooth
        exact h_smooth
      have F_fun_eq2 : ∀ s, F_fun g x h 0 s = g (xdxt x s) := by
        intro s
        unfold F_fun xdxt_at_h xdxt
        simp
      have expr_eq : ∀ t, ((∫ (t₁ : ℝ) in t0..tf, F_fun g x h t t₁) - ∫ (t : ℝ) in t0..tf, F_fun g x h 0 t) / t
                           = ((∫ (t₁ : ℝ) in t0..tf, g (xdxt (x + t • h) t₁)) - ∫ (t : ℝ) in t0..tf, g (xdxt x t)) / t :=
      fun t => by simp [F_fun_eq1]
      rw [expr_eq]
    rw [expr_equiv]
    exact has_gateaux_variation
