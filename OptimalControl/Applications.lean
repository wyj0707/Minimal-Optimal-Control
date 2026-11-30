import Mathlib.Algebra.Polynomial.Roots
import OptimalControl.ThreePasteFin
import OptimalControl.Functional
import OptimalControl.FnSampleVariationProblem
import OptimalControl.LegendreTransformation
import OptimalControl.HamiltonCanonicalEquations
import OptimalControl.MinimalOptimalControl

namespace Applications

open ThreePasteFin Funcational FnSampleVariationProblem LegendreTransformation HamiltonCanonicalEquations MinimalOptimalControl


-- =====================================================================
-- Part I: Instantiate the minimum-jerk problem (n=3, m=1).
-- =====================================================================



-- Define the dynamics f_min_jerk: ẋ = f(x, u, t).
-- The input z is a Fin (3 + 1 + 1) = Fin 5 vector: [x0, x1, x2, u0, t].
-- z 0: position; z 1: velocity; z 2: acceleration; z 3: jerk (control); z 4: time t.
noncomputable def f_min_jerk (x : Fin (3 + 1 + 1) → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i.val = 0 then x ⟨1, by decide⟩      -- The derivative of position is velocity (state 0 differentiates to state 1).
    else if i.val = 1 then x ⟨2, by decide⟩ -- v̇ = a (state 1 differentiates to state 2).
    else x ⟨3, by decide⟩                   -- ȧ = u (state 2 differentiates to control 0).

-- Define the running cost g_min_jerk: 1/2 u^2.
noncomputable def g_min_jerk (x : Fin (3 + 1 + 1) → ℝ) : ℝ := 0.5 * (x ⟨3, by decide⟩) * (x ⟨3, by decide⟩)

lemma contDiff_f_min_jerk : ContDiff ℝ 1 f_min_jerk := by
  apply contDiff_pi.mpr
  intro i
  unfold f_min_jerk
  split
  -- Branch 1 (i.val = 0): prove smoothness of fun z => z ⟨1, ...⟩.
  · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (⟨1, by decide⟩ : Fin (3 + 1 + 1))
  · split
    -- Branch 2 (i.val = 1): the target is fun z => z ⟨2, ...⟩.
    ·  exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (⟨2, by decide⟩ : Fin (3 + 1 + 1))
    -- Branch 3 (otherwise): the target is fun z => z ⟨3, ...⟩.
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (⟨3, by decide⟩ : Fin (3 + 1 + 1))

lemma contDiff_g_min_jerk : ContDiff ℝ 1 g_min_jerk := by
  unfold g_min_jerk
  -- Prove that the coordinate projection z ↦ z_3 is continuously differentiable.
  have h_proj : ContDiff ℝ 1 (fun (z : Fin (3 + 1 + 1) → ℝ) => z ⟨3, by decide⟩) := contDiff_apply (𝕜 := ℝ) (E := ℝ) (⟨3, by decide⟩ : Fin (3 + 1 + 1))
  -- First construct the differentiable function 0.5 * z_3.
  have h_half_proj : ContDiff ℝ 1 (fun (z : Fin (3 + 1 + 1) → ℝ) => (0.5 : ℝ) • z ⟨3, by decide⟩) := h_proj.const_smul (0.5 : ℝ)
  have h_half_proj_mul : ContDiff ℝ 1 (fun (z : Fin (3 + 1 + 1) → ℝ) => 0.5 * z ⟨3, by decide⟩) := by
    simpa only [smul_eq_mul] using h_half_proj
  -- Multiply (0.5 * z_3) by z_3 to obtain the result.
  have h_final := h_half_proj_mul.mul h_proj
  exact h_final

-- =====================================================================
-- Part II: Define the target physical and control equations of the main theorem.
-- =====================================================================

-- Stationary control equation: u = -p_2.
def control_eq_mj (u : ℝ → Fin 1 → ℝ) (p : ℝ → Fin 3 → ℝ) (t : ℝ) : Prop :=
  u t ⟨0, by decide⟩ = - (p t ⟨2, by decide⟩)

-- Costate (adjoint) equations: ṗ_0 = 0, ṗ_1 = -p_0, ṗ_2 = -p_1.
def costate_eq_mj (p : ℝ → Fin 3 → ℝ) (t : ℝ) : Prop :=
  (deriv (fun s' => p s' ⟨0, by decide⟩) t = 0) ∧
  (deriv (fun s' => p s' ⟨1, by decide⟩) t = - (p t ⟨0, by decide⟩)) ∧
  (deriv (fun s' => p s' ⟨2, by decide⟩) t = - (p t ⟨1, by decide⟩))

-- =====================================================================
-- Part III: Core reduction theorem.
-- =====================================================================

-- 1. Partial derivative with respect to u: ∂H/∂u = u + p_2.
lemma eval_grad_H_u' (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) (p : Fin 3 → ℝ) (t : ℝ)
  (hf_smooth : ContDiff ℝ 1 f_min_jerk) (hg_smooth : ContDiff ℝ 1 g_min_jerk) :
  grad_H_u' f_min_jerk g_min_jerk x u p t ⟨0, by decide⟩ = u ⟨0, by decide⟩ + p ⟨2, by decide⟩ := by
  let e_u : Fin (3 + 1 + 1) → ℝ := Fnm_e_um_basis ⟨0, by decide⟩
  set z : Fin (3 + 1 + 1) → ℝ := xut (fun _ => x) (fun _ => u) t with z_def
  let proj3 : (Fin (3+1+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨3, by decide⟩
  -- 1. Evaluate the Fréchet derivative of g along e_u: ∂g/∂u = u.
  have hg : (fderiv ℝ g_min_jerk z) e_u = u ⟨0, by decide⟩ := by
    -- Construct the projection map onto coordinate 3 explicitly.
    let proj3 : (Fin (3+1+1) → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v => v ⟨3, by decide⟩
      map_add' := by simp
      map_smul' := by simp
      cont := by continuity }   -- Linear maps on finite-dimensional spaces are automatically continuous.
    -- The derivative of the projection map is the map itself.
    have h_proj : HasFDerivAt (fun v => v ⟨3, by decide⟩) proj3 z :=
      proj3.hasFDerivAt
    -- Derivative of the square function.
    have h_sq : HasFDerivAt (fun v => (v ⟨3, by decide⟩)^2) ((2 * (z ⟨3, by decide⟩)) • proj3) z := by
      have h_mul : HasFDerivAt (fun v => v ⟨3, by decide⟩ * v ⟨3, by decide⟩) (z ⟨3, by decide⟩ • proj3 + z ⟨3, by decide⟩ • proj3) z :=
        HasFDerivAt.mul h_proj h_proj
      convert h_mul using 1
      · -- Prove (fun v => v 3 ^ 2) = (fun v => v 3 * v 3).
        funext v
        rw [pow_two]
      · -- Show equality of derivatives: (2 * z 3) • proj3 = z 3 • proj3 + z 3 • proj3.
        ext d
        simp only [_root_.add_apply, _root_.smul_apply]
        rw [← two_mul, mul_smul]
        rfl
    have h_g : HasFDerivAt g_min_jerk ((1/2 : ℝ) • (((2 : ℝ) * (z ⟨3, by decide⟩)) • proj3)) z := by
      have h := HasFDerivAt.const_mul h_sq (0.5 : ℝ)
      have hhalf : (0.5 : ℝ) = 1 / 2 := by norm_num
      unfold g_min_jerk
      rw [hhalf] at h ⊢
      simpa only [pow_two, mul_assoc] using h
    -- Simplify the linear map: (1/2) • (2 * c • proj3) = c • proj3.
    have h_simplify : (1/2 : ℝ) • (((2 : ℝ) * (z ⟨3, by decide⟩)) • proj3) = (z ⟨3, by decide⟩) • proj3 := by
      ext d
      simp only [_root_.smul_apply, smul_eq_mul]; ring
    -- Replace the derivative in h_g with its simplified form.
    have h_g' : HasFDerivAt g_min_jerk ((z ⟨3, by decide⟩) • proj3) z := by
      rw [← h_simplify]; exact h_g
    -- Thus fderiv equals this linear map.
    have h_fderiv : fderiv ℝ g_min_jerk z = (z ⟨3, by decide⟩) • proj3 :=
      HasFDerivAt.fderiv h_g'
    calc
      (fderiv ℝ g_min_jerk z) e_u = ((z ⟨3, by decide⟩) • proj3) e_u := by
        rw [h_fderiv]
      _ = (z ⟨3, by decide⟩) * (proj3 e_u) := rfl
      _ = (z ⟨3, by decide⟩) * (e_u ⟨3, by decide⟩) := by rfl
      _ = (u ⟨0, by decide⟩) * 1 := by
        rw [show z ⟨3, by decide⟩ = u ⟨0, by decide⟩ from by simp [z, xut]; rfl,
            show e_u ⟨3, by decide⟩ = 1 from by simp [e_u, Fnm_e_um_basis]]
      _ = u ⟨0, by decide⟩ := by ring
  -- 2. Evaluate the Fréchet derivative of f along e_u: ∂f/∂u = (0, 0, 1).
  have hf : (fderiv ℝ f_min_jerk z) e_u = fun i => if i = ⟨2, by decide⟩ then 1 else 0 := by
    ext i
    -- Define a linear map.
    let L : (Fin (3 + 1 + 1) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := f_min_jerk
        map_add' := by
          intros a b; ext j; fin_cases j <;> simp [f_min_jerk, Pi.add_apply]
        map_smul' := by
          intros c a; ext j; fin_cases j <;> simp [f_min_jerk, Pi.smul_apply]
      }
    -- Convert it to a continuous linear map.
    let CL := L.toContinuousLinearMap
    -- The Fréchet derivative of a continuous linear map is itself.
    have h_fderiv : fderiv ℝ f_min_jerk z = CL := CL.fderiv
    fin_cases i
    · -- Component 0: (f_min_jerk)_0 = z₁, with directional derivative e0₁ = 0.
      rw [h_fderiv]
      simp [e_u]
      rfl
    · -- Component 1: (f_min_jerk)_1 = z₂, with directional derivative e0₂ = 0.
      rw [h_fderiv]
      simp [e_u]
      rfl
    · -- Component 2: (f_min_jerk)_2 = z₃, with directional derivative e0₃.
      rw [h_fderiv]
      simp [e_u]
      rfl
  -- 3. Verify the dimension bound for k = ⟨0, by decide⟩.
  have hk_lt : (⟨0, by decide⟩ : Fin 1).val < 1 := by simp
  -- 4. Apply the gradient expansion formula.
  rw [grad_H_u'_component_eq 3 1 t f_min_jerk g_min_jerk (fun _ => x) (fun _ => u) (fun _ => p) hf_smooth hg_smooth ⟨0, by decide⟩ hk_lt]
  simp
  rw [← z_def]
  have h_eq_basis : Fnm_e_um_basis 0 = e_u := by
    ext i
    simp [Fnm_e_um_basis, e_u]
  rw [h_eq_basis]
  calc
    (fderiv ℝ g_min_jerk z) e_u + ∑ i, p i * (fderiv ℝ f_min_jerk z) e_u i
    = u ⟨0, by decide⟩ + ∑ i, p i * (fderiv ℝ f_min_jerk z) e_u i:= by rw [hg]
    _ = u 0 + ∑ i, p i * (if i = ⟨2, by decide⟩ then 1 else 0) := by rw [hf]; rfl
    _ = u 0 + p ⟨2, by decide⟩ := by simp
    _ = u 0 + p 2 := rfl

-- 2. Partial derivative with respect to position s: ∂H/∂s = 0.
lemma eval_grad_H_s (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) (p : Fin 3 → ℝ) (t : ℝ)
  (hf_smooth : ContDiff ℝ 1 f_min_jerk) (hg_smooth : ContDiff ℝ 1 g_min_jerk):
  grad_H_x' f_min_jerk g_min_jerk x u p t ⟨0, by decide⟩ = 0 := by
  -- 1. Construct the basis vector with 1 at position index 0 and 0 elsewhere.
  let e0 : Fin (3 + 1 + 1) → ℝ := Fnm_e_xn_basis ⟨0, by decide⟩
  let z : Fin (3 + 1 + 1) → ℝ := xut (fun _ => x) (fun _ => u) t
  let proj3 : (Fin (3+1+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨3, by decide⟩
  -- 2. Compute the directional derivative of g_min_jerk along e0.
  have hg : (fderiv ℝ g_min_jerk z) e0 = 0 := by
    have h_g : g_min_jerk = fun w => (1/2) * (proj3 w)^2 := by
      ext w; simp [g_min_jerk, proj3, pow_two]
      ring_nf

    have h_proj_deriv : HasFDerivAt (fun w => proj3 w) proj3 z := by
      apply ContinuousLinearMap.hasFDerivAt
    have h_sq_raw : HasFDerivAt (fun w => proj3 w * proj3 w) (proj3 z • proj3 + proj3 z • proj3) z := HasFDerivAt.mul h_proj_deriv h_proj_deriv
    have h_has_sq : HasFDerivAt (fun w => (proj3 w)^2) ((2 * proj3 z) • proj3) z := by
      convert h_sq_raw using 1
      · funext w; simp [pow_two]
      · simp [two_smul, mul_smul]
    have h_has : HasFDerivAt g_min_jerk ((1/2 : ℝ) • ((2 * proj3 z) • proj3)) z := by
      rw [h_g]
      exact HasFDerivAt.const_mul h_has_sq (1/2 : ℝ)
    have h_simplify : (1/2 : ℝ) • ((2 * proj3 z) • proj3) = proj3 z • proj3 := by
      ext d
      simp only [_root_.smul_apply]
      rw [← smul_smul, smul_smul, mul_comm (1/2 : ℝ) 2]
      have h_cal: (2 * (1 / 2) : ℝ) = 1 := by norm_num
      rw [h_cal, one_smul]
    have h_fderiv : fderiv ℝ g_min_jerk z = proj3 z • proj3 := by
      have h_has' : HasFDerivAt g_min_jerk (proj3 z • proj3) z := by
        rw [h_simplify] at h_has; exact h_has
      exact HasFDerivAt.fderiv h_has'
    rw [h_fderiv]
    simp [e0, Fnm_e_xn_basis, proj3]
  -- 3. Compute the directional derivative of f_min_jerk along e0 (all three components are zero).
  have hf : (fderiv ℝ f_min_jerk z) e0 = 0 := by
    ext i
    -- Define a linear map.
    let L : (Fin (3 + 1 + 1) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := f_min_jerk
        map_add' := by
          intros a b; ext j; fin_cases j <;> simp [f_min_jerk, Pi.add_apply]
        map_smul' := by
          intros c a; ext j; fin_cases j <;> simp [f_min_jerk, Pi.smul_apply]
      }
    -- Convert it to a continuous linear map.
    let CL := L.toContinuousLinearMap
    -- The Fréchet derivative of a continuous linear map is itself.
    have h_fderiv : fderiv ℝ f_min_jerk z = CL := CL.fderiv
    fin_cases i
    · -- Component 0: (f_min_jerk)_0 = z₁, with directional derivative e0₁ = 0.
      rw [h_fderiv]
      simp [e0]
      rfl
    · -- Component 1: (f_min_jerk)_1 = z₂, with directional derivative e0₂ = 0.
      rw [h_fderiv]
      simp [e0]
      rfl
    · -- Component 2: (f_min_jerk)_2 = z₃, with directional derivative e0₃.
      rw [h_fderiv]
      simp [e0]
      rfl
  -- 4. Apply the partial derivative expansion formula.
  have hk_lt : (⟨0, by decide⟩ : Fin (3 + 1 + 1)).val < 3 + 1 + 1 := by norm_num
  rw [grad_H_x'_component_eq 3 1 t f_min_jerk g_min_jerk (fun _ => x) (fun _ => u) (fun _ => p) hf_smooth hg_smooth ⟨0, by decide⟩ hk_lt]
  simp
  -- 5. The remaining sum is zero because every component of hf_vec is zero.
  rw [Finset.sum_eq_zero]
  · have heq : e0 = (fun i => if i = 0 then 1 else 0) := by
      funext i
      simp [e0, Fnm_e_xn_basis]
    rw [heq] at hg
    rw [←hg]
    simp
    rw [show xut (fun _ => x) (fun _ => u) t = z from rfl]
    have h_eq : Fnm_e_xn_basis 0 = e0 := by simp [e0]
    rw [h_eq]
    rw [← heq] at hg
    exact hg
  · intro i _
    simp
    right
    have hz : xut (fun _ => x) (fun _ => u) t = z := rfl
    rw [hz]
    exact congr_fun hf i

-- 3. Partial derivative with respect to velocity v: ∂H/∂v = p_0.
lemma eval_grad_H_v (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) (p : Fin 3 → ℝ) (t : ℝ)
  (hf_smooth : ContDiff ℝ 1 f_min_jerk) (hg_smooth : ContDiff ℝ 1 g_min_jerk) :
  grad_H_x' f_min_jerk g_min_jerk x u p t ⟨1, by decide⟩ = p ⟨0, by decide⟩ := by
  set e1 : Fin (3 + 1 + 1) → ℝ := Fnm_e_xn_basis ⟨1, by decide⟩
  set z : Fin (3 + 1 + 1) → ℝ := xut (fun _ => x) (fun _ => u) t with z_def
  let proj3 : (Fin (3+1+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨3, by decide⟩
  -- 1. The Fréchet derivative of g along e1 is zero.
  have hg : (fderiv ℝ g_min_jerk z) e1 = 0 := by
    have h_g : g_min_jerk = fun w => (1/2) * (proj3 w)^2 := by
      ext w; simp [g_min_jerk, proj3, pow_two]
      ring_nf

    have h_proj_deriv : HasFDerivAt (fun w => proj3 w) proj3 z := by
      apply ContinuousLinearMap.hasFDerivAt
    have h_sq_raw : HasFDerivAt (fun w => proj3 w * proj3 w) (proj3 z • proj3 + proj3 z • proj3) z := HasFDerivAt.mul h_proj_deriv h_proj_deriv
    have h_has_sq : HasFDerivAt (fun w => (proj3 w)^2) ((2 * proj3 z) • proj3) z := by
      convert h_sq_raw using 1
      · funext w; simp [pow_two]
      · simp [two_smul, mul_smul]
    have h_has : HasFDerivAt g_min_jerk ((1/2 : ℝ) • ((2 * proj3 z) • proj3)) z := by
      rw [h_g]
      exact HasFDerivAt.const_mul h_has_sq (1/2 : ℝ)
    have h_simplify : (1/2 : ℝ) • ((2 * proj3 z) • proj3) = proj3 z • proj3 := by
      ext d
      simp only [_root_.smul_apply]
      rw [← smul_smul, smul_smul, mul_comm (1/2 : ℝ) 2]
      have h_cal: (2 * (1 / 2) : ℝ) = 1 := by norm_num
      rw [h_cal, one_smul]
    have h_fderiv : fderiv ℝ g_min_jerk z = proj3 z • proj3 := by
      have h_has' : HasFDerivAt g_min_jerk (proj3 z • proj3) z := by
        rw [h_simplify] at h_has; exact h_has
      exact HasFDerivAt.fderiv h_has'
    rw [h_fderiv]
    simp [e1, Fnm_e_xn_basis, proj3]
  -- 2. The Fréchet derivative of f along e1 satisfies (fderiv ℝ f_min_jerk z) e1 = (1, 0, 0).
  have hf : (fderiv ℝ f_min_jerk z) e1 = fun i => if i = ⟨0, by decide⟩ then 1 else 0 := by
    ext i
    -- Define a linear map.
    let L : (Fin (3 + 1 + 1) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := f_min_jerk
        map_add' := by
          intros a b; ext j; fin_cases j <;> simp [f_min_jerk, Pi.add_apply]
        map_smul' := by
          intros c a; ext j; fin_cases j <;> simp [f_min_jerk, Pi.smul_apply]
      }
    -- Convert it to a continuous linear map.
    let CL := L.toContinuousLinearMap
    -- The Fréchet derivative of a continuous linear map is itself.
    have h_fderiv : fderiv ℝ f_min_jerk z = CL := CL.fderiv
    fin_cases i
    · -- Component 0: (f_min_jerk)_0 = z₁, with directional derivative e0₁ = 0.
      rw [h_fderiv]
      simp [e1]
      rfl
    · -- Component 1: (f_min_jerk)_1 = z₂, with directional derivative e0₂ = 0.
      rw [h_fderiv]
      simp [e1]
      rfl
    · -- Component 2: (f_min_jerk)_2 = z₃, with directional derivative e0₃.
      rw [h_fderiv]
      simp [e1]
      rfl
  -- 3. Verify the dimension bound for k = ⟨1, by decide⟩.
  have hk_lt : (⟨1, by decide⟩ : Fin (3+1+1)).val < 3 + 1 + 1 := by norm_num
  -- 4. Apply the Hamiltonian partial derivative expansion formula.
  rw [grad_H_x'_component_eq 3 1 t f_min_jerk g_min_jerk (fun _ => x) (fun _ => u) (fun _ => p) hf_smooth hg_smooth ⟨1, by decide⟩ hk_lt]
  simp
  have heq : e1 = (fun i => if i = 1 then 1 else 0) := by
    funext i
    simp [e1, Fnm_e_xn_basis]
  have h_eq' : Fnm_e_xn_basis 1 = e1 := by simp [e1]
  rw [h_eq']
  rw [←z_def]
  calc
    (fderiv ℝ g_min_jerk z) e1 + ∑ x, p x * (fderiv ℝ f_min_jerk z) e1 x =
    0 + ∑ x, p x * (fderiv ℝ f_min_jerk z) e1 x := by rw [hg]
    _ = ∑ x, p x * (fderiv ℝ f_min_jerk z) e1 x := by rw [zero_add]
    _ = ∑ x, p x * (if x = ⟨0, by decide⟩ then 1 else 0) := by rw [hf]
    _ = p ⟨0, by decide⟩ := by simp

-- 4. Partial derivative with respect to acceleration a: ∂H/∂a = p_1.
lemma eval_grad_H_a (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) (p : Fin 3 → ℝ) (t : ℝ)
  (hf_smooth : ContDiff ℝ 1 f_min_jerk) (hg_smooth : ContDiff ℝ 1 g_min_jerk):
  grad_H_x' f_min_jerk g_min_jerk x u p t ⟨2, by decide⟩ = p ⟨1, by decide⟩ := by
  set e2 : Fin (3 + 1 + 1) → ℝ := Fnm_e_xn_basis ⟨2, by decide⟩
  set z : Fin (3 + 1 + 1) → ℝ := xut (fun _ => x) (fun _ => u) t with z_def
  let proj3 : (Fin (3+1+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨3, by decide⟩
  have hg : (fderiv ℝ g_min_jerk z) e2 = 0 := by
    have h_g : g_min_jerk = fun w => (1/2) * (proj3 w)^2 := by
      ext w; simp [g_min_jerk, proj3, pow_two]
      ring_nf

    have h_proj_deriv : HasFDerivAt (fun w => proj3 w) proj3 z := by
      apply ContinuousLinearMap.hasFDerivAt
    have h_sq_raw : HasFDerivAt (fun w => proj3 w * proj3 w) (proj3 z • proj3 + proj3 z • proj3) z := HasFDerivAt.mul h_proj_deriv h_proj_deriv
    have h_has_sq : HasFDerivAt (fun w => (proj3 w)^2) ((2 * proj3 z) • proj3) z := by
      convert h_sq_raw using 1
      · funext w; simp [pow_two]
      · simp [two_smul, mul_smul]
    have h_has : HasFDerivAt g_min_jerk ((1/2 : ℝ) • ((2 * proj3 z) • proj3)) z := by
      rw [h_g]
      exact HasFDerivAt.const_mul h_has_sq (1/2 : ℝ)
    have h_simplify : (1/2 : ℝ) • ((2 * proj3 z) • proj3) = proj3 z • proj3 := by
      ext d
      simp only [_root_.smul_apply]
      rw [← smul_smul, smul_smul, mul_comm (1/2 : ℝ) 2]
      have h_cal: (2 * (1 / 2) : ℝ) = 1 := by norm_num
      rw [h_cal, one_smul]
    have h_fderiv : fderiv ℝ g_min_jerk z = proj3 z • proj3 := by
      have h_has' : HasFDerivAt g_min_jerk (proj3 z • proj3) z := by
        rw [h_simplify] at h_has; exact h_has
      exact HasFDerivAt.fderiv h_has'
    rw [h_fderiv]
    simp [e2, Fnm_e_xn_basis, proj3]
  have hf : (fderiv ℝ f_min_jerk z) e2 = (fun i => if i = ⟨1, by decide⟩ then 1 else 0) := by
    ext i
    -- Define a linear map.
    let L : (Fin (3 + 1 + 1) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := f_min_jerk
        map_add' := by
          intros a b; ext j; fin_cases j <;> simp [f_min_jerk, Pi.add_apply]
        map_smul' := by
          intros c a; ext j; fin_cases j <;> simp [f_min_jerk, Pi.smul_apply]
      }
    -- Convert it to a continuous linear map.
    let CL := L.toContinuousLinearMap
    -- The Fréchet derivative of a continuous linear map is itself.
    have h_fderiv : fderiv ℝ f_min_jerk z = CL := CL.fderiv
    fin_cases i
    · rw [h_fderiv]
      simp [e2]
      rfl
    · rw [h_fderiv]
      simp [e2]
      rfl
    · rw [h_fderiv]
      simp [e2]
      rfl
  have hk_lt : (⟨2, by decide⟩ : Fin (3+1+1)).val < 3 + 1 + 1 := by norm_num
  rw [grad_H_x'_component_eq 3 1 t f_min_jerk g_min_jerk (fun _ => x) (fun _ => u) (fun _ => p) hf_smooth hg_smooth ⟨2, by decide⟩ hk_lt]
  simp
  have heq : e2 = (fun i => if i = 2 then 1 else 0) := by
    funext i
    simp [e2, Fnm_e_xn_basis]
  have h_eq' : Fnm_e_xn_basis 2 = e2 := by simp [e2]
  rw [h_eq']
  rw [←z_def]
  calc
    (fderiv ℝ g_min_jerk z) e2 + ∑ x, p x * (fderiv ℝ f_min_jerk z) e2 x
    = 0 + ∑ x, p x * (fderiv ℝ f_min_jerk z) e2 x := by rw [hg]
    _ = ∑ x, p x * (fderiv ℝ f_min_jerk z) e2 x := by rw [zero_add]
    _ = ∑ x, p x * (if x = ⟨1, by decide⟩ then 1 else 0) := by rw [hf]
    _ = p ⟨1, by decide⟩ := by simp

-- Core theorem: reduce the general Hamiltonian canonical equations to the minimum-jerk differential-algebraic equations.
theorem min_jerk_canonical_equivalence
  (x : ℝ → Fin 3 → ℝ) (u : ℝ → Fin 1 → ℝ) (p : ℝ → Fin 3 → ℝ) (t : ℝ)
  (hf_smooth : ContDiff ℝ 1 f_min_jerk) (hg_smooth : ContDiff ℝ 1 g_min_jerk)
  -- Assume that (x, u, p) satisfies the Hamiltonian canonical equations.
  (h_opt : optimal_control_hamilton_canonical_equations f_min_jerk g_min_jerk x u p t) :
  -- Conclusion: the trajectories satisfy the specific analytical equations of the minimum-jerk problem.
  control_eq_mj u p t ∧ costate_eq_mj p t := by
  -- 1. Extract the control, state, and costate equations from the abstract hypothesis.
  unfold optimal_control_hamilton_canonical_equations at h_opt
  rcases h_opt with ⟨h_ctrl, h_state, h_costate⟩
  constructor
  -- Goal 1: prove control_eq_mj, i.e., u = -p_2.
  · unfold control_eq_mj
    have h_c0 := h_ctrl ⟨0, by decide⟩
    unfold control_equation_fixed at h_c0
    -- Apply the derivative lemma to replace grad_H_u' with u + p_2.
    rw [eval_grad_H_u' (x t) (u t) (p t) t hf_smooth hg_smooth] at h_c0
    linarith
  -- Goal 2: prove costate_eq_mj, i.e., ṗ0=0, ṗ1=-p0, ṗ2=-p1.
  · unfold costate_eq_mj
    -- Extract the three costate differential equations for k=0, k=1, and k=2 from h_costate.
    have hp_0 := h_costate ⟨0, by decide⟩
    have hp_1 := h_costate ⟨1, by decide⟩
    have hp_2 := h_costate ⟨2, by decide⟩
    -- Unfold the definition to obtain deriv (...) = - grad_H_x' ... .
    unfold costate_equation_fixed at hp_0 hp_1 hp_2
    -- Use the derivative lemmas to replace the partial derivatives on the right with algebraic expressions.
    rw [eval_grad_H_s (x t) (u t) (p t) t hf_smooth hg_smooth] at hp_0
    rw [eval_grad_H_v (x t) (u t) (p t) t hf_smooth hg_smooth] at hp_1
    rw [eval_grad_H_a (x t) (u t) (p t) t hf_smooth hg_smooth] at hp_2
    -- Construct the conjunction of the three goals.
    refine ⟨?_, ?_, ?_⟩
    -- Goal 2.1: prove ṗ0 = 0.
    · linarith
    -- Goal 2.2: prove ṗ1 = -p0.
    · exact hp_1
    -- Goal 2.3: prove ṗ2 = -p1.
    · exact hp_2

/- Theorem: if a trajectory is stationary under functional variations of the minimum-jerk system (zero Gâteaux variation),
then it satisfies the specific minimum-jerk control and costate equations, including u = -p_2 and ṗ_0 = 0. -/
theorem ultimate_minimum_jerk_physics
  (t0 tf : ℝ) (x0 xf : Fin 3 → ℝ)
  (x : ℝ → Fin 3 → ℝ) (u : ℝ → Fin 1 → ℝ)
  (h_time : t0 < tf)
  -- Condition 1: the system functions are continuously differentiable.
  (hf_smooth : ContDiff ℝ 1 f_min_jerk)
  (hg_smooth : ContDiff ℝ 1 g_min_jerk)
  -- Condition 2: the given trajectories are continuously differentiable.
  (hx_smooth : ContDiff ℝ 1 x)
  (hu_smooth : ContDiff ℝ 1 u)
  -- Condition 3: admissibility, including dynamics and boundary conditions.
  (h_admissible : IsAdmissibleSolution t0 tf x0 xf f_min_jerk x u)
  -- Condition 4: the variational hypothesis (the full expansion of h_mj_stationary).
  -- There exists a costate p such that the augmented functional has zero Gâteaux variation for all boundary-preserving variations δx, δu, δp.
  (h_mj_stationary : ∃ (p : ℝ → Fin 3 → ℝ), ContDiff ℝ 1 p ∧
    ∀ (δx : ℝ → Fin 3 → ℝ) (δu : ℝ → Fin 1 → ℝ) (δp : ℝ → Fin 3 → ℝ),
      IsVariationBoundry 3 1 t0 tf δx δu δp →
      HasGateauxVariation f_min_jerk g_min_jerk t0 tf x0 xf x u p δx δu δp) :
  -- Conclusion: a costate p exists that satisfies the specific minimum-jerk equations.
  ∃ (p : ℝ → Fin 3 → ℝ),
    ContDiff ℝ 1 p ∧
    (∀ t, t ∈ Set.Icc t0 tf → control_eq_mj u p t ∧ costate_eq_mj p t) := by
  -- 1. Unpack the stationarity hypothesis h_mj_stationary to obtain p_mj.
  -- Apply the general theorem to obtain the abstract Hamiltonian canonical equations.
  have h_abstract_canonical : ∃ (p : ℝ → Fin 3 → ℝ), ContDiff ℝ 1 p ∧
      (∀ t, t ∈ Set.Icc t0 tf → optimal_control_hamilton_canonical_equations f_min_jerk g_min_jerk x u p t) :=
    simplest_optimal_control_problem_gateaux_eq_zero
      t0 tf x0 xf f_min_jerk g_min_jerk x u
      h_time hf_smooth hg_smooth hx_smooth hu_smooth h_admissible h_mj_stationary
  -- 2. Extract p and its properties from the general theorem.
  obtain ⟨p_mj, hp_smooth, hp_hamilton⟩ := h_abstract_canonical
  -- 3. Use p_mj as the witness for the final conclusion.
  use p_mj
  constructor
  · -- Prove that p_mj is smooth.
    exact hp_smooth
  · -- Prove that p_mj satisfies the concrete physical equations.
    intro t ht
    -- Extract the abstract Hamiltonian equations at time t.
    have h_opt_at_t := hp_hamilton t ht
    -- Invoke the concrete reduction theorem min_jerk_canonical_equivalence,
    -- which translates the abstract equations into the minimum-jerk equations.
    exact min_jerk_canonical_equivalence x u p_mj t hf_smooth hg_smooth h_opt_at_t

/-- Derive the physical necessary conditions for the minimum-jerk model from weak local minimality of the original problem.
Apply `simplest_optimal_control_problem_of_localMin` and then the model-specific reduction lemma to obtain
`u = -p₂`, `ṗ₀ = 0`, `ṗ₁ = -p₀`, and `ṗ₂ = -p₁`. The time interval and endpoint states can be chosen arbitrarily.
The theorem does not presuppose costates or stationarity. The trajectory parameterization, derivative compatibility, and endpoint surjectivity in `M` remain explicit hypotheses;
continuous differentiability of the dynamics and cost alone is not claimed to construct this model.
-/
theorem ultimate_minimum_jerk_physics_of_localMin
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {t0 tf : ℝ} {x0 xf : Fin 3 → ℝ} (ht : t0 < tf)
    (M : RegularEndpointModel U t0 tf x0 f_min_jerk g_min_jerk)
    (hf : ContDiff ℝ 1 f_min_jerk) (hg : ContDiff ℝ 1 g_min_jerk)
    (hmin : IsOriginalWeakLocalMin t0 tf x0 xf f_min_jerk g_min_jerk
      (M.state M.base) (M.control M.base)) :
    ∃ p : ℝ → Fin 3 → ℝ, ContDiff ℝ 1 p ∧
      ∀ t ∈ Set.Icc t0 tf,
        control_eq_mj (M.control M.base) p t ∧ costate_eq_mj p t := by
  -- Construct the costate from local minimality of the original cost, then expand the abstract necessary conditions into component equations for this model.
  obtain ⟨p, hp, hcanonical⟩ :=
    minimal_optimal_control_problem_of_localMin M ht hf hg hmin
  refine ⟨p, hp, ?_⟩
  intro t hti
  exact min_jerk_canonical_equivalence
    (M.state M.base) (M.control M.base) p t hf hg (hcanonical t hti)

end Applications

/-! Paper Section 4.3 (original numbering): exact quintic polynomials and global optimality of minimum-jerk trajectories. -/
namespace Applications
namespace MinimumJerk

open MeasureTheory intervalIntegral Set

/-- Coefficients of a polynomial of degree at most five. -/
structure Quintic where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ

namespace Quintic

def position (q : Quintic) (t : ℝ) : ℝ :=
  q.c0 + q.c1*t + q.c2*t^2 + q.c3*t^3 + q.c4*t^4 + q.c5*t^5

def velocity (q : Quintic) (t : ℝ) : ℝ :=
  q.c1 + 2*q.c2*t + 3*q.c3*t^2 + 4*q.c4*t^3 + 5*q.c5*t^4

def acceleration (q : Quintic) (t : ℝ) : ℝ :=
  2*q.c2 + 6*q.c3*t + 12*q.c4*t^2 + 20*q.c5*t^3

def jerk (q : Quintic) (t : ℝ) : ℝ := 6*q.c3 + 24*q.c4*t + 60*q.c5*t^2

def snap (q : Quintic) (t : ℝ) : ℝ := 24*q.c4 + 120*q.c5*t

def crackle (q : Quintic) : ℝ := 120*q.c5

lemma hasDerivAt_position (q : Quintic) (t : ℝ) :
    HasDerivAt q.position (q.velocity t) t := by
  convert! (((((hasDerivAt_const t q.c0).add ((hasDerivAt_id t).const_mul q.c1)).add
    ((hasDerivAt_pow 2 t).const_mul q.c2)).add
    ((hasDerivAt_pow 3 t).const_mul q.c3)).add
    ((hasDerivAt_pow 4 t).const_mul q.c4)).add
    ((hasDerivAt_pow 5 t).const_mul q.c5) using 1 <;>
    simp only [velocity] <;>
    ring

lemma hasDerivAt_velocity (q : Quintic) (t : ℝ) :
    HasDerivAt q.velocity (q.acceleration t) t := by
  convert! ((((hasDerivAt_const t q.c1).add ((hasDerivAt_id t).const_mul (2*q.c2))).add
    ((hasDerivAt_pow 2 t).const_mul (3*q.c3))).add
    ((hasDerivAt_pow 3 t).const_mul (4*q.c4))).add
    ((hasDerivAt_pow 4 t).const_mul (5*q.c5)) using 1 <;>
    simp only [acceleration] <;>
    ring

lemma hasDerivAt_acceleration (q : Quintic) (t : ℝ) :
    HasDerivAt q.acceleration (q.jerk t) t := by
  convert! (((hasDerivAt_const t (2*q.c2)).add
    ((hasDerivAt_id t).const_mul (6*q.c3))).add
    ((hasDerivAt_pow 2 t).const_mul (12*q.c4))).add
    ((hasDerivAt_pow 3 t).const_mul (20*q.c5)) using 1 <;>
    simp only [jerk] <;>
    ring

lemma hasDerivAt_jerk (q : Quintic) (t : ℝ) :
    HasDerivAt q.jerk (q.snap t) t := by
  convert! ((hasDerivAt_const t (6*q.c3)).add
    ((hasDerivAt_id t).const_mul (24*q.c4))).add
    ((hasDerivAt_pow 2 t).const_mul (60*q.c5)) using 1 <;>
    simp only [snap] <;>
    ring

lemma hasDerivAt_snap (q : Quintic) (t : ℝ) :
    HasDerivAt q.snap q.crackle t := by
  unfold snap crackle
  convert! (hasDerivAt_const t (24*q.c4)).add
    ((hasDerivAt_id t).const_mul (120*q.c5)) using 1 <;> ring

lemma continuous_position (q : Quintic) : Continuous q.position :=
  continuous_iff_continuousAt.mpr fun t ↦ (q.hasDerivAt_position t).continuousAt

lemma continuous_velocity (q : Quintic) : Continuous q.velocity :=
  continuous_iff_continuousAt.mpr fun t ↦ (q.hasDerivAt_velocity t).continuousAt

lemma continuous_acceleration (q : Quintic) : Continuous q.acceleration :=
  continuous_iff_continuousAt.mpr fun t ↦ (q.hasDerivAt_acceleration t).continuousAt

lemma continuous_jerk (q : Quintic) : Continuous q.jerk :=
  continuous_iff_continuousAt.mpr fun t ↦ (q.hasDerivAt_jerk t).continuousAt

/-- Boundary terms from three integrations by parts. -/
def boundaryForm (q : Quintic) (s v a : ℝ → ℝ) (t : ℝ) : ℝ :=
  q.jerk t * a t - q.snap t * v t + q.crackle * s t

lemma hasDerivAt_boundaryForm (q : Quintic) (s v a u : ℝ → ℝ) (t : ℝ)
    (hs : HasDerivAt s (v t) t) (hv : HasDerivAt v (a t) t)
    (ha : HasDerivAt a (u t) t) :
    HasDerivAt (q.boundaryForm s v a) (q.jerk t * u t) t := by
  convert! (((q.hasDerivAt_jerk t).mul ha).sub
    ((q.hasDerivAt_snap t).mul hv)).add (hs.const_mul q.crackle) using 1 <;>
    (try simp only [boundaryForm]); all_goals ring

end Quintic

/-- Feasible trajectories with continuous control; competing trajectories need not be polynomial. -/
structure Feasible (t0 tf : ℝ) (s0 v0 a0 sf vf af : ℝ)
    (s v a u : ℝ → ℝ) : Prop where
  continuous_control : Continuous u
  position_derivative : ∀ t ∈ Icc t0 tf, HasDerivAt s (v t) t
  velocity_derivative : ∀ t ∈ Icc t0 tf, HasDerivAt v (a t) t
  acceleration_derivative : ∀ t ∈ Icc t0 tf, HasDerivAt a (u t) t
  initial_position : s t0 = s0
  initial_velocity : v t0 = v0
  initial_acceleration : a t0 = a0
  final_position : s tf = sf
  final_velocity : v tf = vf
  final_acceleration : a tf = af

noncomputable def cost (t0 tf : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1/2 : ℝ) * ∫ t in t0..tf, u t ^ 2

lemma Quintic.feasible (q : Quintic) (t0 tf : ℝ) :
    Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf)
      q.position q.velocity q.acceleration q.jerk :=
  ⟨q.continuous_jerk, fun t _ ↦ q.hasDerivAt_position t,
    fun t _ ↦ q.hasDerivAt_velocity t, fun t _ ↦ q.hasDerivAt_acceleration t,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Derive orthogonality from the dynamics and all six endpoint conditions. -/
theorem cross_term_eq_zero (q : Quintic) {t0 tf : ℝ} (ht : t0 < tf)
    {s v a u : ℝ → ℝ}
    (h : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf) s v a u) :
    (∫ t in t0..tf, q.jerk t * (u t - q.jerk t)) = 0 := by
  have hd : ∀ t ∈ uIcc t0 tf,
      HasDerivAt (q.boundaryForm (s - q.position) (v - q.velocity) (a - q.acceleration))
        (q.jerk t * (u t - q.jerk t)) t := by
    intro t ht'
    rw [uIcc_of_le ht.le] at ht'
    exact q.hasDerivAt_boundaryForm (s - q.position) (v - q.velocity)
      (a - q.acceleration) (u - q.jerk) t
      ((h.position_derivative t ht').sub (q.hasDerivAt_position t))
      ((h.velocity_derivative t ht').sub (q.hasDerivAt_velocity t))
      ((h.acceleration_derivative t ht').sub (q.hasDerivAt_acceleration t))
  have hi := (q.continuous_jerk.mul
    (h.continuous_control.sub q.continuous_jerk)).intervalIntegrable (μ := volume) t0 tf
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [Quintic.boundaryForm, h.initial_position, h.initial_velocity,
    h.initial_acceleration, h.final_position, h.final_velocity, h.final_acceleration]

/-- Exact energy gap identity for every feasible trajectory in the stated regularity class. -/
theorem energy_gap (q : Quintic) {t0 tf : ℝ} (ht : t0 < tf)
    {s v a u : ℝ → ℝ}
    (h : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf) s v a u) :
    cost t0 tf u - cost t0 tf q.jerk =
      (1/2 : ℝ) * ∫ t in t0..tf, (u t - q.jerk t)^2 := by
  have hu : IntervalIntegrable (fun t ↦ u t^2) volume t0 tf :=
    (h.continuous_control.pow 2).intervalIntegrable t0 tf
  have hq : IntervalIntegrable (fun t ↦ q.jerk t^2) volume t0 tf :=
    (q.continuous_jerk.pow 2).intervalIntegrable t0 tf
  have hc : IntervalIntegrable (fun t ↦ q.jerk t*(u t-q.jerk t)) volume t0 tf :=
    (q.continuous_jerk.mul (h.continuous_control.sub q.continuous_jerk)).intervalIntegrable t0 tf
  have heq : (∫ t in t0..tf, (u t - q.jerk t)^2) =
      (∫ t in t0..tf, u t^2) - (∫ t in t0..tf, q.jerk t^2) := by
    calc
      _ = ∫ t in t0..tf, (u t^2 - q.jerk t^2) -
          2 * (q.jerk t * (u t - q.jerk t)) := by
        apply integral_congr; intro t _; ring
      _ = _ := by
        rw [integral_sub (hu.sub hq) (hc.const_mul 2), integral_sub hu hq,
          intervalIntegral.integral_const_mul, cross_term_eq_zero q ht h]
        ring
  rw [heq, cost, cost]
  ring

/-- A quintic polynomial satisfying the given endpoint data globally minimizes the original cost. -/
theorem global_minimum (q : Quintic) {t0 tf : ℝ} (ht : t0 < tf)
    {s v a u : ℝ → ℝ}
    (h : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf) s v a u) :
    cost t0 tf q.jerk ≤ cost t0 tf u := by
  have hg := energy_gap q ht h
  have hn : 0 ≤ ∫ t in t0..tf, (u t - q.jerk t)^2 :=
    integral_nonneg ht.le (fun t _ ↦ sq_nonneg _)
  linarith

/-- A zero squared integral and continuity imply pointwise equality, including both endpoints. -/
lemma eqOn_of_square_integral_eq_zero {t0 tf : ℝ} (ht : t0 < tf)
    {u w : ℝ → ℝ} (hu : Continuous u) (hw : Continuous w)
    (hz : (∫ t in t0..tf, (u t - w t)^2) = 0) : EqOn u w (Icc t0 tf) := by
  intro t hti
  by_contra hne
  have hp : 0 < (u t - w t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hi := integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc t0 tf))
    ((hu.sub hw).pow 2).continuousOn (fun t _ ↦ sq_nonneg (u t - w t)) ⟨t, hti, hp⟩
  simpa [hz] using hi

/-- Two functions with equal derivatives and equal initial values coincide on the entire interval. -/
lemma eqOn_of_hasDerivAt_eq {t0 tf : ℝ} (ht : t0 ≤ tf)
    {f g d : ℝ → ℝ}
    (hf : ∀ t ∈ Icc t0 tf, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ Icc t0 tf, HasDerivAt g (d t) t) (hi : f t0 = g t0) :
    EqOn f g (Icc t0 tf) := by
  intro t hti
  have hd : ∀ z ∈ uIcc t0 t, HasDerivAt (f - g) 0 z := by
    intro z hz
    rw [uIcc_of_le hti.1] at hz
    simpa only [sub_self] using
      (hf z ⟨hz.1, hz.2.trans hti.2⟩).sub (hg z ⟨hz.1, hz.2.trans hti.2⟩)
  have hFTC := integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume t0 t)
  simp only [intervalIntegral.integral_zero, Pi.sub_apply, hi, sub_self, sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC.symm

/-- Equality of minimum costs is characterized by equality of the state and control on the interval. -/
theorem unique_global_minimum (q : Quintic) {t0 tf : ℝ} (ht : t0 < tf)
    {s v a u : ℝ → ℝ}
    (h : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf) s v a u)
    (hc : cost t0 tf u = cost t0 tf q.jerk) :
    EqOn s q.position (Icc t0 tf) ∧ EqOn v q.velocity (Icc t0 tf) ∧
      EqOn a q.acceleration (Icc t0 tf) ∧ EqOn u q.jerk (Icc t0 tf) := by
  have hgap := energy_gap q ht h
  have hz : (∫ t in t0..tf, (u t - q.jerk t)^2) = 0 := by linarith
  have hu := eqOn_of_square_integral_eq_zero ht h.continuous_control q.continuous_jerk hz
  have ha : EqOn a q.acceleration (Icc t0 tf) :=
    eqOn_of_hasDerivAt_eq ht.le
      (fun t hti ↦ (h.acceleration_derivative t hti).congr_deriv (hu hti))
      (fun t _ ↦ q.hasDerivAt_acceleration t) h.initial_acceleration
  have hv : EqOn v q.velocity (Icc t0 tf) :=
    eqOn_of_hasDerivAt_eq ht.le
      (fun t hti ↦ (h.velocity_derivative t hti).congr_deriv (ha hti))
      (fun t _ ↦ q.hasDerivAt_velocity t) h.initial_velocity
  have hs : EqOn s q.position (Icc t0 tf) :=
    eqOn_of_hasDerivAt_eq ht.le
      (fun t hti ↦ (h.position_derivative t hti).congr_deriv (hv hti))
      (fun t _ ↦ q.hasDerivAt_position t) h.initial_position
  exact ⟨hs, hv, ha, hu⟩

/-- Normalized rest-to-rest trajectory in Eqs. (38)–(41) of the original manuscript. -/
def unitQuintic : Quintic := ⟨0, 0, 0, 10, -15, 6⟩

@[simp] theorem unit_position (t : ℝ) :
    unitQuintic.position t = 10*t^3 - 15*t^4 + 6*t^5 := by
  simp [unitQuintic, Quintic.position]; ring

@[simp] theorem unit_velocity (t : ℝ) :
    unitQuintic.velocity t = 30*t^2 - 60*t^3 + 30*t^4 := by
  simp [unitQuintic, Quintic.velocity]; ring

@[simp] theorem unit_acceleration (t : ℝ) :
    unitQuintic.acceleration t = 60*t - 180*t^2 + 120*t^3 := by
  simp [unitQuintic, Quintic.acceleration]; ring

@[simp] theorem unit_jerk (t : ℝ) :
    unitQuintic.jerk t = 60 - 360*t + 360*t^2 := by
  simp [unitQuintic, Quintic.jerk]; ring

/-- Existence: the given polynomial satisfies all six original endpoint conditions. -/
theorem unit_feasible : Feasible 0 1 0 0 0 1 0 0
    unitQuintic.position unitQuintic.velocity unitQuintic.acceleration unitQuintic.jerk := by
  convert! unitQuintic.feasible 0 1 using 1 <;> norm_num

/-- Sufficiency for optimality and uniqueness without presupposing stationarity or optimality. -/
theorem unit_unique_global_optimum {s v a u : ℝ → ℝ}
    (h : Feasible 0 1 0 0 0 1 0 0 s v a u) :
    cost 0 1 unitQuintic.jerk ≤ cost 0 1 u ∧
    (cost 0 1 u = cost 0 1 unitQuintic.jerk →
      EqOn s unitQuintic.position (Icc 0 1) ∧
      EqOn v unitQuintic.velocity (Icc 0 1) ∧
      EqOn a unitQuintic.acceleration (Icc 0 1) ∧
      EqOn u unitQuintic.jerk (Icc 0 1)) := by
  have h' : Feasible 0 1 (unitQuintic.position 0) (unitQuintic.velocity 0)
      (unitQuintic.acceleration 0) (unitQuintic.position 1) (unitQuintic.velocity 1)
      (unitQuintic.acceleration 1) s v a u := by convert! h using 1 <;> norm_num
  exact ⟨global_minimum unitQuintic (by norm_num) h',
    unique_global_minimum unitQuintic (by norm_num) h'⟩

end MinimumJerk
end Applications

namespace Applications.MinimumJerk
open MeasureTheory intervalIntegral Set Polynomial

/-- Translating the time origin preserves the upper bound on polynomial degree. -/
def Quintic.shift (q : Quintic) (b : ℝ) : Quintic :=
  ⟨q.c0-q.c1*b+q.c2*b^2-q.c3*b^3+q.c4*b^4-q.c5*b^5,
   q.c1-2*q.c2*b+3*q.c3*b^2-4*q.c4*b^3+5*q.c5*b^4,
   q.c2-3*q.c3*b+6*q.c4*b^2-10*q.c5*b^3,
   q.c3-4*q.c4*b+10*q.c5*b^2, q.c4-5*q.c5*b, q.c5⟩

@[simp] theorem Quintic.shift_position (q : Quintic) (b t : ℝ) :
    (q.shift b).position t = q.position (t-b) := by
  simp only [shift, position]; ring

@[simp] theorem Quintic.shift_velocity (q : Quintic) (b t : ℝ) :
    (q.shift b).velocity t = q.velocity (t-b) := by
  simp only [shift, velocity]; ring

@[simp] theorem Quintic.shift_acceleration (q : Quintic) (b t : ℝ) :
    (q.shift b).acceleration t = q.acceleration (t-b) := by
  simp only [shift, acceleration]; ring

@[simp] theorem Quintic.shift_jerk (q : Quintic) (b t : ℝ) :
    (q.shift b).jerk t = q.jerk (t-b) := by
  simp only [shift, jerk]; ring

@[simp] theorem Quintic.shift_snap (q : Quintic) (b t : ℝ) :
    (q.shift b).snap t = q.snap (t-b) := by
  simp only [shift, snap]; ring

/-- Exact value of the normalized minimum cost. -/
theorem unit_cost : cost 0 1 unitQuintic.jerk = 360 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (unitQuintic.boundaryForm unitQuintic.position
        unitQuintic.velocity unitQuintic.acceleration) (unitQuintic.jerk t ^ 2) t := by
    intro t _
    simpa only [pow_two] using unitQuintic.hasDerivAt_boundaryForm _ _ _ _ t
      (unitQuintic.hasDerivAt_position t) (unitQuintic.hasDerivAt_velocity t)
      (unitQuintic.hasDerivAt_acceleration t)
  unfold cost
  rw [integral_eq_sub_of_hasDerivAt hd
    ((unitQuintic.continuous_jerk.pow 2).intervalIntegrable 0 1)]
  norm_num [Quintic.boundaryForm, Quintic.snap, Quintic.crackle, unitQuintic,
    Quintic.position, Quintic.velocity, Quintic.acceleration, Quintic.jerk]

/-- Polynomial representation used only to prove uniqueness of all six coefficients. -/
noncomputable def Quintic.polynomial (q : Quintic) : ℝ[X] :=
  C q.c0 + C q.c1 * X + C q.c2 * X^2 + C q.c3 * X^3 + C q.c4 * X^4 + C q.c5 * X^5

lemma Quintic.eval_polynomial (q : Quintic) (t : ℝ) :
    q.polynomial.eval t = q.position t := by simp [polynomial, position]

/-- The same six endpoint data at two distinct times uniquely determine all coefficients. -/
theorem coefficients_unique (q r : Quintic) {t0 tf : ℝ} (ht : t0 < tf)
    (h0 : q.position t0 = r.position t0) (h1 : q.velocity t0 = r.velocity t0)
    (h2 : q.acceleration t0 = r.acceleration t0)
    (h3 : q.position tf = r.position tf) (h4 : q.velocity tf = r.velocity tf)
    (h5 : q.acceleration tf = r.acceleration tf) : q = r := by
  have hr : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf)
      r.position r.velocity r.acceleration r.jerk := by
    rw [h0,h1,h2,h3,h4,h5]; exact r.feasible t0 tf
  have hq : Feasible t0 tf (r.position t0) (r.velocity t0) (r.acceleration t0)
      (r.position tf) (r.velocity tf) (r.acceleration tf)
      q.position q.velocity q.acceleration q.jerk := by
    rw [← h0,← h1,← h2,← h3,← h4,← h5]; exact q.feasible t0 tf
  have hcost : cost t0 tf r.jerk = cost t0 tf q.jerk :=
    le_antisymm (global_minimum r ht hq) (global_minimum q ht hr)
  have heq := (unique_global_minimum q ht hr hcost).1
  have hp : q.polynomial = r.polynomial := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Icc_infinite ht).mono
    intro t ht'
    simpa [Quintic.eval_polynomial] using (heq ht').symm
  have hcoeff := fun k ↦ congrArg (fun p : ℝ[X] ↦ p.coeff k) hp
  have hc0 := hcoeff 0
  have hc1 := hcoeff 1
  have hc2 := hcoeff 2
  have hc3 := hcoeff 3
  have hc4 := hcoeff 4
  have hc5 := hcoeff 5
  norm_num [Quintic.polynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X] at hc0 hc1 hc2 hc3 hc4 hc5
  cases q
  cases r
  simp_all

/-- Integrate the canonical equations to derive a quintic trajectory rather than merely proposing one. -/
theorem canonical_chain_is_quintic {t0 tf : ℝ} (ht : t0 < tf)
    (s v a u p0 p1 p2 : ℝ → ℝ)
    (hs : ∀ t ∈ Icc t0 tf, HasDerivAt s (v t) t)
    (hv : ∀ t ∈ Icc t0 tf, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc t0 tf, HasDerivAt a (u t) t)
    (hp0 : ∀ t ∈ Icc t0 tf, HasDerivAt p0 0 t)
    (hp1 : ∀ t ∈ Icc t0 tf, HasDerivAt p1 (-p0 t) t)
    (hp2 : ∀ t ∈ Icc t0 tf, HasDerivAt p2 (-p1 t) t)
    (hu : ∀ t ∈ Icc t0 tf, u t = -p2 t) :
    ∃ q : Quintic, EqOn s q.position (Icc t0 tf) ∧
      EqOn v q.velocity (Icc t0 tf) ∧ EqOn a q.acceleration (Icc t0 tf) ∧
      EqOn u q.jerk (Icc t0 tf) := by
  let q₀ : Quintic := ⟨s t0, v t0, a t0/2, -p2 t0/6, p1 t0/24, -p0 t0/120⟩
  let q := q₀.shift t0
  have hp0' : EqOn p0 (fun _ ↦ -q.crackle) (Icc t0 tf) := by
    apply eqOn_of_hasDerivAt_eq ht.le hp0 (fun t _ ↦ hasDerivAt_const t _)
    dsimp [q, q₀, Quintic.shift, Quintic.crackle]; ring
  have hp1' : EqOn p1 q.snap (Icc t0 tf) := by
    refine eqOn_of_hasDerivAt_eq ht.le ?_ (fun t _ ↦ q.hasDerivAt_snap t) ?_
    · intro t hti
      simpa only [hp0' hti, neg_neg] using hp1 t hti
    · dsimp [q, q₀, Quintic.shift, Quintic.snap]; ring
  have hp2' : EqOn p2 (fun t ↦ -q.jerk t) (Icc t0 tf) := by
    refine eqOn_of_hasDerivAt_eq ht.le ?_ (fun t _ ↦ (q.hasDerivAt_jerk t).neg) ?_
    · intro t hti
      simpa only [hp1' hti] using hp2 t hti
    · dsimp [q, q₀, Quintic.shift, Quintic.jerk]; ring
  have hu' : EqOn u q.jerk (Icc t0 tf) := by
    intro t hti
    rw [hu t hti, hp2' hti, neg_neg]
  have ha' : EqOn a q.acceleration (Icc t0 tf) := by
    apply eqOn_of_hasDerivAt_eq ht.le (fun t hti ↦ (ha t hti).congr_deriv (hu' hti))
      (fun t _ ↦ q.hasDerivAt_acceleration t)
    dsimp [q, q₀, Quintic.shift, Quintic.acceleration]; ring
  have hv' : EqOn v q.velocity (Icc t0 tf) := by
    apply eqOn_of_hasDerivAt_eq ht.le (fun t hti ↦ (hv t hti).congr_deriv (ha' hti))
      (fun t _ ↦ q.hasDerivAt_velocity t)
    dsimp [q, q₀, Quintic.shift, Quintic.velocity]; ring
  have hs' : EqOn s q.position (Icc t0 tf) := by
    apply eqOn_of_hasDerivAt_eq ht.le (fun t hti ↦ (hs t hti).congr_deriv (hv' hti))
      (fun t _ ↦ q.hasDerivAt_position t)
    dsimp [q, q₀, Quintic.shift, Quintic.position]; ring
  exact ⟨q, hs', hv', ha', hu'⟩

/-- Express arbitrary fixed endpoint data in local time for positive duration. -/
noncomputable def boundaryQuintic (T s0 v0 a0 sf vf af : ℝ) : Quintic :=
  let R0 := sf-s0-v0*T-a0*T^2/2
  let R1 := vf-v0-a0*T
  let R2 := af-a0
  ⟨s0, v0, a0/2,
    10*R0/T^3-4*R1/T^2+R2/(2*T),
    -15*R0/T^4+7*R1/T^3-R2/T^2,
    6*R0/T^5-3*R1/T^4+R2/(2*T^3)⟩

theorem boundaryQuintic_endpoints (T s0 v0 a0 sf vf af : ℝ) (hT : T ≠ 0) :
    (boundaryQuintic T s0 v0 a0 sf vf af).position 0 = s0 ∧
    (boundaryQuintic T s0 v0 a0 sf vf af).velocity 0 = v0 ∧
    (boundaryQuintic T s0 v0 a0 sf vf af).acceleration 0 = a0 ∧
    (boundaryQuintic T s0 v0 a0 sf vf af).position T = sf ∧
    (boundaryQuintic T s0 v0 a0 sf vf af).velocity T = vf ∧
    (boundaryQuintic T s0 v0 a0 sf vf af).acceleration T = af := by
  dsimp [boundaryQuintic, Quintic.position, Quintic.velocity, Quintic.acceleration]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Prove existence of feasible trajectories for arbitrary six endpoint data and positive duration. -/
theorem boundaryQuintic_feasible (t0 tf s0 v0 a0 sf vf af : ℝ) (ht : t0 < tf) :
    let q := (boundaryQuintic (tf-t0) s0 v0 a0 sf vf af).shift t0
    Feasible t0 tf s0 v0 a0 sf vf af q.position q.velocity q.acceleration q.jerk := by
  dsimp only
  have he := boundaryQuintic_endpoints (tf-t0) s0 v0 a0 sf vf af (sub_ne_zero.mpr ht.ne')
  have hq := ((boundaryQuintic (tf-t0) s0 v0 a0 sf vf af).shift t0).feasible t0 tf
  simpa [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2] using hq

/-- Affine normalization of the rest-to-rest position trajectory. -/
theorem rest_to_rest_position (t0 tf s0 sf t : ℝ) (ht : t0 < tf) :
    ((boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0).position t =
      s0+(sf-s0)*unitQuintic.position ((t-t0)/(tf-t0)) := by
  rw [Quintic.shift_position]
  dsimp [boundaryQuintic, Quintic.position, unitQuintic]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

/-- Scale the control by displacement divided by the cube of duration. -/
theorem rest_to_rest_jerk (t0 tf s0 sf t : ℝ) (ht : t0 < tf) :
    ((boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0).jerk t =
      (sf-s0)/(tf-t0)^3 * unitQuintic.jerk ((t-t0)/(tf-t0)) := by
  rw [Quintic.shift_jerk]
  dsimp [boundaryQuintic, Quintic.jerk, unitQuintic]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

end Applications.MinimumJerk

namespace Applications
namespace MinimumJerk
open ThreePasteFin MinimalOptimalControl MeasureTheory Set intervalIntegral

/-- Convert the original vector-valued admissibility conditions into the scalar position, velocity, acceleration, and jerk chain. -/
theorem feasible_of_admissible {t0 tf : ℝ} {x0 xf : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u)
    (h : IsAdmissibleSolution t0 tf x0 xf f_min_jerk x u) :
    Feasible t0 tf (x0 0) (x0 1) (x0 2) (xf 0) (xf 1) (xf 2)
      (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ u t 0) := by
  refine ⟨(continuous_apply 0).comp hu.continuous, ?_, ?_, ?_,
    congrFun h.1 0, congrFun h.1 1, congrFun h.1 2,
    congrFun h.2.1 0, congrFun h.2.1 1, congrFun h.2.1 2⟩
  all_goals
    intro t ht
    have hd := (hx.differentiable one_ne_zero t).hasDerivAt
    rw [h.2.2 t ht.1 ht.2] at hd
  · simpa [f_min_jerk, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin] using
      hasDerivAt_pi.mp hd (0 : Fin 3)
  · simpa [f_min_jerk, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin] using
      hasDerivAt_pi.mp hd (1 : Fin 3)
  · simpa [f_min_jerk, Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin] using
      hasDerivAt_pi.mp hd (2 : Fin 3)

/-- The scalar cost equals the original Lagrange-type cost; the objective is unchanged. -/
theorem original_cost_eq (t0 tf : ℝ) (x : ℝ → Fin 3 → ℝ) (u : ℝ → Fin 1 → ℝ) :
    Fnm_J_u_Lagrange t0 tf g_min_jerk x u = cost t0 tf (fun t ↦ u t 0) := by
  unfold Fnm_J_u_Lagrange cost
  rw [← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro t _
  simp [g_min_jerk, xut, Three_fpasteFin, funmap_Three,
    Three_pasteFin, Three_pasteFin_fstsnd_trd, pasteFin]
  ring

def unitState (t : ℝ) : Fin 3 → ℝ :=
  ![unitQuintic.position t, unitQuintic.velocity t, unitQuintic.acceleration t]

def unitControl (t : ℝ) : Fin 1 → ℝ := fun _ ↦ unitQuintic.jerk t

lemma unitState_contDiff : ContDiff ℝ 1 unitState := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [unitState, unitQuintic, Quintic.position, Quintic.velocity,
    Quintic.acceleration] <;> fun_prop

lemma unitControl_contDiff : ContDiff ℝ 1 unitControl := by
  apply contDiff_pi.mpr
  intro i
  simp [unitControl, unitQuintic, Quintic.jerk]
  fun_prop

/-- The normalized candidate satisfies the admissibility conditions of the original problem interface. -/
theorem unit_original_admissible :
    IsAdmissibleSolution 0 1 ![0,0,0] ![1,0,0] f_min_jerk unitState unitControl := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [unitState]
  · ext i; fin_cases i <;> norm_num [unitState]
  · intro t _ _
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt unitQuintic.position (unitQuintic.velocity t) t
      exact unitQuintic.hasDerivAt_position t
    · change HasDerivAt unitQuintic.velocity (unitQuintic.acceleration t) t
      exact unitQuintic.hasDerivAt_velocity t
    · change HasDerivAt unitQuintic.acceleration (unitQuintic.jerk t) t
      exact unitQuintic.hasDerivAt_acceleration t

/-- Paper Section 4 (original numbering): feasibility of the analytical solution, exact optimal cost, and uniqueness among all original C¹ feasible state-control pairs.
This theorem assumes neither the stationarity condition `h_stationary` nor polynomial competing trajectories. -/
theorem minimum_jerk_paper_global_optimum
    {x : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u)
    (h : IsAdmissibleSolution 0 1 ![0,0,0] ![1,0,0] f_min_jerk x u) :
    Fnm_J_u_Lagrange 0 1 g_min_jerk unitState unitControl = 360 ∧
    360 ≤ Fnm_J_u_Lagrange 0 1 g_min_jerk x u ∧
    (Fnm_J_u_Lagrange 0 1 g_min_jerk x u = 360 →
      EqOn x unitState (Icc 0 1) ∧ EqOn u unitControl (Icc 0 1)) := by
  have hscalar : Feasible 0 1 0 0 0 1 0 0
      (fun t ↦ x t 0) (fun t ↦ x t 1) (fun t ↦ x t 2) (fun t ↦ u t 0) :=
    feasible_of_admissible hx hu h
  have hmin := unit_unique_global_optimum hscalar
  rw [unit_cost] at hmin
  rw [original_cost_eq, original_cost_eq]
  refine ⟨unit_cost, hmin.1, ?_⟩
  intro hc
  obtain ⟨hs, hv, ha, hu'⟩ := hmin.2 hc
  constructor
  · intro t ht
    ext i
    fin_cases i
    · exact hs ht
    · exact hv ht
    · exact ha ht
  · intro t ht
    ext i
    fin_cases i
    exact hu' ht

/-- Derive the quintic polynomial form in Section 4.3 (original numbering) from the preceding Hamiltonian application theorem. -/
theorem canonical_equations_give_quintic {t0 tf : ℝ} (ht : t0 < tf)
    {x0 xf : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ}
    {p : ℝ → Fin 3 → ℝ}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p)
    (h : IsAdmissibleSolution t0 tf x0 xf f_min_jerk x u)
    (hcanonical : ∀ t ∈ Icc t0 tf,
      control_eq_mj u p t ∧ costate_eq_mj p t) :
    ∃ q : Quintic, EqOn (fun t ↦ x t 0) q.position (Icc t0 tf) ∧
      EqOn (fun t ↦ x t 1) q.velocity (Icc t0 tf) ∧
      EqOn (fun t ↦ x t 2) q.acceleration (Icc t0 tf) ∧
      EqOn (fun t ↦ u t 0) q.jerk (Icc t0 tf) := by
  have hsc := feasible_of_admissible hx hu h
  apply canonical_chain_is_quintic ht _ _ _ _ (fun t ↦ p t 0) (fun t ↦ p t 1)
    (fun t ↦ p t 2) hsc.position_derivative hsc.velocity_derivative hsc.acceleration_derivative
  · intro t hti
    have hd := (hasDerivAt_pi.mp (hp.differentiable one_ne_zero t).hasDerivAt) (0 : Fin 3)
    have hc : deriv (fun s ↦ p s (0 : Fin 3)) t = 0 := by
      convert! (hcanonical t hti).2.1 using 1
    have hi := HamiltonCanonicalEquations.deriv_component_eq p t (0 : Fin 3)
      (hp.differentiable one_ne_zero t)
    exact hd.congr_deriv (hi.symm.trans hc)
  · intro t hti
    have hd := (hasDerivAt_pi.mp (hp.differentiable one_ne_zero t).hasDerivAt) (1 : Fin 3)
    have hc : deriv (fun s ↦ p s (1 : Fin 3)) t = -p t (0 : Fin 3) := by
      convert! (hcanonical t hti).2.2.1 using 1
    have hi := HamiltonCanonicalEquations.deriv_component_eq p t (1 : Fin 3)
      (hp.differentiable one_ne_zero t)
    exact hd.congr_deriv (hi.symm.trans hc)
  · intro t hti
    have hd := (hasDerivAt_pi.mp (hp.differentiable one_ne_zero t).hasDerivAt) (2 : Fin 3)
    have hc : deriv (fun s ↦ p s (2 : Fin 3)) t = -p t (1 : Fin 3) := by
      convert! (hcanonical t hti).2.2.2 using 1
    have hi := HamiltonCanonicalEquations.deriv_component_eq p t (2 : Fin 3)
      (hp.differentiable one_ne_zero t)
    exact hd.congr_deriv (hi.symm.trans hc)
  · intro t hti
    exact (hcanonical t hti).1

/-- Prove existence, global optimality, and uniqueness for arbitrary endpoint position, velocity, and acceleration data and positive duration. -/
theorem general_boundary_unique_global_optimum
    (t0 tf s0 v0 a0 sf vf af : ℝ) (ht : t0 < tf) :
    ∃ q : Quintic, Feasible t0 tf s0 v0 a0 sf vf af
      q.position q.velocity q.acceleration q.jerk ∧
      ∀ s v a u, Feasible t0 tf s0 v0 a0 sf vf af s v a u →
        cost t0 tf q.jerk ≤ cost t0 tf u ∧
        (cost t0 tf u = cost t0 tf q.jerk →
          EqOn s q.position (Icc t0 tf) ∧ EqOn v q.velocity (Icc t0 tf) ∧
          EqOn a q.acceleration (Icc t0 tf) ∧ EqOn u q.jerk (Icc t0 tf)) := by
  let q := (boundaryQuintic (tf-t0) s0 v0 a0 sf vf af).shift t0
  have hq : Feasible t0 tf s0 v0 a0 sf vf af
      q.position q.velocity q.acceleration q.jerk :=
    boundaryQuintic_feasible t0 tf s0 v0 a0 sf vf af ht
  refine ⟨q, hq, ?_⟩
  intro s v a u h
  have h' : Feasible t0 tf (q.position t0) (q.velocity t0) (q.acceleration t0)
      (q.position tf) (q.velocity tf) (q.acceleration tf) s v a u := by
    simpa only [hq.initial_position, hq.initial_velocity, hq.initial_acceleration,
      hq.final_position, hq.final_velocity, hq.final_acceleration] using h
  exact ⟨global_minimum q ht h', unique_global_minimum q ht h'⟩

end MinimumJerk
end Applications

namespace Applications.MinimumJerk
open MeasureTheory Set intervalIntegral

/-- Velocity and acceleration obey the corresponding affine time and space scaling laws. -/
theorem rest_to_rest_velocity (t0 tf s0 sf t : ℝ) (ht : t0 < tf) :
    ((boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0).velocity t =
      (sf-s0)/(tf-t0) * unitQuintic.velocity ((t-t0)/(tf-t0)) := by
  rw [Quintic.shift_velocity]
  dsimp [boundaryQuintic, Quintic.velocity, unitQuintic]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

theorem rest_to_rest_acceleration (t0 tf s0 sf t : ℝ) (ht : t0 < tf) :
    ((boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0).acceleration t =
      (sf-s0)/(tf-t0)^2 * unitQuintic.acceleration ((t-t0)/(tf-t0)) := by
  rw [Quintic.shift_acceleration]
  dsimp [boundaryQuintic, Quintic.acceleration, unitQuintic]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

/-- Exact scaling formula for the minimum cost, including zero displacement. -/
theorem rest_to_rest_cost (t0 tf s0 sf : ℝ) (ht : t0 < tf) :
    cost t0 tf ((boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0).jerk =
      360*(sf-s0)^2/(tf-t0)^5 := by
  let q := (boundaryQuintic (tf-t0) s0 0 0 sf 0 0).shift t0
  have hq : Feasible t0 tf s0 0 0 sf 0 0 q.position q.velocity q.acceleration q.jerk :=
    boundaryQuintic_feasible t0 tf s0 0 0 sf 0 0 ht
  have hd : ∀ t ∈ uIcc t0 tf,
      HasDerivAt (q.boundaryForm q.position q.velocity q.acceleration) (q.jerk t^2) t := by
    intro t _
    simpa only [pow_two] using q.hasDerivAt_boundaryForm _ _ _ _ t
      (q.hasDerivAt_position t) (q.hasDerivAt_velocity t) (q.hasDerivAt_acceleration t)
  change cost t0 tf q.jerk = _
  unfold cost
  rw [integral_eq_sub_of_hasDerivAt hd ((q.continuous_jerk.pow 2).intervalIntegrable t0 tf)]
  simp only [Quintic.boundaryForm, hq.initial_position, hq.initial_velocity,
    hq.initial_acceleration, hq.final_position, hq.final_velocity, hq.final_acceleration,
    mul_zero, sub_zero, zero_add]
  dsimp [q, Quintic.crackle, Quintic.shift, boundaryQuintic]
  field_simp [sub_ne_zero.mpr ht.ne']
  ring

/-- A mathematical property of the velocity curve shown in Fig. 4 of the original manuscript. -/
theorem unit_velocity_nonnegative (t : ℝ) : 0 ≤ unitQuintic.velocity t := by
  rw [unit_velocity]
  have heq : 30*t^2-60*t^3+30*t^4 = 30*t^2*(1-t)^2 := by ring
  rw [heq]
  positivity

end Applications.MinimumJerk

namespace Applications.MinimumJerk
open Set MinimalOptimalControl

/-- Eq. (32) and the formulas obtained by integrating the three costate components in Section 4.3 (original numbering). -/
theorem costates_and_control_are_polynomials {t0 tf : ℝ} (ht : t0 < tf)
    (p0 p1 p2 u : ℝ → ℝ)
    (hp0 : ∀ t ∈ Icc t0 tf, HasDerivAt p0 0 t)
    (hp1 : ∀ t ∈ Icc t0 tf, HasDerivAt p1 (-p0 t) t)
    (hp2 : ∀ t ∈ Icc t0 tf, HasDerivAt p2 (-p1 t) t)
    (hu : ∀ t ∈ Icc t0 tf, u t = -p2 t) :
    ∃ C1 C2 C3 : ℝ, ∀ t ∈ Icc t0 tf,
      p0 t = C1 ∧ p1 t = -C1*t+C2 ∧
      p2 t = C1/2*t^2-C2*t+C3 ∧ u t = -C1/2*t^2+C2*t-C3 := by
  let q₀ : Quintic := ⟨0, 0, 0, -p2 t0/6, p1 t0/24, -p0 t0/120⟩
  let q := q₀.shift t0
  have hp0' : EqOn p0 (fun _ ↦ -q.crackle) (Icc t0 tf) := by
    apply eqOn_of_hasDerivAt_eq ht.le hp0 (fun t _ ↦ hasDerivAt_const t _)
    dsimp [q, q₀, Quintic.shift, Quintic.crackle]; ring
  have hp1' : EqOn p1 q.snap (Icc t0 tf) := by
    refine eqOn_of_hasDerivAt_eq ht.le ?_ (fun t _ ↦ q.hasDerivAt_snap t) ?_
    · intro t hti
      simpa only [hp0' hti, neg_neg] using hp1 t hti
    · dsimp [q, q₀, Quintic.shift, Quintic.snap]; ring
  have hp2' : EqOn p2 (fun t ↦ -q.jerk t) (Icc t0 tf) := by
    refine eqOn_of_hasDerivAt_eq ht.le ?_ (fun t _ ↦ (q.hasDerivAt_jerk t).neg) ?_
    · intro t hti
      simpa only [hp1' hti] using hp2 t hti
    · dsimp [q, q₀, Quintic.shift, Quintic.jerk]; ring
  refine ⟨-120*q.c5, 24*q.c4, -6*q.c3, ?_⟩
  intro t hti
  rw [hu t hti, hp0' hti, hp1' hti, hp2' hti]
  dsimp [Quintic.crackle, Quintic.snap, Quintic.jerk]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The original canonical equations and normalized endpoint conditions determine Eqs. (38)–(41) exactly (original numbering). -/
theorem unit_canonical_solution
    {x : ℝ → Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ} {p : ℝ → Fin 3 → ℝ}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p)
    (h : IsAdmissibleSolution 0 1 ![0,0,0] ![1,0,0] f_min_jerk x u)
    (hcanonical : ∀ t ∈ Icc 0 1,
      control_eq_mj u p t ∧ costate_eq_mj p t) :
    EqOn x unitState (Icc 0 1) ∧ EqOn u unitControl (Icc 0 1) := by
  obtain ⟨q, hs, hv, ha, hj⟩ :=
    canonical_equations_give_quintic (by norm_num : (0:ℝ)<1) hx hu hp h hcanonical
  have hsc := feasible_of_admissible hx hu h
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hq : q = unitQuintic := coefficients_unique q unitQuintic (by norm_num)
    (((hs h0).symm.trans hsc.initial_position).trans unit_feasible.initial_position.symm)
    (((hv h0).symm.trans hsc.initial_velocity).trans unit_feasible.initial_velocity.symm)
    (((ha h0).symm.trans hsc.initial_acceleration).trans unit_feasible.initial_acceleration.symm)
    (((hs h1).symm.trans hsc.final_position).trans unit_feasible.final_position.symm)
    (((hv h1).symm.trans hsc.final_velocity).trans unit_feasible.final_velocity.symm)
    (((ha h1).symm.trans hsc.final_acceleration).trans unit_feasible.final_acceleration.symm)
  subst q
  constructor
  · intro t ht
    ext i
    fin_cases i
    · exact hs ht
    · exact hv ht
    · exact ha ht
  · intro t ht
    ext i
    fin_cases i
    exact hj ht

end Applications.MinimumJerk

namespace Applications.MinimumJerk
open Set MinimalOptimalControl

/-- The standard template is a weak local minimizer of the original constrained problem. -/
theorem unit_original_weakLocalMin :
    IsOriginalWeakLocalMin 0 1 ![0,0,0] ![1,0,0] f_min_jerk g_min_jerk
      unitState unitControl := by
  refine ⟨unit_original_admissible, 1, zero_lt_one, ?_⟩
  intro x u hx hu h _
  obtain ⟨hcost, hbound, _⟩ := minimum_jerk_paper_global_optimum hx hu h
  rw [hcost]
  exact hbound

/-- Reuse the application theorem deriving the physical equations from original weak local minimality, together with the uniqueness result in Section 4.3 (original numbering),
to determine the normalized trajectory without the stationarity hypothesis `h_stationary`. -/
theorem minimum_jerk_localMin_is_unit
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (M : RegularEndpointModel U 0 1 ![0,0,0] f_min_jerk g_min_jerk)
    (hmin : IsOriginalWeakLocalMin 0 1 ![0,0,0] ![1,0,0] f_min_jerk g_min_jerk
      (M.state M.base) (M.control M.base)) :
    EqOn (M.state M.base) unitState (Icc 0 1) ∧
      EqOn (M.control M.base) unitControl (Icc 0 1) := by
  obtain ⟨p, hp, hcanonical⟩ := ultimate_minimum_jerk_physics_of_localMin (by norm_num) M
   contDiff_f_min_jerk contDiff_g_min_jerk hmin
  exact unit_canonical_solution
    (M.state_smooth M.base) (M.control_smooth M.base) hp hmin.1 hcanonical

end Applications.MinimumJerk
