# OptimalControl4

**A Formal Verification Framework for Minimal Optimal Control and Its Applications**

This project develops a formal verification framework for fixed-time, fixed-endpoint optimal control problems without additional pointwise state or control constraints. The library formalizes functional variations, finite-dimensional Hamiltonian gradients, differentiation under the integral, and normal first-order necessary conditions. A minimum jerk trajectory planning example demonstrates the application of the framework and includes separate proofs of feasibility, global optimality, and uniqueness.

The original public GitHub repository is [wyj0707/Minimal-Optimal-Control](https://github.com/wyj0707/Minimal-Optimal-Control). This source archive preserves the research declarations and proof code in the supplied seven modules.

## 1. Requirements and reproducibility

| Component | Pinned version or revision |
|---|---|
| Lean | `v4.32.0` (`leanprover/lean4:v4.32.0`) |
| Mathlib | `v4.32.0` |
| Mathlib commit | `81a5d257c8e410db227a6665ed08f64fea08e997` |
| Build system | Lake, supplied with the pinned Lean toolchain |
| Dependency lock file | `lake-manifest.json` |

The toolchain and dependency versions are taken from the original repository's configuration. The manifest records the exact revisions of Mathlib and its transitive dependencies. Git and Internet access are required for the initial setup. The Mathlib binary cache is optional but strongly recommended to avoid building Mathlib entirely from source.

## 2. Build and run the formal verification

### Step 1. Install Lean and Elan

Install the Lean toolchain manager [Elan](https://github.com/leanprover/elan) using the instructions for your operating system. For interactive proof inspection, install [Visual Studio Code](https://code.visualstudio.com/) and the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4). Ensure that the `elan`, `lean`, `lake`, and `git` commands are available in your terminal.

### Step 2. Obtain the source

For the archive, extract the ZIP file and open a terminal in its `OptimalControl` directory, which contains `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json`.

Alternatively, to obtain the original repository version, use:

```bash
git clone https://github.com/wyj0707/Minimal-Optimal-Control.git
cd Minimal-Optimal-Control
```

The clone follows the repository's current contents; to reproduce this snapshot, use the files in this archive. Do not open only an individual `.lean` file as an isolated project, because the imports rely on the Lake project structure.

### Step 3. Prepare the pinned toolchain and dependencies

From the project root, run:

```bash
elan toolchain install leanprover/lean4:v4.32.0
lean --version
lake --version
lake exe cache get
```

The `lean-toolchain` file selects the project-specific Lean version. `lake exe cache get` retrieves the Mathlib binary cache for the resolved dependency revisions. Keep `lake-manifest.json` unchanged for reproducibility; avoid a routine `lake update`, which may change dependency resolution. If the binary cache is unavailable, `lake build` can build the required dependencies from source, although this may take substantially longer.

### Step 4. Check the entire library

```bash
lake build
```

The supplied library entry point `MinimalOptimalControl.lean` imports all seven research modules. Consequently, the default library target checks their definitions, theorem statements, and proof terms. A successful build indicates that Lean has accepted the modules; warnings should also be inspected. This is a theorem-proving project, not a numerical simulation or standalone executable, so there is no separate program to launch after building.

To check the main theoretical development and application individually after building the library:

```bash
lake env lean OptimalControl/MinimalOptimalControl.lean
lake env lean OptimalControl/Applications.lean
```

### Step 5. Inspect proofs interactively

Open the project root in VS Code and open `OptimalControl/MinimalOptimalControl.lean` or `OptimalControl/Applications.lean`. The Lean InfoView displays the local context, proof goals, and diagnostics. If imports cannot be resolved, confirm that VS Code is opened at the directory containing the Lake configuration and that `lake build` has completed successfully.

### Step 6. Reproduce the axiom audit

After a successful build, run:

```bash
lake env lean checks/AxiomAudit.lean
```

This file contains `#print axioms` commands for the principal variational, multiplier, adjoint, optimal-control, and minimum jerk results. See Section 5 for the expected axiom dependencies and the scope of the audit.

## 3. Project structure

```text
OptimalControl/
├── README.md
├── lean-toolchain
├── lakefile.toml
├── lake-manifest.json
├── OptimalControl.lean                # Library entry point
├── OptimalControl/
│   ├── ThreePasteFin.lean               # Vector concatenation and projections
│   ├── Functional.lean                  # Functionals and Gâteaux variation
│   ├── FnSampleVariationProblem.lean    # Classical calculus of variations
│   ├── LegendreTransformation.lean      # Coordinate gradients and linear algebra
│   ├── HamiltonCanonicalEquations.lean  # Auxiliary gradient/derivative identities
│   ├── MinimalOptimalControl.lean       # Main optimal control framework
│   └── Applications.lean                # Minimum jerk trajectory planning
└── checks/
    └── AxiomAudit.lean                  # Reproducible principal-theorem audit
```

### 3.1. `ThreePasteFin.lean`

Provides the finite-dimensional coordinate representation used throughout the project. It defines two-, three-, and four-component concatenation maps for `Fin n → α`, corresponding extraction maps, and pointwise concatenation of vector-valued functions. It establishes algebraic and analytical properties of these constructions, including decomposition and reconstruction, injectivity, linearity, continuity, and compatibility with derivatives. Representative definitions are `pasteFin`, `Three_pasteFin`, `Three_fpasteFin`, `Four_pasteFin`, and `Four_fpasteFin`.

### 3.2. `Functional.lean`

Introduces the functional-analysis foundations, including linear functionals, subspaces, affine sets, Gâteaux variations in filter and epsilon–delta form, and stationarity at functional extrema. It also contains corrected nonvacuous directional-variation interfaces and a common continuous-linear-map formulation for multiple variation directions. Representative declarations include `HasGateauxVariation_nhds_corrected`, `GateauxDifferentiableAtOnDirections`, and `Gateaux_extremum_component_zero`. The original namespace `Funcational` is preserved for compatibility with existing imports and declarations.

### 3.3. `FnSampleVariationProblem.lean`

Formalizes the classical fixed-endpoint variational problem in one and finitely many state dimensions. The development includes perturbed trajectories, directional and Fréchet derivatives, measurability, integrability, differentiation under the integral sign, integration by parts, and the fundamental lemma of the calculus of variations. It establishes Euler–Lagrange-type necessary conditions and relates Gâteaux variations to integral representations. The fundamental lemma `variation_fundamental_lemma_LT_closed_interval` is reused in the optimal-control development.

### 3.4. `LegendreTransformation.lean`

Provides auxiliary finite-dimensional differential and linear-algebraic constructions used by the later modules. It defines the coordinate gradient `grad_in_Fn` by applying the Fréchet derivative to standard basis vectors and introduces `Fn_dotProductLinear`. Further lemmas cover vector decomposition, matrix invertibility, and an injectivity/left-inverse characterization. The module retains its original filename and namespace.

### 3.5. `HamiltonCanonicalEquations.lean`

Contains auxiliary identities for coordinate gradients and derivatives, including `grad_in_Fn_add`, `grad_in_Fn_const`, `grad_in_Fn_dotProduct_right`, and `deriv_component_eq`. These results support the Hamiltonian calculations in `MinimalOptimalControl.lean`; the full control Hamiltonian and canonical-equation predicates are defined in that latter module.

### 3.6. `MinimalOptimalControl.lean`

Contains the main theoretical development of the paper. It defines the Lagrange performance index, admissible solutions, variational boundary conditions, the augmented functional, the control Hamiltonian function, and the control, state, and costate equations. It verifies Hamiltonian regularity, gradient identities, state and control first-variation formulas, and the implication from Gâteaux stationarity to the Hamiltonian canonical equations. The module also includes piecewise-regularity and adjoint ODE constructions.

The main result `minimal_optimal_control_problem_of_localMin` derives a continuously differentiable costate and the Hamiltonian canonical equations from weak local minimality under the explicit assumptions of `RegularEndpointModel`. The latter packages trajectory parameterization, continuity at the base point, dynamics and initial conditions, strict Fréchet derivatives of the endpoint and cost maps, surjectivity of the endpoint derivative, and tangent coverage with derivative compatibility. The normal multiplier theorem and the adjoint construction are used to establish augmented stationarity; neither stationarity nor costate existence is assumed in the main theorem.

The existence of a suitable regular endpoint model is an explicit hypothesis, rather than a result asserted for every continuously differentiable dynamical system.

### 3.7. `Applications.lean`

Instantiates the general optimal control framework for the minimum jerk problem with three state coordinates and one control coordinate. It defines the dynamics and quadratic running cost, proves the model-specific Hamiltonian gradient identities, and derives the stationary control and costate equations. The subsequent development integrates the canonical equations to obtain polynomial trajectories and defines a feasible trajectory class that does not restrict competitors to polynomials.

The energy gap identity yields global optimality and uniqueness for trajectories with the same six endpoint data. The module also contains the normalized rest-to-rest quintic solution, exact cost results, arbitrary fixed-endpoint constructions, and affine scaling laws. These sufficiency and uniqueness results are established separately from the regular endpoint model used in the general necessary-condition theorem.

## 4. Principal formal results

The following declarations provide useful entry points for reviewing the formal proof development. Names are given as they appear in the source, including historical names and spellings.

| Result | Lean declaration |
|---|---|
| Fundamental lemma of the calculus of variations | `FnSampleVariationProblem.variation_fundamental_lemma_LT_closed_interval` |
| Normal infinite-dimensional Lagrange multiplier | `PaperEndpoint.normal_multiplier` |
| Continuous differentiability of the control Hamiltonian | `MinimalOptimalControl.control_hamiltonian_function'_contDiff` |
| State first-variation integral formula | `MinimalOptimalControl.grad_H_x'_deriv_integral_swap` |
| Control first-variation integral formula | `MinimalOptimalControl.grad_H_u'_deriv_integral_swap` |
| Costate existence with prescribed terminal value | `PaperAdjointHelpers.exists_contDiff_adjoint` |
| Costate existence and augmented stationarity | `MinimalOptimalControl.original_localMin_implies_gateaux_stationarity` |
| First-order necessary conditions from weak local minimality | `MinimalOptimalControl.minimal_optimal_control_problem_of_localMin` |
| Minimum-jerk reduction of the canonical equations | `Applications.min_jerk_canonical_equivalence` |
| Minimum-jerk necessary conditions from weak local minimality | `Applications.ultimate_minimum_jerk_physics_of_localMin` |
| Polynomial costates and control | `Applications.MinimumJerk.costates_and_control_are_polynomials` |
| Feasibility of the normalized trajectory | `Applications.MinimumJerk.unit_feasible` |
| Energy gap identity | `Applications.MinimumJerk.energy_gap` |
| Global optimality | `Applications.MinimumJerk.global_minimum` |
| Uniqueness | `Applications.MinimumJerk.unique_global_minimum` |
| General fixed-endpoint existence, optimality, and uniqueness | `Applications.MinimumJerk.general_boundary_unique_global_optimum` |

## 5. Proof scale and axiom dependencies

### Proof scale

The supplied research source consists of **seven Lean files, 15,142 lines of source text, and 317 explicit theorem/lemma declarations**. The original repository description reports over 14,000 lines and over 300 theorems/lemmas; the table below gives the updated static counts for the supplied snapshot. Line counts include comments and blank lines. The library entry point and audit file are not included in these statistics.

| Research module | Lines | Theorems / lemmas |
|---|---:|---:|
| `ThreePasteFin.lean` | 1,625 | 130 |
| `Functional.lean` | 834 | 31 |
| `FnSampleVariationProblem.lean` | 3,166 | 38 |
| `LegendreTransformation.lean` | 70 | 3 |
| `HamiltonCanonicalEquations.lean` | 42 | 4 |
| `MinimalOptimalControl.lean` | 8,096 | 59 |
| `Applications.lean` | 1,309 | 52 |
| **Total** | **15,142** | **317** |

### Axiom dependencies

According to the original project's reported `#print axioms` audit, the principal theorems depend only on Lean's standard axioms:

- `propext` (propositional extensionality);
- `Classical.choice` (classical choice);
- `Quot.sound` (quotient soundness).

No additional user-defined axioms or `sorry` placeholders were reported. A static inspection of the seven supplied research modules also found no active `axiom` or `constant` declarations and no active `sorry` or `admit` placeholders. The included `checks/AxiomAudit.lean` allows readers to repeat the transitive axiom-dependency check on principal theorems; dependencies should be a subset of the three standard axioms, and `sorryAx` should not appear.

**Validation status of this English-language archive:** the sequence of non-comment source spans in every research module was compared with the supplied original, and all seven comparisons passed. The line counts and declaration names were preserved. No Chinese ideographs remain in the seven research files. The pinned build and `#print axioms` audit have not been rerun in the translation environment because Lean and Lake are unavailable there. The original audit claim is therefore distinguished from the static checks performed on this archive.

## 6. Scope of the formalization

The principal necessary condition theorem concerns fixed-endpoint minimal optimal control under the stated smoothness and regular endpoint assumptions. The formal result does not claim a general Hamiltonian minimum or maximum condition for arbitrary constrained controls. In the minimum jerk example, global optimality and uniqueness are established independently through the energy gap identity, for feasible competitors satisfying the specified endpoint and regularity conditions.

The repository contains formal mathematical models and machine-checkable proofs. It does not provide a hardware controller or a numerical trajectory simulation executable.
