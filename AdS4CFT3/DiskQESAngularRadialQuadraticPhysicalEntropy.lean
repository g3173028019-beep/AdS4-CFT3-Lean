import AdS4CFT3.DiskQESAngularRadialQuadraticExactExistence
import AdS4CFT3.DiskQESAngularRadialAffineExactPhysicalEntropy

/-!
# Physical cut-off entropy minimum of the actual self-consistent quadratic-state QES
At a genuine closed-chart fixed point, the exact nonlinear
radial surface has the actual UV cubic conformal trace. Its
physical z-cutoff area minus the actual vacuum divergence
and plus the prescribed non-affine physical state entropy
converges. The limiting entropy minimizes against every
complete periodic competitor represented by a measurable
height with the physical rim trace. The state term is
evaluated at the canonical actual measured height.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialQuadraticExactPhysicalRegulatedEntropy {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall) (p : ℝ):ℝ :=
  let F:=radialQuadraticSource F0 l v.1
  let T:=radial_quadratic_feedback_affine_source S v
  let h:=radialAffinePhysicalGraph eps F
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps F
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-
    2*π/(p*eps)+radialQuadraticStateEntropy S (periodicHeightOperator H P (radialAffineExactWeakQES T))

theorem actual_radial_quadratic_exact_physical_entropy_limit {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):
    let F:=radialQuadraticSource F0 l v.1
    let T:=radial_quadratic_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES T
    Tendsto (radialQuadraticExactPhysicalRegulatedEntropy S v) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) u eps)) := by
  dsimp only
  let F:=radialQuadraticSource F0 l v.1
  let T:=radial_quadratic_feedback_affine_source S v
  let h:=radialAffinePhysicalGraph eps F
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES T
  have C:0≤16*radialAffineSlopeEnergyScale eps F:=mul_nonneg (by norm_num) (radial_affine_slope_energy_scale_nonneg T)
  have L:=actual_nonradial_three_halves_physical_finite_part H.measuredHeight
    (actual_uniform_half_log_radius_trace C (fun t T0 φ=>radial_affine_graph_uniform_half_trace T T0 φ)) H.finiteQuad
  rw [←weak_physical_area_agrees_actual H] at L
  have E:=(L.div_const eps).add_const (radialQuadraticStateEntropy S (periodicHeightOperator H P u))
  have Z:(-2*π+weakPhysicalAreaDefect (diskEnergyVector H))/eps+
      radialQuadraticStateEntropy S (periodicHeightOperator H P u)=
      -2*π/eps+actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) u eps:=by
    unfold actualExactWeakGeneralizedEntropy
    change _= -2*π/eps+ (weakPhysicalAreaDefect (diskEnergyVector H)/eps+
      radialQuadraticStateEntropy S (periodicHeightOperator H P u))
    ring
  rw [Z] at E
  apply E.congr
  intro p
  unfold radialQuadraticExactPhysicalRegulatedEntropy
  ring

theorem actual_radial_quadratic_exact_direct_cutoff_minimum {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t)
    (w : periodicPhysicalClosure (radial_affine_graph_physical (radial_quadratic_feedback_affine_source S v))
      (radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)))
    {g : ℝ×ℝ→ℝ} (M : Measurable g)
    (G : g=ᵐ[diskMeasure] (periodicHeightOperator
      (radial_affine_graph_physical (radial_quadratic_feedback_affine_source S v))
      (radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)) w:DiskGradientL2))
    {C : ℝ} (C0 : 0≤C) (B : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t):
    let F:=radialQuadraticSource F0 l v.1
    let T:=radial_quadratic_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES T
    let a:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) u eps
    let b:=-2*π/eps+actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) w eps
    Tendsto (radialQuadraticExactPhysicalRegulatedEntropy S v) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      Tendsto (fun p=>exactStateDirectRegulatedEntropy H P (radialQuadraticStateEntropy S) w g eps p)
        (𝓝[>] (0:ℝ)) (𝓝 b) ∧ a≤b := by
  dsimp only
  let F:=radialQuadraticSource F0 l v.1
  let T:=radial_quadratic_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES T
  refine ⟨actual_radial_quadratic_exact_physical_entropy_limit S v,
    actual_exact_weak_state_direct_cutoff_limit H P _ w M C0 B eps,?_⟩
  apply add_le_add (le_refl _)
  exact actual_convex_state_exact_qes_global_minimum H P (radialQuadraticStateEntropy S)
      (physical_local_quadratic_state_entropy_convex _ S.lambdaNonneg)
      (radialQuadraticStateForce S) (physical_local_quadratic_state_directional_force _ _) S.epsPos u
        (actual_radial_quadratic_exact_qes_residual S v V) w

#print axioms actual_radial_quadratic_exact_physical_entropy_limit
#print axioms actual_radial_quadratic_exact_direct_cutoff_minimum
end AdS4CFT3.DiskQES.Angular
