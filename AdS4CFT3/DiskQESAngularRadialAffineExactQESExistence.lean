import AdS4CFT3.DiskQESAngularRadialAffineAllTestFlux
import AdS4CFT3.DiskQESAngularExactQESDirectCutoffMinimum

/-!
# Actual nonperturbative weak QES existence for prescribed small radial state source
Take an explicitly supplied actual affine state entropy
with radial L² source F, interior continuity, and
ε‖F‖₂<1. The constructed true radial finite physical graph
inverts the exact nonlinear area current. Its actual
residual pairs to zero against every physical periodic
trial by the genuine radial integration-by-parts/Fubini
equation. Density transfers to the complete periodic
physical weak space, so this is an actual exact residual
zero. The true affine state force is convex/monotone;
conditional strict uniqueness and global weak minimization
therefore give an actual existence-and-uniqueness result
for this stated small-source state class. No generic
H¹ coercivity, general state assumptions, or QFT entropy
computation is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialAffineExactWeakQES {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    periodicPhysicalClosure (radial_affine_graph_physical S) (radial_affine_graph_periodic eps F) :=
  periodicLeadingVector (radial_affine_graph_physical S) (radial_affine_graph_periodic eps F)

theorem actual_radial_affine_area_pair_all_tests {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    let H:=radial_affine_graph_physical S
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES S
    let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
    inner ℝ (exactPeriodicAreaForce H P u) v+
      eps*inner ℝ (radialAffineDiskForce S) (periodicHeightOperator H P v)=0 := by
  dsimp only
  let H:=radial_affine_graph_physical S
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES S
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
  rw [actual_exact_periodic_area_force_pair,periodic_height_operator_actual H P G Q]
  change actualWeakAreaDirectionalVariation (diskEnergyVector H) (diskEnergyVector G)+
    eps*inner ℝ (radialAffineDiskForce S) (diskPhysicalHeightL2 G)=0
  unfold actualWeakAreaDirectionalVariation radialAffineDiskForce diskPhysicalHeightL2
  rw [actual_L2_inner_real,integral_congr_ae (actual_radial_affine_exact_area_work_density S G)]
  exact actual_radial_affine_all_test_weak_equation S G

theorem actual_small_radial_affine_exact_residual {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (E : 0<eps):
    exactPeriodicQESResidual (radial_affine_graph_physical S) (radial_affine_graph_periodic eps F)
      (radialAffineExactWeakQES S) (radialAffineDiskForce S) eps=0 := by
  let H:=radial_affine_graph_physical S
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES S
  let r:=exactPeriodicQESResidual H P u (radialAffineDiskForce S) eps
  have W:∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,∀Q : CirclePeriodicGraph g,
      inner ℝ r.1 (diskEnergyVector G)=0:=by
    intro g G Q
    let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
    change inner ℝ r v=0
    unfold r exactPeriodicQESResidual
    rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,periodic_height_force_pair]
    have A:=actual_radial_affine_area_pair_all_tests S G Q
    change inner ℝ (exactPeriodicAreaForce H P u) v+
      eps*inner ℝ (radialAffineDiskForce S) (periodicHeightOperator H P v)=0 at A
    field_simp [E.ne']
    linarith only [A]
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H P r.2
  have K:Tendsto (fun _ : ℕ=>r.1) atTop (𝓝 r.1):=tendsto_const_nhds
  have N:=K.inner (𝕜:=ℝ) L
  have Z:Tendsto (fun n=>inner ℝ r.1 (diskEnergyVector (g n).2.1)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro n
    exact (W (g n).1 (g n).2.1 (g n).2.2).symm
  have R:inner ℝ r r=0:=tendsto_nhds_unique N Z
  rw [real_inner_self_eq_norm_sq] at R
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp R)

theorem actual_small_radial_affine_qes_exists_unique {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (E : 0<eps):
    let H:=radial_affine_graph_physical S
    let P:=radial_affine_graph_periodic eps F
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u (radialAffineDiskForce S) eps=0 := by
  dsimp only
  let H:=radial_affine_graph_physical S
  let P:=radial_affine_graph_periodic eps F
  let u:=radialAffineExactWeakQES S
  have U:=actual_small_radial_affine_exact_residual S E
  refine ⟨u,U,?_⟩
  intro v V
  exact exact_monotone_state_qes_unique H P (fun _=>radialAffineDiskForce S)
    (by intro x y;simp) E v u V U

theorem actual_small_radial_affine_qes_global_minimum {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (E : 0<eps):
    let H:=radial_affine_graph_physical S
    let P:=radial_affine_graph_periodic eps F
    let u:=radialAffineExactWeakQES S
    ∀v:periodicPhysicalClosure H P,
      actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) u eps≤
      actualExactWeakGeneralizedEntropy H P (radialAffineStateEntropy S) v eps :=
  actual_convex_state_exact_qes_global_minimum (radial_affine_graph_physical S)
    (radial_affine_graph_periodic eps F) _ (radial_affine_state_entropy_convex S)
    (fun _=>radialAffineDiskForce S) (radial_affine_state_entropy_directional_force S) E _
    (actual_small_radial_affine_exact_residual S E)

#print axioms actual_small_radial_affine_exact_residual
#print axioms actual_small_radial_affine_qes_exists_unique
#print axioms actual_small_radial_affine_qes_global_minimum
end AdS4CFT3.DiskQES.Angular
