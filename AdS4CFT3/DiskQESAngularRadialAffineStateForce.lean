import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph
import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity
import AdS4CFT3.DiskQESAngularExactWeakQESStationarity
import AdS4CFT3.DiskQESAngularMeasuredModeMomentL2

/-!
# Actual prescribed radial bulk-state affine force and exact area work
The prescribed radial source is promoted to the genuine
physical disk L² height force, constant in the full
physical angular circle. Its supplied affine state entropy
is an actual linear functional with exact directional
force. For the constructed nonlinear radial physical
graph the exact nonpolynomial area work density against
any actual physical test equals J(t) times its true
radial derivative, almost everywhere in the actual disk
measure. No restriction of the trial to radial graphs
is made.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem radial_affine_disk_source_memLp {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):MemLp (fun x:ℝ×ℝ=>F x.1) 2 diskMeasure :=
  S.sourceL2.comp_fst fullCircleVolume

def radialAffineDiskForce {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):DiskGradientL2 :=
  (radial_affine_disk_source_memLp S).toLp (fun x=>F x.1)

def radialAffineStateEntropy {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (z : DiskGradientL2):ℝ:=inner ℝ (radialAffineDiskForce S) z

theorem radial_affine_state_entropy_directional_force {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (z : DiskGradientL2):
    StateDirectionalForceAt (radialAffineStateEntropy S) z (radialAffineDiskForce S) := by
  intro w
  have E:(fun s:ℝ=>radialAffineStateEntropy S (z+s • w))=
      fun s=>inner ℝ (radialAffineDiskForce S) z+s*inner ℝ (radialAffineDiskForce S) w:=by
    funext s
    unfold radialAffineStateEntropy
    rw [inner_add_right,real_inner_smul_right]
  rw [E]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ (radialAffineDiskForce S) w)).const_add
    (inner ℝ (radialAffineDiskForce S) z)

theorem radial_affine_state_entropy_convex {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):ConvexOn ℝ univ (radialAffineStateEntropy S) := by
  refine ⟨convex_univ,?_⟩
  intro x X y Y a b A B AB
  unfold radialAffineStateEntropy
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rfl

theorem actual_radial_affine_exact_area_work_density {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    actualWeakAreaDirectionalDensity (diskEnergyVector (radial_affine_graph_physical S)) (diskEnergyVector G)=ᵐ[diskMeasure]
      (fun x=>radialAffineStateCurrent eps F x.1*measuredGraphR g x) := by
  let h:=radialAffinePhysicalGraph eps F
  have H:=radial_affine_graph_physical S
  have R0:((diskEnergyVector H) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=
    (physical_weighted_R_memLp H).coeFn_toLp
  have A0:((diskEnergyVector H) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=
    (physical_weighted_A_memLp H).coeFn_toLp
  have R1:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=
    (physical_weighted_R_memLp G).coeFn_toLp
  have A1:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=
    (physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R0,A0,R1,A1,ae_actual_depth] with x R A RR AA X
  change actualWeakAreaDirectionalDensity (diskEnergyVector H) (diskEnergyVector G) x=_
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce
  simp only [zero_mul,add_zero]
  rw [R,A,RR,AA]
  unfold physicalWeightedR physicalWeightedA
  have V:measuredGraphR h x=radialAffineChartSlope eps F x.1:=radial_affine_graph_radial S X x.2
  have W:measuredGraphA h x=0:=radial_affine_graph_angular eps F x.1 x.2
  rw [V,W,mul_zero,zero_mul,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,add_zero]
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  rw [mul_pow,sq_sqrt P.le]
  have E:sqrt (radialWeight x.1)*radialAffineChartSlope eps F x.1*
      (sqrt (radialWeight x.1)*measuredGraphR g x)=
      radialWeight x.1*radialAffineChartSlope eps F x.1*measuredGraphR g x:=by
    rw [show sqrt (radialWeight x.1)*radialAffineChartSlope eps F x.1*
        (sqrt (radialWeight x.1)*measuredGraphR g x)=
        (sqrt (radialWeight x.1))^2*radialAffineChartSlope eps F x.1*measuredGraphR g x by ring,sq_sqrt P.le]
  rw [E]
  have C:=radial_affine_exact_slope_current S X
  unfold exactRadialAreaCurrent at C
  have L:(radialWeight x.1*radialAffineChartSlope eps F x.1*measuredGraphR g x)/
      sqrt (1+x.1^2*(radialWeight x.1*(radialAffineChartSlope eps F x.1)^2))=
      (radialWeight x.1*radialAffineChartSlope eps F x.1/
        sqrt (1+x.1^2*radialWeight x.1*(radialAffineChartSlope eps F x.1)^2))*measuredGraphR g x:=by
    rw [show x.1^2*(radialWeight x.1*(radialAffineChartSlope eps F x.1)^2)=
      x.1^2*radialWeight x.1*(radialAffineChartSlope eps F x.1)^2 by ring]
    ring
  rw [L,C]

theorem actual_radial_affine_area_work_integrable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>radialAffineStateCurrent eps F x.1*measuredGraphR g x) diskMeasure :=
  (exact_weak_area_directional_density_integrable (diskEnergyVector (radial_affine_graph_physical S)) (diskEnergyVector G)).congr
    (actual_radial_affine_exact_area_work_density S G)

theorem actual_radial_affine_state_work_integrable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>F x.1*measuredGraphHeight g x) diskMeasure :=
  (radial_affine_disk_source_memLp S).integrable_mul (physical_graph_height_memLp G)

#print axioms radial_affine_state_entropy_directional_force
#print axioms actual_radial_affine_exact_area_work_density
end AdS4CFT3.DiskQES.Angular
