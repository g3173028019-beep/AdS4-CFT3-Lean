import AdS4CFT3.DiskQESAngularPrescribedSourceMeanSplit
import AdS4CFT3.DiskQESAngularRadialAffineExactQESExistence
import AdS4CFT3.DiskQESAngularPhysicalReferenceIndependence

/-!
# True radial comparison certificate transported to any complete physical periodic reference
The existing prescribed small radial exact QES has
its own genuine normalized area-current certificate.
Physical reference independence of the complete
gradient closure and height operator transfers the
actual all-periodic-test work to any supplied
reference disk. Its normalized angular current is
zero and its radial component is the actual exact
tail current divided by sqrt(weight), not a formal
radial approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialAffinePhysicalDualCurrent {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):DiskEnergyHilbert:=
  exactWeakAreaForceVector (diskEnergyVector (radial_affine_graph_physical S))

theorem actual_radial_affine_dual_certificate_any_reference {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F) (E : 0<eps):
    PhysicalAffineQESDualCertificate H P (radialAffineDiskForce S) eps (radialAffinePhysicalDualCurrent S) := by
  let G:=radial_affine_graph_physical S
  let Q:=radial_affine_graph_periodic eps F
  let v:=radialAffineExactWeakQES S
  have U:=actual_small_radial_affine_exact_residual S E
  have J:=actual_exact_affine_qes_current_certificate G Q (radialAffineDiskForce S) E.ne' v U
  refine ⟨J.1,?_⟩
  intro w
  let z:=periodicPhysicalReferenceTransport H P G Q w
  have A:=J.2 z
  change inner ℝ (radialAffinePhysicalDualCurrent S) w.1+
    eps*inner ℝ (radialAffineDiskForce S) (periodicHeightOperator G Q z)=0 at A
  rwa [periodic_height_reference_independent H P G Q w] at A

theorem actual_radial_affine_dual_current_representatives {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    ((radialAffinePhysicalDualCurrent S) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      (fun x=>radialAffineStateCurrent eps F x.1/sqrt (radialWeight x.1)) ∧
    ((radialAffinePhysicalDualCurrent S) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun _=>0) := by
  let h:=radialAffinePhysicalGraph eps F
  let u:=diskEnergyVector (radial_affine_graph_physical S)
  obtain ⟨R,T⟩:=actual_weak_area_force_vector_representatives u
  have Q:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp (radial_affine_graph_physical S)).coeFn_toLp
  have A:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp (radial_affine_graph_physical S)).coeFn_toLp
  constructor
  · filter_upwards [R,Q,A,ae_actual_depth] with x RR U V X
    change ((exactWeakAreaForceVector u) 0) x=_
    rw [RR,U,V]
    unfold physicalWeightedR physicalWeightedA measuredGraphR measuredGraphA
    rw [radial_affine_graph_radial S X,radial_affine_graph_angular,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,
      mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
    let p:=radialWeight x.1
    let J:=radialAffineStateCurrent eps F x.1
    let r:=radialAffineChartSlope eps F x.1
    have G:0<p:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
    have B0:exactRadialAreaCurrent x.1 r=J:=radial_affine_exact_slope_current S X
    unfold exactRadialAreaCurrent at B0
    change sqrt p*r/sqrt (1+x.1^2*(p*r^2))=J/sqrt p
    have Z:0<sqrt (1+x.1^2*p*r^2):=sqrt_pos.mpr (by positivity)
    have E:sqrt (1+x.1^2*(p*r^2))=sqrt (1+x.1^2*p*r^2):=by congr 1;ring
    rw [E,←B0]
    change sqrt p*r/sqrt (1+x.1^2*p*r^2)=(p*r/sqrt (1+x.1^2*p*r^2))/sqrt p
    field_simp [(sqrt_pos.mpr G).ne',Z.ne']
    rw [sq_sqrt G.le]
    ring
  · filter_upwards [T,A] with x TT V
    change ((exactWeakAreaForceVector u) 1) x=0
    rw [TT,V]
    unfold physicalWeightedA measuredGraphA
    rw [radial_affine_graph_angular,mul_zero,zero_div]

theorem actual_radial_affine_dual_quantitative_saturation {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    ∀ᵐx ∂diskMeasure,x.1^2*(((radialAffinePhysicalDualCurrent S) 0 x)^2+
      ((radialAffinePhysicalDualCurrent S) 1 x)^2)≤(eps*radialAffineSourceNorm F)^2 := by
  obtain ⟨R,A⟩:=actual_radial_affine_dual_current_representatives S
  filter_upwards [R,A,ae_actual_depth] with x U V X
  rw [U,V,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,div_pow,
    sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)]
  have E:=radial_affine_current_uniform_gap S.epsNonneg S.sourceL2 X
  unfold radialAffineSmallSourceGap exactRadialCurrentGap at E
  rw [←mul_div_assoc]
  linarith only [E]

#print axioms actual_radial_affine_dual_certificate_any_reference
#print axioms actual_radial_affine_dual_current_representatives
end AdS4CFT3.DiskQES.Angular
