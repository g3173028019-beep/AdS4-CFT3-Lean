import AdS4CFT3.DiskQESAngularCompatibleNonradialFluxModel

/-!
# Exact full physical weak area/state work of a compatible nonradial flux graph
The actual measured weighted gradient of the constructed
graph produces both given nonlinear momenta; the true
nonpolynomial area derivative against any actual physical
test is therefore exactly the two-component current work.
The supplied affine physical state force is the actual
divergence divided by ε, which precisely cancels that
area variation by the genuine compact periodic Green
identity. Both radial and angle components and the actual
full measured disk normalization are retained.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem compatible_nonradial_flux_exact_area_work_density {a b : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (G : PhysicalFiniteGraph g):
    actualWeakAreaDirectionalDensity (diskEnergyVector (compatible_nonradial_flux_graph_physical S))
      (diskEnergyVector G)=ᵐ[diskMeasure]
      (fun x=>compactCurrentRadialWeakWork J g x+compactCurrentAngularWeakWork K g x) := by
  let h:=compatibleNonradialFluxGraph a J K
  let H:=compatible_nonradial_flux_graph_physical S
  have R0:((diskEnergyVector H) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have A0:((diskEnergyVector H) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  have R1:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
  have A1:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R0,A0,R1,A1,ae_actual_depth] with x R A RR AA X
  change actualWeakAreaDirectionalDensity (diskEnergyVector H) (diskEnergyVector G) x=_
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce
  simp only [zero_mul,add_zero]
  rw [R,A,RR,AA]
  unfold physicalWeightedR physicalWeightedA
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  rw [mul_pow,mul_pow,sq_sqrt P.le,sq_sqrt W.le]
  have E0:sqrt (radialWeight x.1)*measuredGraphR h x*(sqrt (radialWeight x.1)*measuredGraphR g x)=
      radialWeight x.1*measuredGraphR h x*measuredGraphR g x:=by
    rw [show sqrt (radialWeight x.1)*measuredGraphR h x*(sqrt (radialWeight x.1)*measuredGraphR g x)=
      (sqrt (radialWeight x.1))^2*measuredGraphR h x*measuredGraphR g x by ring,sq_sqrt P.le]
  have E1:sqrt (angularWeight x.1)*measuredGraphA h x*(sqrt (angularWeight x.1)*measuredGraphA g x)=
      angularWeight x.1*measuredGraphA h x*measuredGraphA g x:=by
    rw [show sqrt (angularWeight x.1)*measuredGraphA h x*(sqrt (angularWeight x.1)*measuredGraphA g x)=
      (sqrt (angularWeight x.1))^2*measuredGraphA h x*measuredGraphA g x by ring,sq_sqrt W.le]
  rw [E0,E1,←actual_nonradial_gram_root_weight_pair X]
  have Q: (radialWeight x.1*measuredGraphR h x*measuredGraphR g x+
      angularWeight x.1*measuredGraphA h x*measuredGraphA g x)/
      gramRoot x.1 (measuredGraphR h x) (measuredGraphA h x)=
      radialMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)*measuredGraphR g x+
      angularMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)*measuredGraphA g x:=by
    unfold radialMomentum angularMomentum
    ring
  rw [Q]
  obtain ⟨J0,K0⟩:=compatible_nonradial_flux_graph_exact_momenta S X x.2
  change radialMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)=J x.1 x.2 at J0
  change angularMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)=K x.1 x.2 at K0
  rw [J0,K0]
  rfl

theorem compatible_nonradial_flux_state_work {a b eps : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps) (G : PhysicalFiniteGraph g):
    eps*inner ℝ (compatibleNonradialStateForce S eps) (diskPhysicalHeightL2 G)=
      ∫x,(compactCurrentRadialDiv J x+compactCurrentAngularDiv K x)*measuredGraphHeight g x ∂diskMeasure := by
  unfold compatibleNonradialStateForce diskPhysicalHeightL2
  rw [actual_L2_inner_real,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    unfold compatibleNonradialFluxSource
    field_simp [E.ne']

theorem actual_compatible_nonradial_all_periodic_test_equation {a b eps : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompatibleNonradialFluxModel a b J K) (E : 0<eps) (G : PhysicalFiniteGraph g) (P : CirclePeriodicGraph g):
    actualWeakAreaDirectionalVariation (diskEnergyVector (compatible_nonradial_flux_graph_physical S)) (diskEnergyVector G)+
      eps*inner ℝ (compatibleNonradialStateForce S eps) (diskPhysicalHeightL2 G)=0 := by
  unfold actualWeakAreaDirectionalVariation
  rw [integral_congr_ae (compatible_nonradial_flux_exact_area_work_density S G),compatible_nonradial_flux_state_work S E G]
  exact actual_compact_current_all_periodic_green S.current G P

#print axioms compatible_nonradial_flux_exact_area_work_density
#print axioms actual_compatible_nonradial_all_periodic_test_equation
end AdS4CFT3.DiskQES.Angular
