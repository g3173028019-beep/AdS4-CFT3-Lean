import AdS4CFT3.DiskQESAngularSmoothCompactPhysicalCurrentModel
import AdS4CFT3.DiskQESAngularCompatibleNonradialExactQES

/-!
# Actual physical exact QES for a compact current-divergence affine state
For an actual physical periodic graph whose true exact
radial/angular momenta are a supplied compact physical
current pair, the genuine affine state source given by
their measured divergence divided by ε cancels all
periodic physical tests. The result is exact full-space
weak QES stationarity and convex global weak minimization.
This task-specific state construction applies in
particular to any actual smooth compact chart graph by
computing its exact nonlinear physical current; it is
an explicit inverse-designed state model, not proof of
existence for arbitrary independent QFT state force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_compact_current_source_memLp {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (eps : ℝ):
    MemLp (compatibleNonradialFluxSource eps J K) 2 diskMeasure := by
  have H:=(S.radialDivL2.add S.angularDivL2).const_mul eps⁻¹
  have E:compatibleNonradialFluxSource eps J K=fun x=>eps⁻¹*((compactCurrentRadialDiv J+compactCurrentAngularDiv K) x):=by
    funext x
    unfold compatibleNonradialFluxSource
    rw [Pi.add_apply,div_eq_mul_inv,mul_comm]
  rw [E]
  exact H

def actualCompactCurrentStateForce {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (eps : ℝ):DiskGradientL2 :=
  (actual_compact_current_source_memLp S eps).toLp (compatibleNonradialFluxSource eps J K)

def actualCompactCurrentStateEntropy {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (eps : ℝ) (z : DiskGradientL2):ℝ:=
  inner ℝ (actualCompactCurrentStateForce S eps) z

theorem actual_compact_current_state_directional_force {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (eps : ℝ) (z : DiskGradientL2):
    StateDirectionalForceAt (actualCompactCurrentStateEntropy S eps) z (actualCompactCurrentStateForce S eps) := by
  intro w
  have E:(fun s:ℝ=>actualCompactCurrentStateEntropy S eps (z+s • w))=
      fun s=>inner ℝ (actualCompactCurrentStateForce S eps) z+s*inner ℝ (actualCompactCurrentStateForce S eps) w:=by
    funext s
    unfold actualCompactCurrentStateEntropy
    rw [inner_add_right,real_inner_smul_right]
  rw [E]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ (actualCompactCurrentStateForce S eps) w)).const_add
    (inner ℝ (actualCompactCurrentStateForce S eps) z)

theorem actual_compact_current_state_entropy_convex {a b : ℝ} {J K : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (eps : ℝ):
    ConvexOn ℝ univ (actualCompactCurrentStateEntropy S eps) := by
  refine ⟨convex_univ,?_⟩
  intro x X y Y c d C D CD
  unfold actualCompactCurrentStateEntropy
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rfl

theorem actual_graph_momenta_work_density {h g J K : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g)
    (P : ∀t∈Ioo (0:ℝ) 1,∀φ,
      radialMomentum t (graphRadial h t φ) (graphAngular h t φ)=J t φ ∧
      angularMomentum t (graphRadial h t φ) (graphAngular h t φ)=K t φ):
    actualWeakAreaDirectionalDensity (diskEnergyVector H) (diskEnergyVector G)=ᵐ[diskMeasure]
      (fun x=>compactCurrentRadialWeakWork J g x+compactCurrentAngularWeakWork K g x) := by
  have R0:((diskEnergyVector H) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have A0:((diskEnergyVector H) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  have R1:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
  have A1:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R0,A0,R1,A1,ae_actual_depth] with x R A RR AA X
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce
  simp only [zero_mul,add_zero]
  rw [R,A,RR,AA]
  unfold physicalWeightedR physicalWeightedA
  have B:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  rw [mul_pow,mul_pow,sq_sqrt B.le,sq_sqrt W.le]
  have E0:sqrt (radialWeight x.1)*measuredGraphR h x*(sqrt (radialWeight x.1)*measuredGraphR g x)=
      radialWeight x.1*measuredGraphR h x*measuredGraphR g x:=by
    rw [show sqrt (radialWeight x.1)*measuredGraphR h x*(sqrt (radialWeight x.1)*measuredGraphR g x)=
      (sqrt (radialWeight x.1))^2*measuredGraphR h x*measuredGraphR g x by ring,sq_sqrt B.le]
  have E1:sqrt (angularWeight x.1)*measuredGraphA h x*(sqrt (angularWeight x.1)*measuredGraphA g x)=
      angularWeight x.1*measuredGraphA h x*measuredGraphA g x:=by
    rw [show sqrt (angularWeight x.1)*measuredGraphA h x*(sqrt (angularWeight x.1)*measuredGraphA g x)=
      (sqrt (angularWeight x.1))^2*measuredGraphA h x*measuredGraphA g x by ring,sq_sqrt W.le]
  rw [E0,E1,←actual_nonradial_gram_root_weight_pair X]
  have Q:(radialWeight x.1*measuredGraphR h x*measuredGraphR g x+
      angularWeight x.1*measuredGraphA h x*measuredGraphA g x)/
      gramRoot x.1 (measuredGraphR h x) (measuredGraphA h x)=
      radialMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)*measuredGraphR g x+
      angularMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)*measuredGraphA g x:=by
    unfold radialMomentum angularMomentum
    ring
  rw [Q]
  obtain ⟨J0,K0⟩:=P x.1 X x.2
  change radialMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)=J x.1 x.2 at J0
  change angularMomentum x.1 (measuredGraphR h x) (measuredGraphA h x)=K x.1 x.2 at K0
  rw [J0,K0]
  rfl

theorem actual_compact_current_state_work {a b eps : ℝ} {J K g : ℝ→ℝ→ℝ}
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps) (G : PhysicalFiniteGraph g):
    eps*inner ℝ (actualCompactCurrentStateForce S eps) (diskPhysicalHeightL2 G)=
      ∫x,(compactCurrentRadialDiv J x+compactCurrentAngularDiv K x)*measuredGraphHeight g x ∂diskMeasure := by
  unfold actualCompactCurrentStateForce diskPhysicalHeightL2
  rw [actual_L2_inner_real,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by unfold compatibleNonradialFluxSource;field_simp [E.ne']

theorem actual_compact_current_all_test_qes_work {a b eps : ℝ} {h g J K : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps)
    (P : ∀t∈Ioo (0:ℝ) 1,∀φ,
      radialMomentum t (graphRadial h t φ) (graphAngular h t φ)=J t φ ∧
      angularMomentum t (graphRadial h t φ) (graphAngular h t φ)=K t φ):
    actualWeakAreaDirectionalVariation (diskEnergyVector H) (diskEnergyVector G)+
      eps*inner ℝ (actualCompactCurrentStateForce S eps) (diskPhysicalHeightL2 G)=0 := by
  unfold actualWeakAreaDirectionalVariation
  rw [integral_congr_ae (actual_graph_momenta_work_density H G P),actual_compact_current_state_work S E G]
  exact actual_compact_current_all_periodic_green S G Q

theorem actual_compact_current_qes_residual {a b eps : ℝ} {h J K : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h)
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps)
    (P : ∀t∈Ioo (0:ℝ) 1,∀φ,
      radialMomentum t (graphRadial h t φ) (graphAngular h t φ)=J t φ ∧
      angularMomentum t (graphRadial h t φ) (graphAngular h t φ)=K t φ):
    exactPeriodicQESResidual H Q (periodicLeadingVector H Q) (actualCompactCurrentStateForce S eps) eps=0 :=
  actual_periodic_exact_residual_of_all_test_work H Q _ _ E
    (fun g G Q0=>actual_compact_current_all_test_qes_work H G Q0 S E P)

theorem actual_compact_current_qes_global_minimum {a b eps : ℝ} {h J K : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h)
    (S : CompactPhysicalCurrentData a b J K) (E : 0<eps)
    (P : ∀t∈Ioo (0:ℝ) 1,∀φ,
      radialMomentum t (graphRadial h t φ) (graphAngular h t φ)=J t φ ∧
      angularMomentum t (graphRadial h t φ) (graphAngular h t φ)=K t φ):
    ∀v:periodicPhysicalClosure H Q,
      actualExactWeakGeneralizedEntropy H Q (actualCompactCurrentStateEntropy S eps) (periodicLeadingVector H Q) eps≤
      actualExactWeakGeneralizedEntropy H Q (actualCompactCurrentStateEntropy S eps) v eps :=
  actual_convex_state_exact_qes_global_minimum H Q _ (actual_compact_current_state_entropy_convex S eps)
    (fun _=>actualCompactCurrentStateForce S eps) (actual_compact_current_state_directional_force S eps)
    E _ (actual_compact_current_qes_residual H Q S E P)

#print axioms actual_compact_current_qes_residual
#print axioms actual_compact_current_qes_global_minimum
end AdS4CFT3.DiskQES.Angular
