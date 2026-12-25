import AdS4CFT3.DiskQESAngularRegularInverseMomentumLocality
import AdS4CFT3.DiskQESAngularNoncompactAngularDualCertificate

/-! # Exact normalized dual work equals actual physical momentum work

For a reconstructed regular inverse gradient, the normalized Hilbert
area force is its physical two-component nonlinear momentum divided
by the respective Jacobi weights' square roots. Pairing against a
genuine finite-energy periodic test recovers the unweighted
physical momentum gradient work. The independent prescribed state
force then yields true full-chart weak balance.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_inverse_normalized_momentum_representatives {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A):
    (fun x=>sqrt (radialWeight x.1)*exactWeakAreaForceVector u 0 x)=ᵐ[diskMeasure]
      regularInverseRadialMomentum R A ∧
    (fun x=>sqrt (angularWeight x.1)*exactWeakAreaForceVector u 1 x)=ᵐ[diskMeasure]
      regularInverseAngularMomentum R A := by
  obtain ⟨X,Y⟩:=actual_weak_area_force_vector_representatives u
  have F:∀ᵐx ∂diskMeasure,
      sqrt (radialWeight x.1)*exactWeakAreaForceVector u 0 x=regularInverseRadialMomentum R A x ∧
      sqrt (angularWeight x.1)*exactWeakAreaForceVector u 1 x=regularInverseAngularMomentum R A x := by
    filter_upwards [X,Y,S.radialRep,S.angularRep,ae_actual_depth] with x X0 Y0 RR RA T
    have P:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    have E:sqrt (radialWeight x.1)*R x=u 0 x:=by
      rw [←RR];unfold weakPhysicalUnweightedRadial
      field_simp [(sqrt_pos.mpr P).ne']
    have V:sqrt (angularWeight x.1)*A x=u 1 x:=by
      rw [←RA];unfold weakPhysicalUnweightedAngular
      field_simp [(sqrt_pos.mpr W).ne']
    have Q:gramRoot x.1 (R x) (A x)=sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2)):=by
      rw [actual_nonradial_gram_root_weight_pair T,←E,←V,mul_pow,mul_pow,sq_sqrt P.le,sq_sqrt W.le]
    constructor
    · rw [X0]
      unfold regularInverseRadialMomentum radialMomentum
      rw [Q,←E,←mul_div_assoc]
      rw [←mul_assoc,←pow_two,sq_sqrt P.le]
    · rw [Y0]
      unfold regularInverseAngularMomentum angularMomentum
      rw [Q,←V,←mul_div_assoc,←mul_assoc,←pow_two,sq_sqrt W.le]
  exact ⟨F.mono fun _ H=>H.1,F.mono fun _ H=>H.2⟩

theorem actual_regular_inverse_momentum_test_pair {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    inner ℝ (exactWeakAreaForceVector u) (diskEnergyVector G)=
      ∫x,regularInverseRadialMomentum R A x*measuredGraphR g x+
        regularInverseAngularMomentum R A x*measuredGraphA g x ∂diskMeasure := by
  rw [actual_weak_energy_pair_integral]
  obtain ⟨X,Y⟩:=actual_regular_inverse_normalized_momentum_representatives S
  have R0:((diskEnergyVector G) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
  have A0:((diskEnergyVector G) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [X,Y,R0,A0] with x X0 Y0 U V
  rw [U,V,←X0,←Y0]
  unfold physicalWeightedR physicalWeightedA
  ring

theorem actual_regular_inverse_momentum_test_integrable {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>regularInverseRadialMomentum R A x*measuredGraphR g x+
        regularInverseAngularMomentum R A x*measuredGraphA g x) diskMeasure := by
  let j:=exactWeakAreaForceVector u
  let v:=diskEnergyVector G
  have I:=((Lp.memLp (j 0)).integrable_mul (Lp.memLp (v 0))).add
      ((Lp.memLp (j 1)).integrable_mul (Lp.memLp (v 1)))
  apply I.congr
  obtain ⟨X,Y⟩:=actual_regular_inverse_normalized_momentum_representatives S
  have R0:((v 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR g:=(physical_weighted_R_memLp G).coeFn_toLp
  have A0:((v 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA g:=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [X,Y,R0,A0] with x X0 Y0 U V
  change j 0 x*v 0 x+j 1 x*v 1 x=_
  rw [U,V,←X0,←Y0]
  unfold physicalWeightedR physicalWeightedA j
  ring

theorem actual_regular_inverse_momentum_weak_balance {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (eps : ℝ) {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A)
    (J : PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C) eps (exactWeakAreaForceVector u))
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    (∫x,regularInverseRadialMomentum R A x*measuredGraphR g x+
      regularInverseAngularMomentum R A x*measuredGraphA g x ∂diskMeasure)+
    (∫x,eps*F x*measuredGraphHeight g x ∂diskMeasure)=0 := by
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
  have B:=J.2 v
  change inner ℝ (exactWeakAreaForceVector u) (diskEnergyVector G)+
    eps*inner ℝ (actualPrescribedContinuousStateForce C) (periodicHeightOperator H P v)=0 at B
  rw [actual_regular_inverse_momentum_test_pair S G,show periodicHeightOperator H P v=diskPhysicalHeightL2 G from
    periodic_height_operator_actual H P G Q,actual_noncompact_angular_source_test_pair C eps G] at B
  exact B

#print axioms actual_regular_inverse_momentum_weak_balance
end AdS4CFT3.DiskQES.Angular
