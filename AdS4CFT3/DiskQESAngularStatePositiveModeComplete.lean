import AdS4CFT3.DiskQESAngularStateForceGlobalMeasuredMode
import AdS4CFT3.DiskQESAngularStateModeFullEnergyBound
import AdS4CFT3.DiskQESAngularStateClosedModeHeight

/-!
# Complete true positive-frequency response to an arbitrary L² state force
The actual measured completed state response has one
globally C¹ real positive mode with genuine integral flux,
derived zero UV and axis traces, actual finite weighted
energy, true normalizable t³ coefficient and full
on-shell energy balance. The latter yields the extra
q² energy smoothing controlled by the actual measured
L² source moment. Its closed continuous representative
has the true uniform energy-controlled height envelope.
-/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualStateModeEnergy (q : ℕ) (v : ℝ→ℝ) :=
  ∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t

structure ClosedMeasuredStateMode (q : ℕ) (F f g : ℝ→ℝ) (v : ℝ→ℝ) : Prop where
  continuous : Continuous v
  measured : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f
  derivative : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g
  energyNonneg : 0≤actualStateModeEnergy q v
  uniformHeight : ∀t∈Icc (0:ℝ) 1,|v t|≤sqrt (actualStateModeEnergy q v)
  rimHeight : ∀t∈Icc (0:ℝ) (1/2),|v t|≤(2/3)*sqrt (actualStateModeEnergy q v)*t*sqrt t
  sourceEnergyBound : (q:ℝ)^2*actualStateModeEnergy q v≤(1/4)*(∫t in Ioo (0:ℝ) 1,F t^2)

theorem actual_state_positive_mode_complete {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (q : ℕ) (Q : 0<q) (β : ℝ):
    let u:=periodicHeightForce H P F
    let z:=periodicHeightOperator H P u
    ∃v:ℝ→ℝ,ClosedMeasuredStateMode q (weakPointwiseCosMoment F q β)
      (weakPointwiseCosMoment z q β) (weakPointwiseCosMoment (weakUnweightedR u.1) q β) v := by
  dsimp only
  let u:=periodicHeightForce H P F
  let z:=periodicHeightOperator H P u
  let J:=weakPointwiseCosMoment F q β
  obtain ⟨v,V,R,A,I,L⟩:=actual_state_force_global_measured_mode H P F q β
  have F0:MemLp J 2 (volume.restrict (Ioo (0:ℝ) 1)):=actual_cos_moment_memLp (Lp.memLp F) q β
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have V0:MemLp v 2 (volume.restrict (Ioo (0:ℝ) 1)):=
    (memLp_two_iff_integrable_sq (VC.aestronglyMeasurable measurableSet_Ioo)).mpr I
  have ⟨TB,_⟩:=continuous_measured_mode_rim_bound H (periodic_gradient_closure_le H P u.2) q β VC V.measured
  obtain ⟨ℓ,FL,DL,NL⟩:=actual_state_mode_uv_flux V (F0.integrable (by norm_num)) L (by positivity :
    0≤(2*π)*‖u.1‖^2*(4/9)) TB
  have EL:Tendsto (stateModalEnergyFlux v) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    unfold stateModalEnergyFlux
    simpa only [zero_mul] using L.mul FL
  have EA:=actual_state_positive_mode_axis_energy_flux_zero Q V R A F0 V0
  have WE:=actual_state_modal_full_energy_identity V R A F0 V0 EL EA
  have ES:=actual_state_positive_modal_energy_smoothing Q R A F0 V0 WE
  have L1:=actual_state_positive_mode_axis_height_zero Q V R A
  let w:=closedStateModeHeight v 0
  have WC:=closed_state_mode_height_continuous (fun t T=>(V.C1 t T).1.continuousAt) L L1
  obtain ⟨WM,WD⟩:=actual_closed_state_mode_height_measured V 0
  have EE:actualStateModeEnergy q w=actualStateModeEnergy q v:=by
    unfold actualStateModeEnergy
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    unfold physicalClassicalModeDensity w
    rw [closed_state_mode_height_interior T,closed_state_mode_height_derivative T]
  have EN:0≤actualStateModeEnergy q v:=by
    apply setIntegral_nonneg measurableSet_Ioo
    intro t T
    unfold physicalClassicalModeDensity
    exact add_nonneg (mul_nonneg (div_pos (AnnularRT.ang_pos T) (sq_pos_of_pos T.1)).le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (AnnularRT.ang_pos T))).le) (sq_nonneg _))
  refine ⟨w,⟨WC,WM,WD,by rw [EE];exact EN,?_,?_,?_⟩⟩
  · intro t T
    rw [EE]
    by_cases Z:t=0
    · simp [Z,w,closedStateModeHeight]
    by_cases Z1:t=1
    · simp [Z1,w,closedStateModeHeight]
    have T0:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne T.1 (Ne.symm Z),lt_of_le_of_ne T.2 Z1⟩
    change |closedStateModeHeight v 0 t|≤sqrt (actualStateModeEnergy q v)
    rw [closed_state_mode_height_interior T0]
    have B:=actual_state_positive_uniform_energy_height Q V L R A T0
    have Q0:1≤(q:ℝ):=by exact_mod_cast Q
    have K:(v t)^2≤(q:ℝ)*(v t)^2:=by nlinarith only [mul_le_mul_of_nonneg_right Q0 (sq_nonneg (v t))]
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,sq_sqrt EN]
    exact K.trans B
  · intro t T
    rw [EE]
    by_cases Z:t=0
    · simp [Z,w,closedStateModeHeight]
    have T0:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne T.1 (Ne.symm Z),T.2.trans_lt (by norm_num)⟩
    change |closedStateModeHeight v 0 t|≤(2/3)*sqrt (actualStateModeEnergy q v)*t*sqrt t
    rw [closed_state_mode_height_interior T0]
    have B:=actual_state_C1_rim_hardy V L R T0.1 T.2
    have A0:0≤∫x in Ioo (0:ℝ) 1,(q:ℝ)^2*angularWeight x*(v x)^2:=by
      apply setIntegral_nonneg measurableSet_Ioo
      intro x X
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (AnnularRT.ang_pos X))).le) (sq_nonneg _)
    have E0:actualStateModeEnergy q v=(∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2)+
      ∫x in Ioo (0:ℝ) 1,(q:ℝ)^2*angularWeight x*(v x)^2:=integral_add R A
    have K:=mul_le_mul_of_nonneg_right (show (∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv v x)^2)≤actualStateModeEnergy q v by
      rw [E0];exact le_add_of_nonneg_right A0) (mul_nonneg (by norm_num : 0≤(4/9:ℝ)) (pow_nonneg T.1 3))
    apply (sq_le_sq₀ (abs_nonneg _) (by have T2:0≤t:=T.1;positivity)).mp
    rw [sq_abs]
    simp only [mul_pow,sq_sqrt EN,sq_sqrt T.1]
    nlinarith only [B,K]
  · rw [EE]
    exact ES

#print axioms actual_state_positive_mode_complete
end AdS4CFT3.DiskQES.Angular
