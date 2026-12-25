import AdS4CFT3.ThermalHairHomogeneousLapseUVRate
import AdS4CFT3.ThermalHairHomogeneousAngularConstraintClosure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Actual boundary-time normalized homogeneous Einstein–KG reconstruction

For every nonstatic true homogeneous optical wave with strong BF
falloffs, the lapse-ratio load 2 gamma r p v' is continuous on
the exterior and integrable at infinity. Its uniquely normalized
primitive with rho(infinity)=0 is constructed from the actual
improper integral; no arbitrary lapse shift or independently
assumed physical metric perturbation is required. The genuine
momentum equation fixes deltaF, and the already verified true
master equivalence recovers the scalar and original Einstein
angular tangent. The reconstructed lapse has the physical AdS
time normalization. This statement is an exterior reconstruction;
regularity of an alternative ingoing metric gauge at the tip
requires its corresponding coordinate transformation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

theorem actual_lapse_mode_gradient_continuous {P:PhysicalWeylProblem}
    (B:WeylBackground P) {z:ℂ} {ψ η:ℝ→ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η):
    ContinuousOn (lapseModeGradient P ψ η) (Ioi P.R):=by
  have S:ContinuousOn (realLift P.s) (Ioi P.R):=
    fun r hr=>(B.geom.speed r hr).continuousAt.continuousWithinAt
  have p:ContinuousOn (realLift P.p) (Ioi P.R):=
    fun r hr=>(B.geom.gradient r hr).continuousAt.continuousWithinAt
  have X:ContinuousOn ψ (Ioi P.R):=fun r hr=>(H.field r hr).continuousAt.continuousWithinAt
  have N:ContinuousOn η (Ioi P.R):=fun r hr=>(H.normal r hr).continuousAt.continuousWithinAt
  have R:ContinuousOn (fun r:ℝ=>(r:ℂ)) (Ioi P.R):=Complex.continuous_ofReal.continuousOn
  have sn(r:ℝ)(hr:r∈Ioi P.R):(realLift P.s r)*(r:ℂ)≠0:=
    mul_ne_zero (B.geom.nonzeroSpeed r hr) (Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne')
  have rn(r:ℝ)(hr:r∈Ioi P.R):(r:ℂ)^2≠0:=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne')
  have u:ContinuousOn (scalarGradientFromMaster (realLift P.s) ψ η) (Ioi P.R):=
    (N.div (S.mul R) sn).sub (X.div (R.pow 2) rn)
  unfold lapseModeGradient
  exact ((continuousOn_const.mul R).mul p).mul u

theorem actual_lapse_mode_normalized_primitive
    {P:PhysicalWeylProblem} (B:WeylBackground P) {z:ℂ} {ψ η:ℝ→ℂ} {α β:ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η α β):
    ∃ρ:ℝ→ℂ,(∀r>P.R,HasDerivAt ρ (lapseModeGradient P ψ η r) r)∧Tendsto ρ atTop (𝓝 0):=by
  obtain ⟨C,a,Cp,ap,Ab⟩:=actual_homogeneous_lapse_gradient_tail_bound B BF
  let L:=lapseModeGradient P ψ η
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have Cont:=actual_lapse_mode_gradient_continuous B H
  have cap:IntegrableOn (fun r:ℝ=>C/r^3) (Ioi a):=by
    have J:IntegrableOn (fun r:ℝ=>r^(-3:ℝ)) (Ioi a):=
      integrableOn_Ioi_rpow_of_lt (by norm_num) a0
    have JH:IntegrableOn (fun r:ℝ=>C*r^(-3:ℝ)) (Ioi a):=J.const_mul _
    apply JH.congr_fun _ measurableSet_Ioi
    intro r hr
    change C*r^(-3:ℝ)=C/r^3
    rw [Real.rpow_neg (a0.trans hr).le]
    simp only [Real.rpow_ofNat,div_eq_mul_inv,inv_pow]
  have Int:IntegrableOn L (Ioi a):=cap.mono'
    ((Cont.mono (Ioi_subset_Ioi ar.le)).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi a) measurableSet_Ioi] with r hr
      exact Ab r hr.le)
  let ρ:=fun r:ℝ=>(∫t in a..r,L t)-(∫t in Ioi a,L t)
  refine ⟨ρ,?_,?_⟩
  · intro r hr
    have I:HasDerivAt (fun y=>∫t in a..y,L t) (L r) r:=by
      apply intervalIntegral.integral_hasDerivAt_right _ _ (Cont.continuousAt (Ioi_mem_nhds hr))
      · apply (Cont.mono ?_).intervalIntegrable
        intro t ht
        exact (lt_min ar hr).trans_le ht.1
      · exact ⟨Ioi P.R,Ioi_mem_nhds hr,Cont.aestronglyMeasurable measurableSet_Ioi⟩
    exact I.sub_const _
  · have Q:=intervalIntegral_tendsto_integral_Ioi a Int tendsto_id
    simpa only [ρ,id_eq,sub_self] using Q.sub_const (∫t in Ioi a,L t)

theorem actual_nonstatic_lapse_primitive_unique {P:PhysicalWeylProblem}
    {ψ η ρ σ:ℝ→ℂ}
    (R:∀r>P.R,HasDerivAt ρ (lapseModeGradient P ψ η r) r)
    (S:∀r>P.R,HasDerivAt σ (lapseModeGradient P ψ η r) r)
    (r0:Tendsto ρ atTop (𝓝 0)) (s0:Tendsto σ atTop (𝓝 0)):
    ∀r>P.R,ρ r=σ r:=by
  let d:=fun r=>ρ r-σ r
  have D(r:ℝ)(hr:P.R<r):HasDerivAt d 0 r:=by
    change HasDerivAt (ρ-σ) 0 r
    simpa only [sub_self] using (R r hr).sub (S r hr)
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(D r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(D r hr).deriv)
  have L:Tendsto d atTop (𝓝 c):=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop P.R] with r hr;exact (C r hr).symm)
  have Z:Tendsto d atTop (𝓝 0):=by simpa only [sub_zero] using r0.sub s0
  have e:=tendsto_nhds_unique L Z
  intro r hr
  exact sub_eq_zero.mp ((C r hr).trans e)

theorem actual_nonstatic_homogeneous_metric_reconstruction
    {P:PhysicalWeylProblem} (B:WeylBackground P) {z:ℂ} (zn:z≠0)
    {ψ η:ℝ→ℂ} {α β:ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η)
    (BF:HomogeneousBFTrace P.mu P.s ψ η α β):
    let v:=scalarFromMaster ψ
    let u:=scalarGradientFromMaster (realLift P.s) ψ η
    let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*v r
    ∃ρ:ℝ→ℂ,Tendsto ρ atTop (𝓝 0)∧
      NonstaticConstraintRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) f ρ v u∧
      ActualLinearKGRow P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p)
        (realLift P.b) (realLift P.M) f ρ v u∧
      ∀r>P.R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv (realLift P.d) r/realLift P.d r)+
        (r:ℂ)*black (realLift P.d) (realLift P.s) r*deriv ρ r+
        2*(P.g:ℂ)*(r:ℂ)^2*realLift P.b r*v r=0:=by
  obtain ⟨ρ,L,uv⟩:=actual_lapse_mode_normalized_primitive B H BF
  let G:=actual_homogeneous_background B
  obtain ⟨V,K⟩:=optical_master_to_homogeneous G H
  exact ⟨ρ,uv,reconstruct_homogeneous_master_with_angular_row G zn V L K⟩

#print axioms actual_lapse_mode_normalized_primitive
#print axioms actual_nonstatic_lapse_primitive_unique
#print axioms actual_nonstatic_homogeneous_metric_reconstruction
end AdS4CFT3.Scalar.Thermal.Homogeneous
