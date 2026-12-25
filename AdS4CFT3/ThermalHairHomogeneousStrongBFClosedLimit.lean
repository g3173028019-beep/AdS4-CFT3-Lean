import AdS4CFT3.ThermalHairHomogeneousActualStrongBFFamily
import AdS4CFT3.ThermalHairHomogeneousActualJostClosedFrequency

/-!
# Limiting absorption for the actual homogeneous physical BF coefficients

The true Jost finite-radius closed-half-plane continuous functions
have actual strong BF coefficients obtained as limits of N and
X-LN. The common integrable tail envelope applies uniformly on
a relative frequency neighborhood, including z=0 and every
nonzero imaginary z. Thus the limits themselves are continuous
in the closed-half-plane topology, not just pointwise existent
on the edge and analytic in the interior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.UniformBoundary
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem homogeneous_finite_BF_rows_continuous
    {P:PhysicalWeylProblem} {ψ η:ℂ→ℝ→ℂ} {r:ℝ} {Ω:Set ℂ}
    (A:ContinuousOn (fun z=>ψ z r) Ω) (B:ContinuousOn (fun z=>η z r) Ω):
    ContinuousOn (familySubtraction P ψ η r) Ω∧ContinuousOn (familyNormal P ψ η r) Ω:=by
  have X:ContinuousOn (fun z=>homogeneousBFValue (ψ z) r) Ω:=continuousOn_const.mul A
  have N:ContinuousOn (familyNormal P ψ η r) Ω:=
    (continuousOn_const.mul B).add (X.div_const 2)
  exact ⟨X.sub (continuousOn_const.mul N),N⟩

theorem actual_homogeneous_BF_coefficients_closed_continuity {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (ψ η:ℂ→ℝ→ℂ)
    (H:∀z∈closedLaplace,RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z))
    (cont:∀r>P.R,ContinuousOn (fun z=>ψ z r) closedLaplace∧ContinuousOn (fun z=>η z r) closedLaplace):
    ContinuousOn (actualHomogeneousAlpha P ψ η) closedLaplace∧
      ContinuousOn (actualHomogeneousBeta P ψ η) closedLaplace:=by
  have both(z₀:ℂ)(zp:z₀∈closedLaplace):
      ContinuousWithinAt (actualHomogeneousAlpha P ψ η) closedLaplace z₀∧
        ContinuousWithinAt (actualHomogeneousBeta P ψ η) closedLaplace z₀:=by
    let Z:=‖z₀‖+1
    have Zp:0≤Z:=by dsimp [Z];positivity
    obtain ⟨C,a,Cp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T Z Zp
    have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
    let base:=fun z:ℂ=>Complex.normSq (familySubtraction P ψ η a z)+Complex.normSq (familyNormal P ψ η a z)
    let K:=base z₀+1
    have Kp:0≤K:=by
      dsimp [K,base]
      exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) zero_le_one
    have data:=homogeneous_finite_BF_rows_continuous (P:=P) (cont a ar).1 (cont a ar).2
    have bc:ContinuousWithinAt base closedLaplace z₀:=
      (Complex.continuous_normSq.continuousAt.comp_continuousWithinAt (data.1 z₀ zp)).add
        (Complex.continuous_normSq.continuousAt.comp_continuousWithinAt (data.2 z₀ zp))
    have near:∀ᶠ z in 𝓝[closedLaplace] z₀,base z<K:=
      bc.eventually (Iio_mem_nhds (lt_add_one _))
    have nb:∀ᶠ z in 𝓝[closedLaplace] z₀,‖z‖<Z:=
      continuous_norm.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds (lt_add_one _))
    obtain ⟨ε,ep,E⟩:=Metric.mem_nhdsWithin_iff.mp (near.and nb)
    let Ω:=closedLaplace∩Metric.ball z₀ ε
    have window(z:ℂ)(hz:z∈Ω):base z<K∧‖z‖<Z:=E ⟨hz.2,hz.1⟩
    obtain ⟨M,Mp,F,N⟩:=actual_homogeneous_BF_family_common_normals B ap Cp Kp
      (Ω:=Ω) (fun z hz=>(window z hz).2.le) (fun z hz=>H z hz.1)
      row (fun z hz=>(window z hz).1.le)
    have Cn:∀ᶠ r in atTop,ContinuousOn (familyNormal P ψ η r) Ω:=by
      filter_upwards [eventually_gt_atTop P.R] with r hr
      exact (homogeneous_finite_BF_rows_continuous (P:=P) (cont r hr).1 (cont r hr).2).2.mono inter_subset_left
    have Cf:∀ᶠ r in atTop,ContinuousOn (familySubtraction P ψ η r) Ω:=by
      filter_upwards [eventually_gt_atTop P.R] with r hr
      exact (homogeneous_finite_BF_rows_continuous (P:=P) (cont r hr).1 (cont r hr).2).1.mono inter_subset_left
    have A:=N.uniform.tendstoLocallyUniformlyOn.continuousOn Cn.frequently
    have D:=F.uniform.tendstoLocallyUniformlyOn.continuousOn Cf.frequently
    have zm:z₀∈Ω:=⟨zp,Metric.mem_ball_self ep⟩
    exact ⟨(continuousWithinAt_inter (Metric.ball_mem_nhds z₀ ep)).mp (A z₀ zm),
      (continuousWithinAt_inter (Metric.ball_mem_nhds z₀ ep)).mp (D z₀ zm)⟩
  exact ⟨fun z hz=>(both z hz).1,fun z hz=>(both z hz).2⟩

theorem actual_homogeneous_closed_strong_BF_family {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃(ψ η b c:ℂ→ℝ→ℂ)(cH:ℂ→ℂ)(α β:ℂ→ℂ),
      (∀z∈closedLaplace,
        OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (ψ z) (η z)∧
        HomogeneousAdvancedTrace P.R P.s τ z (ψ z) (η z) (b z) (c z) P.R (cH z)∧
        HomogeneousBFTrace P.mu P.s (ψ z) (η z) (α z) (β z))∧
      (ContinuousOn α closedLaplace∧ContinuousOn β closedLaplace)∧
      (∀z:ℂ,0<z.re→AnalyticAt ℂ α z∧AnalyticAt ℂ β z):=by
  obtain ⟨ψ,η,b,c,cH,W,cont,ana⟩:=actual_homogeneous_normalized_ingoing_closed_family P B T clock
  have H(z:ℂ)(hz:z∈closedLaplace):RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z):=
    actual_homogeneous_real_optical_rows B (W z hz).1
  refine ⟨ψ,η,b,c,cH,actualHomogeneousAlpha P ψ η,actualHomogeneousBeta P ψ η,?_,?_,?_⟩
  · intro z hz
    exact ⟨(W z hz).1,(W z hz).2,actual_homogeneous_strong_BF_family B T ψ η H z hz⟩
  · exact actual_homogeneous_BF_coefficients_closed_continuity B T ψ η H cont
  · intro z hz
    exact actual_homogeneous_BF_coefficients_analytic B T ψ η H ana hz

#print axioms actual_homogeneous_BF_coefficients_closed_continuity
#print axioms actual_homogeneous_closed_strong_BF_family
end AdS4CFT3.Scalar.Thermal.Homogeneous
