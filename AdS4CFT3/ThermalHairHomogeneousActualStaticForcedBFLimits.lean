import AdS4CFT3.ThermalHairHomogeneousStaticForcedBFSubtraction
import AdS4CFT3.ThermalHairHomogeneousStaticAffineTailLimits

/-!
# The genuine forced static thermal-charge field has strong BF source and response

The actual (Y,N) equations have the original integrable
homogeneous drift and the true source produced by J.
Their derivative envelope follows from the original
compactified geometry and physical charge source.
The affine transfer yields terminal slope α and finite
value β, with inverse-square derivative and O(1/r)
terminal error. Since L=log(r/μ) times that error tends
to zero, these are the actual strong BF coefficients of
the forced static Einstein–KG mode, not unnormalized
parameters of an abstract boundary function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_forced_BF_trace
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {J:ℂ} {ψ η:ℝ→ℂ}
    (H:ForcedRealOpticalRows P.R P.s (actualHomogeneousPotential P) (actualStaticThermalLoad P J) ψ η):
    ∃α β:ℂ,HomogeneousBFTrace P.mu P.s ψ η α β∧
      ∃C a:ℝ,0≤C∧0<a∧∀r≥a,
        ‖homogeneousBFNormal P.s ψ η r-α‖≤C/r∧‖homogeneousBFSubtracted P.mu P.s ψ η r-β‖≤C/r:=by
  obtain ⟨C,a,Cp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T 0 le_rfl
  obtain ⟨D,b,Dp,bp,src⟩:=actual_static_BF_drive_tail_bound B J
  let t:=max a b
  have tp:max P.R 1<t:=ap.trans_le (le_max_left _ _)
  have t0:0<t:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt tp)
  have tr:P.R<t:=(le_max_left P.R 1).trans_lt tp
  let Y:=homogeneousBFSubtracted P.mu P.s ψ η
  let N:=homogeneousBFNormal P.s ψ η
  let dY:=fun r=>subtractedValueRow P 0 Y N r-dynBFLog P.mu r*actualStaticBFDrive P J r
  let dN:=fun r=>subtractedSlopeRow P 0 Y N r+actualStaticBFDrive P J r
  have FY(r:ℝ)(hr:t≤r):HasDerivAt Y (dY r) r:=
    (actual_static_forced_subtracted_BF_rows B H (tr.trans_le hr)).1
  have FN(r:ℝ)(hr:t≤r):HasDerivAt N (dN r) r:=
    (actual_static_forced_subtracted_BF_rows B H (tr.trans_le hr)).2
  have bound(r:ℝ)(hr:t≤r):‖dY r‖≤(C+D)/r^2*(‖Y r‖+‖N r‖+1)∧
      ‖dN r‖≤(C+D)/r^2*(‖Y r‖+‖N r‖+1):=by
    have r1:1<r:=((le_max_right P.R 1).trans_lt tp).trans_le hr
    have rp:=zero_lt_one.trans r1
    obtain ⟨y,n⟩:=row r ((le_max_left _ _).trans hr) (0:ℂ) (by simp) Y N
    obtain ⟨gY,gN⟩:=src r ((le_max_right _ _).trans hr)
    have Dle:D/r^3≤D/r^2:=by
      apply (div_le_iff₀ (pow_pos rp 3)).mpr
      field_simp [rp.ne']
      nlinarith [mul_nonneg Dp (sub_nonneg.mpr r1.le)]
    have K:C/r^2*(‖Y r‖+‖N r‖)+D/r^3≤(C+D)/r^2*(‖Y r‖+‖N r‖+1):=by
      calc
        _ ≤ C/r^2*(‖Y r‖+‖N r‖)+D/r^2:=add_le_add le_rfl Dle
        _ ≤ _ :=by
          have h:0≤D/r^2*(‖Y r‖+‖N r‖):=by positivity
          have c:0≤C/r^2:=by positivity
          rw [add_div]
          linarith only [h,c]
    exact ⟨((norm_sub_le _ _).trans (add_le_add y gN)).trans K,
      ((norm_add_le _ _).trans (add_le_add n gY)).trans K⟩
  obtain ⟨α,β,C',C'p,LN,LY,Err⟩:=affine_two_trace_terminal_limits t0 (add_nonneg Cp Dp) FY FN bound
  have sq:Tendsto (fun r:ℝ=>(Real.sqrt r)⁻¹) atTop (𝓝 0):=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_sqrt_atTop
  have margin:Tendsto (fun r=>dynBFLog P.mu r*(N r-α)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (by
      simpa only [mul_zero] using sq.const_mul C')
    filter_upwards [eventually_ge_atTop t,eventually_gt_atTop (0:ℝ),actual_BF_log_sqrt_bound B.mupos] with r hr rp log
    rw [norm_mul]
    calc
      _ ≤ Real.sqrt r*(C'/r):=mul_le_mul log (Err r hr).1 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = C'*(Real.sqrt r)⁻¹:=by
        calc
          _ = C'*Real.sqrt r/(Real.sqrt r)^2:=by rw [Real.sq_sqrt rp.le];ring
          _ = _ :=by field_simp [(Real.sqrt_pos.mpr rp).ne'] <;> ring
  refine ⟨α,β,⟨?_,margin⟩,C',t,C'p,t0,Err⟩
  apply (show Tendsto (fun r=>Y r+dynBFLog P.mu r*(N r-α)) atTop (𝓝 β)
    by simpa only [add_zero] using LY.add margin).congr'
  filter_upwards with r
  unfold Y N homogeneousBFSubtracted
  ring

theorem ActualStaticForcedSolution.actual_static_forced_scalar_BF
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    ∃α β:ℂ,HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) α β:=by
  obtain ⟨α,β,BF,_⟩:=actual_static_forced_BF_trace B T (actual_static_forced_optical_rows B H)
  exact ⟨α,β,BF⟩

#print axioms actual_static_forced_BF_trace
#print axioms ActualStaticForcedSolution.actual_static_forced_scalar_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
