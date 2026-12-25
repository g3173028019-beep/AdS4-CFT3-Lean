import AdS4CFT3.ThermalHairHomogeneousFreeQuotientFixedEntropyCubic
import AdS4CFT3.ThermalHairHomogeneousPhysicalHorizonCurveChart

/-! # Translate the actual fixed-radius cubic source into physical state curvature

For a genuine original nonlinear curve at fixed horizon radius,
the static charge variation is zero. Its physical source and
scalar BF derivatives are the actual J=0 canonical column.
When the fixed-radius source readout is the true free-quotient
cubic response, a source-free nonzero amplitude has

  H_{αα} = −2 N a² (P+a²P_s−cP_c).

Thus the known positive quartic overlap B₄ makes the physical
fixed-entropy curvature positive at sufficiently small nonzero
source-free amplitudes. This connection uses actual ordinary
curve observables and does not replace them by independently
assumed thermodynamic derivatives.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def freeQuotientFixedRadiusMixedSource (P:(ℝ×ℝ)→ℝ) (χref κ R a c t:ℝ):ℝ:=
  R*Real.sqrt R*t*(κ-(χref+t^2*P (freeQuotientFixedRadiusControl a c t)))

theorem free_quotient_fixed_radius_mixed_source_derivative
    {P:(ℝ×ℝ)→ℝ} {χref κ R a c:ℝ} (an:a≠0)
    (D:DifferentiableAt ℝ P (a^2,c))
    (zero:κ=χref+a^2*P (a^2,c)):
    HasDerivAt (freeQuotientFixedRadiusMixedSource P χref κ R a c)
      (-2*(R*Real.sqrt R)*a^2*freeQuotientFixedEntropyCurvatureCoeff P a c) a:=by
  have ratio:=free_quotient_fixed_radius_source_ratio_derivative (χref:=χref) an D
  have DA:HasDerivAt (fun t:ℝ=>R*Real.sqrt R*t) (R*Real.sqrt R) a:=by
    simpa using (hasDerivAt_id' a).const_mul (R*Real.sqrt R)
  have E:=DA.fun_mul (ratio.const_sub κ)
  apply E.congr_deriv
  have b:freeQuotientFixedRadiusControl a c a=(a^2,c):=Prod.ext rfl (free_quotient_fixed_radius_shape_base an)
  rw [b,zero]
  ring

theorem actual_fixed_radius_curve_readout_slope
    {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M p u x sα)
    (fix:U.tangent.2=0) {A J:ℝ}
    (AD:HasDerivAt (fun s=>(U.state s).2) A U.t) (JD:HasDerivAt (fun s=>(U.source s).2) J U.t)
    (an:A≠0):
    M.αa≠0∧M.ja/M.αa=J/A:=by
  have a0:HasDerivAt (fun s=>(U.state s).2) ((M.horizonStateJacobian p u U.tangent).2) U.t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.state_jet
  have j0:HasDerivAt (fun s=>(U.source s).2) ((M.horizonSourceJacobian p u U.tangent).2) U.t:=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt U.t U.source_jet
  have aeq:=a0.unique AD
  have jeq:=j0.unique JD
  rw [M.horizon_state_jacobian_apply] at aeq
  rw [M.horizon_source_jacobian_apply] at jeq
  simp [RealStaticStateResponse.alpha,RealStaticStateResponse.source,fix] at aeq jeq
  have αne:M.αa≠0:=fun z=>an (by rw [z,zero_mul] at aeq;exact aeq.symm)
  refine ⟨αne,?_⟩
  have tn:U.tangent.1≠0:=fun z=>an (by rw [z,mul_zero] at aeq;exact aeq.symm)
  rw [←aeq,←jeq]
  field_simp [αne,tn]

theorem actual_fixed_radius_free_quotient_curve_curvature
    {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M p u x sα)
    {P:(ℝ×ℝ)→ℝ} {χref κ R a c:ℝ} (Rp:0<R) (an:a≠0)
    (D:DifferentiableAt ℝ P (a^2,c))
    (zero:κ=χref+a^2*P (a^2,c))
    (ut:U.t=a) (fix:U.tangent.2=0)
    (αread:∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s)
    (jread:∀ᶠ s in 𝓝 U.t,(U.source s).2=freeQuotientFixedRadiusMixedSource P χref κ R a c s):
    M.αa≠0∧M.hαα= -2*M.N*a^2*freeQuotientFixedEntropyCurvatureCoeff P a c:=by
  have w:0<R*Real.sqrt R:=mul_pos Rp (Real.sqrt_pos.mpr Rp)
  have da0:HasDerivAt (fun s:ℝ=>R*Real.sqrt R*s) (R*Real.sqrt R) a:=by
    simpa using (hasDerivAt_id' a).const_mul (R*Real.sqrt R)
  rw [←ut] at da0
  have da:HasDerivAt (fun s=>(U.state s).2) (R*Real.sqrt R) U.t:=da0.congr_of_eventuallyEq αread
  have dj0:=free_quotient_fixed_radius_mixed_source_derivative (R:=R) an D zero
  rw [←ut] at dj0
  have jread0:∀ᶠ s in 𝓝 U.t,(U.source s).2=freeQuotientFixedRadiusMixedSource P χref κ R U.t c s:=by simpa only [ut] using jread
  have dj:HasDerivAt (fun s=>(U.source s).2) _ U.t:=dj0.congr_of_eventuallyEq jread0
  obtain ⟨n,e⟩:=actual_fixed_radius_curve_readout_slope U fix da dj w.ne'
  refine ⟨n,?_⟩
  unfold RealStaticStateResponse.hαα
  rw [mul_div_assoc,e]
  rw [ut]
  field_simp [w.ne'] <;> ring

theorem actual_fixed_radius_free_quotient_curve_positive_curvature
    {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M p u x sα)
    {P:(ℝ×ℝ)→ℝ} {χref κ R a c:ℝ} (Rp:0<R) (an:a≠0) (Np:0<M.N)
    (D:DifferentiableAt ℝ P (a^2,c))
    (zero:κ=χref+a^2*P (a^2,c))
    (ut:U.t=a) (fix:U.tangent.2=0)
    (αread:∀ᶠ s in 𝓝 U.t,(U.state s).2=R*Real.sqrt R*s)
    (jread:∀ᶠ s in 𝓝 U.t,(U.source s).2=freeQuotientFixedRadiusMixedSource P χref κ R a c s)
    (neg:freeQuotientFixedEntropyCurvatureCoeff P a c<0):
    0<M.hαα:=by
  rw [(actual_fixed_radius_free_quotient_curve_curvature U Rp an D zero ut fix αread jread).2]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Np) (sq_pos_of_ne_zero an)) neg

#print axioms actual_fixed_radius_free_quotient_curve_curvature
#print axioms actual_fixed_radius_free_quotient_curve_positive_curvature
end AdS4CFT3.Scalar.Thermal.Homogeneous
