import AdS4CFT3.ThermalQuotientHairLeading
/-! On the actual black-hole branch the measured physical Robin EOS
extends to a strictly differentiable function of s=a² through zero.
This is the boundary datum needed to impose κ, not merely to read it. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qHairWS (g γ s:ℝ):QSD:=(s,qHairState g γ s)
def qHairCS (g γ s:ℝ):ℝ:=qCSection g γ (qHairWS g γ s)
def qHairPS (g γ s:ℝ):ℝ:=qEvUV (qPSolve (qHairState g γ s).1)
def qHairNS (g γ s:ℝ):ℝ:=qEvUV (qHairState g γ s).2
lemma qHairState_zero (g γ:ℝ):qHairState g γ 0=qBaseY g γ:=by
  have H:=(isothermal_integral_branch g γ).self_of_nhds
  rw[qCombined_zero] at H;exact H
lemma qHairCS_zero (g γ:ℝ):qHairCS g γ 0= -(qTemperatureCoeff γ)/2:=qCSection_zero g γ _
lemma qHairPS_zero (g γ:ℝ):qHairPS g γ 0=qCanThirdCoeff g γ:=by rw[qHairPS,qHairState_zero,qLeading_source]
lemma qHairNS_zero (g γ:ℝ):qHairNS g γ 0=γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap):=by rw[qHairNS,qHairState_zero,qLeading_mass]
lemma qHairWS_jet (g γ:ℝ):∃d:ℝ→L[ℝ]QSD,HasStrictFDerivAt (qHairWS g γ) d 0:=by
  have H:=(qImplicit_strict g γ).hasStrictFDerivAt_implicitFunctionOfProdDomain (qImplicit_invertible g γ)
  exact ⟨_,(hasStrictFDerivAt_id (𝕜:=ℝ) 0).prodMk H⟩
lemma qHairCS_jet (g γ:ℝ):∃d:ℝ,HasStrictDerivAt (qHairCS g γ) d 0:=by
  obtain ⟨d,D⟩:=qHairWS_jet g γ
  have J:=qSection_smooth g γ (qHairState g γ 0)
  have C:ContDiffAt ℝ 1 (qCSection g γ) (qHairWS g γ 0):=qShapeC_smooth contDiffAt_fst J.1 J.2.1 rfl
  exact ⟨_,((C.hasStrictFDerivAt_fderiv one_ne_zero).comp 0 D).hasStrictDerivAt⟩
lemma qHairPS_jet (g γ:ℝ):∃d:ℝ,HasStrictDerivAt (qHairPS g γ) d 0:=by
  obtain ⟨d,D⟩:=qHairWS_jet g γ
  have E:ContDiffAt ℝ 1 (fun w:QSD=>qEvUV (qPSolve w.2.1)) (qHairWS g γ 0):=by unfold qPSolve;fun_prop
  exact ⟨_,((E.hasStrictFDerivAt_fderiv one_ne_zero).comp 0 D).hasStrictDerivAt⟩
def qHairRobinS (μ g γ s:ℝ):ℝ:=qCritical μ+(1/2:ℝ)*Real.log (1-s*qHairCS g γ s)+s*qHairPS g γ s
lemma qHairRobinS_zero (μ g γ:ℝ):qHairRobinS μ g γ 0=qCritical μ:=by simp[qHairRobinS]
theorem exact_robin_strict_jet (μ g γ:ℝ):HasStrictDerivAt (qHairRobinS μ g γ) (-(qCanonicalQuartic g γ)) 0:=by
  obtain ⟨d,D⟩:=qHairCS_jet g γ;obtain ⟨p,P⟩:=qHairPS_jet g γ
  have I:=hasStrictDerivAt_id (𝕜:=ℝ) (0:ℝ)
  have K:=((hasStrictDerivAt_const (0:ℝ) 1).sub (I.fun_mul D)).log (by change 1-0*qHairCS g γ 0≠0;norm_num)
  apply (((hasStrictDerivAt_const (0:ℝ) (qCritical μ)).add (K.const_mul (1/2))).add (I.fun_mul P)).congr_deriv
  rw[qHairCS_zero,qHairPS_zero,qCanThirdCoeff,qCanonicalQuartic,shape_temperature_reciprocity];simp only[Pi.sub_apply,id_eq,mul_zero,zero_mul,add_zero,zero_add,sub_zero,div_one,one_mul];ring
theorem exact_robin_physical (μ g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,qHairRobinS μ g γ (a^2)=qCritical μ-Real.log (qHairR g γ a)+a^2*qHairPS g γ (a^2):=by
  filter_upwards[hair_cone_exact g γ] with a C
  let R:=qHairR g γ a
  have E:1-1/R^2=a^2*qHairCS g γ (a^2):=C.2.1
  have A:1-a^2*qHairCS g γ (a^2)=(R^2)⁻¹:=by rw[←E];ring
  rw[qHairRobinS,A,Real.log_inv,Real.log_pow];push_cast;change _=qCritical μ-Real.log R+_;ring
theorem exact_boundary_robin {μ:ℝ}(M:0<μ)(g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    Tendsto (fun u:ℝ=>qHairSolution g γ a u/u^(3/4:ℝ)+a*Real.log (μ*sqrt u/qHairR g γ a)) (𝓝[>]0)
      (𝓝 (a*qHairRobinS μ g γ (a^2))):=by
  filter_upwards[hair_cone_exact g γ,exact_robin_physical μ g γ] with a C K
  let R:=qHairR g γ a;let z:=(qHairState g γ (a^2)).1
  have H:=(qHairField_trace a z).add_const (a*(Real.log μ-Real.log R))
  have E:a*qHairRobinS μ g γ (a^2)=a*(3*Real.log 2)+a^3*qEvaluate (qPSolve z) 0+a*(Real.log μ-Real.log R):=by
    rw[K,show qEvaluate (qPSolve z) 0=qEvUV (qPSolve z) from qEvaluate_apply _ qUZero];change a*(qCritical μ-Real.log R+a^2*qEvUV (qPSolve z))=_;unfold qCritical;change _=a*(3*Real.log 2)+a^3*qEvUV (qPSolve z)+_;ring
  rw[E];apply H.congr';filter_upwards[self_mem_nhdsWithin] with u U
  rw[Real.log_div (mul_pos M (Real.sqrt_pos.mpr (show 0<u from U))).ne' C.1.ne',Real.log_mul M.ne' (Real.sqrt_pos.mpr (show 0<u from U)).ne',Real.log_sqrt (show 0≤u from le_of_lt U)]
  unfold qLarge;change _=qHairField a z u/u^(3/4:ℝ)+a*(Real.log μ+Real.log u/2-Real.log R);ring
#print axioms exact_robin_strict_jet
#print axioms exact_boundary_robin
end
end AdS4CFT3.Scalar.Thermal
