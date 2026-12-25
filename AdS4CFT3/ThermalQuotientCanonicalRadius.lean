import AdS4CFT3.ThermalQuotientCanonicalSeed
import AdS4CFT3.ThermalQuotientExactTemperature

/-! Exact canonical radius and its first jet for the actual matched cubic
seed. Polarization controls all redshift cross integrals without any UV
cutoff. The fixed-temperature tangent is -T₂/4. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qCanL (g γ s u:ℝ):ℝ:=(1-s)*qLapse2 γ u+s*qSolvedLapse γ (qMix 1 1 qStatic (qCanonicalThird g γ)) u+(s^2-s)*qSolvedLapse γ (qCanonicalThird g γ) u
def qCanV (g γ s:ℝ):ℝ:= -(9/8)*(qStatic 1+s*qCanonicalThird g γ 1)^2+g/4*s*(qStatic 1+s*qCanonicalThird g γ 1)^4
def qCanC (g γ s:ℝ):ℝ:=3-2*γ*(s*qCanV g γ s)
def qCanB (g γ s:ℝ):ℝ:=2*Real.exp (s*qCanL g γ s 1)
def qCanR (g γ s:ℝ):ℝ:=qHorizonRoot (qCanC g γ s) (qCanB g γ s)
lemma qCanonical_lapse (g γ a:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):qSolvedLapse γ (qCanonicalField g γ a) u=a^2*qCanL g γ (a^2) u:=by
  let k:=qCanonicalThird g γ
  let p:=qMix 1 1 qStatic k
  have K:QGravitySeed k:=qCanonicalThird_seed g γ
  have P:QGravitySeed p:=qMix_seed _ _ qSeed_static K (fun _ X=>qStatic_diff X.1) (fun _ X=>qCanonicalThird_jet g γ X)
  let s:=a^2
  have I:=qInt_prefix qSeed_static.finite U;have J:=qInt_prefix K.finite U;have L:=qInt_prefix P.finite U
  have E:(∫x in (0:ℝ)..u,qSeedNorm (qCanonicalField g γ a) x)=∫x in (0:ℝ)..u,((s*(1-s))*qSeedNorm qStatic x+(s*s)*qSeedNorm p x+(s*(s^2-s))*qSeedNorm k x):=by
    rw[intervalIntegral.integral_of_le U.1,intervalIntegral.integral_of_le U.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=u))] with x X
    have A:x∈Ioc (0:ℝ) 1:=⟨X.1,X.2.le.trans U.2⟩;have DK:=qCanonicalThird_jet g γ A;have DF:=qStatic_diff X.1
    unfold qSeedNorm qCanonicalField p k s;rw[(qMix_jet a (a^3) DF DK).deriv,(qMix_jet 1 1 DF DK).deriv];ring
  rw[qSolvedLapse,E,intervalIntegral.integral_add ((I.const_mul _).add (L.const_mul _)) (J.const_mul _),intervalIntegral.integral_add (I.const_mul _) (L.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold qCanL qLapse2 qSolvedLapse;change 2*γ*(_+_+_)=_;simp only[s,p,k,qSeedNorm,qNormSlope];ring
lemma qCanR_matches (g γ a:ℝ):qIsothermalRadius g γ 2 (qCanonicalField g γ a)=qCanR g γ (a^2):=by
  unfold qIsothermalRadius qCanR qCanB qCanC;rw[qCanonical_lapse g γ a (right_mem_Icc.mpr zero_le_one)]
  congr 1;unfold qCanV qPotential qCanonicalField qMix;ring
lemma qCanC_jet (g γ:ℝ):HasDerivAt (qCanC g γ) (9*γ/4*qStatic 1^2) 0:=by
  have P:DifferentiableAt ℝ (qCanV g γ) 0:=by unfold qCanV;fun_prop
  apply ((hasDerivAt_const (0:ℝ) 3).sub ((qOrigin_product P).const_mul (2*γ))).congr_deriv;unfold qCanV;norm_num;ring
lemma qCanB_jet (g γ:ℝ):HasDerivAt (qCanB g γ) (2*qLapse2 γ 1) 0:=by
  have L:DifferentiableAt ℝ (fun s=>qCanL g γ s 1) 0:=by unfold qCanL;fun_prop
  apply ((qOrigin_product L).exp.const_mul 2).congr_deriv;unfold qCanL;norm_num
lemma qCanC_pos (g γ:ℝ):∀ᶠ s:ℝ in 𝓝 0,0<qCanC g γ s:=continuousAt_const.eventually_lt (qCanC_jet g γ).continuousAt (by norm_num[qCanC])
lemma qCanR_zero (g γ:ℝ):qCanR g γ 0=1:=by norm_num[qCanR,qCanC,qCanB,qHorizonRoot]
theorem canonical_radius_jet (g γ:ℝ):HasDerivAt (qCanR g γ) (-(qTemperatureCoeff γ)/4) 0:=by
  have C:=qCanC_jet g γ;have B:=qCanB_jet g γ;have P:qCanC g γ 0=3:=by norm_num[qCanC]
  have Q:qCanB g γ 0=2:=by norm_num[qCanB]
  have D:DifferentiableAt ℝ (qCanR g γ) 0:=by
    have S:=((B.pow 2).add (C.const_mul 4)).differentiableAt.sqrt (by change qCanB g γ 0^2+4*qCanC g γ 0≠0;rw[P,Q];norm_num)
    exact (B.differentiableAt.add S).div (C.const_mul 2).differentiableAt (by change 2*qCanC g γ 0≠0;rw[P];norm_num)
  have E:qCanB g γ=ᶠ[𝓝 (0:ℝ)] fun s=>qCanC g γ s*qCanR g γ s-1/qCanR g γ s:=by filter_upwards[qCanC_pos g γ] with s S using (qHorizonRoot_law (b:=qCanB g γ s) S).symm
  have R:=((C.fun_mul D.hasDerivAt).sub ((hasDerivAt_const (0:ℝ) 1).fun_div D.hasDerivAt (by rw[qCanR_zero];norm_num))).congr_of_eventuallyEq E
  have Z:=R.unique B;apply D.hasDerivAt.congr_deriv;rw[P,qCanR_zero] at Z;unfold qTemperatureCoeff;norm_num at Z;linarith
#print axioms qCanonical_lapse
#print axioms canonical_radius_jet
end
end AdS4CFT3.Scalar.Thermal
