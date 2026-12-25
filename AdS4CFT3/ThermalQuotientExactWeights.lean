import AdS4CFT3.ThermalQuotientProfileKernel
/-! The Banach coefficients for exact Einstein–scalar shooting. The
square-root weight absorbs the logarithmically unbounded shape load;
all coefficient functions here live on the genuine closed interval. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qPK (f:ℝ→ℝ)(F:ContinuousOn f (Icc 0 1)):QProfile:=⟨fun u=>f u,F.domRestrict⟩
def qConstP (a:ℝ):QProfile:=ContinuousMap.const _ a
def qPosX (u:ℝ):ℝ:=sqrt u*qRed u^2
lemma qPosX_cont:ContinuousOn qPosX (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u;have V:ContinuousWithinAt qPosX (Ioi 0) 0:=by rw[ContinuousWithinAt,show qPosX 0=0 by simp[qPosX] ];unfold qPosX;simpa only[Real.sqrt_eq_rpow] using qQuarterRedSq
    exact (continuousWithinAt_Ioi_iff_Ici.mp V).mono Icc_subset_Ici_self
  · exact (Real.continuous_sqrt.continuousAt.mul ((qRed_cont P).pow 2)).continuousWithinAt
def qSlopeCoeff (u:ℝ):ℝ:=qRedInv u^2/(2*qSlopeExt u)
lemma qSlopeCoeff_cont:ContinuousOn qSlopeCoeff (Icc 0 1):=(qRedInv_cont.pow 2).div (continuousOn_const.mul qSlopeExt_cont) fun x X=>(mul_pos (by norm_num) (qSlopeExt_pos X)).ne'
def qZW (u:ℝ):ℝ:=u^(-(1/2):ℝ)
lemma qZW_good:QKernelWeight qZW:=⟨intervalIntegral.intervalIntegrable_rpow' (by norm_num),fun u U=>(Real.continuousAt_rpow_const _ _ (Or.inl U.1.ne')).continuousWithinAt⟩
lemma qGW_good:QKernelWeight (qGreenSlope qUnit):=⟨qGreen_integrable continuousOn_const,fun u U=>(qSlope_cont (d:=qUnit) continuousOn_const U.1).continuousWithinAt⟩
lemma qSW_good:QKernelWeight qShapeDensity:=⟨qShape_integrable,fun u U=>((Real.continuous_sqrt.continuousAt.sub continuousAt_id).mul ((qStatic_diff2 U.1).continuousAt.pow 2)).continuousWithinAt⟩
lemma qNW_good:QKernelWeight qNormSlope:=⟨qNorm_integrable,fun u U=>(qNorm_cont U.1).continuousWithinAt⟩
lemma qUW_good:QKernelWeight qUnit:=⟨intervalIntegrable_const,continuousOn_const⟩
def qUP:QProfile:=qPK id continuousOn_id
def qSqrtP:QProfile:=qPK sqrt Real.continuous_sqrt.continuousOn
def qXP:QProfile:=qPK qPosX qPosX_cont
def qDP:QProfile:=qPK qQuarticDensity qQuartic_cont
def qSP:QProfile:=qPK qSlopeExt qSlopeExt_cont
def qAP:QProfile:=qPK qSlopeCoeff qSlopeCoeff_cont
def qFP:QProfile:=qPK qStatic qStatic_cont
def qBP:QProfile:=qPK qShapeB (by intro u U;exact (continuousAt_id.div (continuousAt_const.add Real.continuous_sqrt.continuousAt) (show 1+sqrt u≠0 by positivity)).continuousWithinAt)
def qBDP:QProfile:=qPK qShapeBD (by unfold qShapeBD;apply Continuous.continuousOn;fun_prop (disch:=intro x;positivity))
def qB0P:QProfile:=qPK (fun u=>9/(16*(1+sqrt u))) (by apply Continuous.continuousOn;fun_prop (disch:=intro x;positivity))
def qZOp:=qKernelCLM true qZW qZW_good
def qIGOp:=qKernelCLM false (qGreenSlope qUnit) qGW_good
def qTGOp:=qKernelCLM true (qGreenSlope qUnit) qGW_good
def qTSOp:=qKernelCLM true qShapeDensity qSW_good
def qTNOp:=qKernelCLM true qNormSlope qNW_good
def qINOp:=qKernelCLM false qNormSlope qNW_good
def qTUOp:=qKernelCLM true qUnit qUW_good
def qPSolve (z:QProfile):QProfile:=(-2:ℝ) • qZOp z
def qHSolve (a:ℝ)(z:QProfile):QProfile:=qConstP a+qIGOp (qPSolve z)
def qASolve (a:ℝ)(z:QProfile):QProfile:=qHSolve a z+qAP*qPSolve z
/-- Boundary log source is the *input*, not an extracted shooting guess. -/
lemma qHSolve_zero (a:ℝ)(z:QProfile):qHSolve a z ⟨0,left_mem_Icc.mpr zero_le_one⟩=a:=by change a+(∫x in (0:ℝ)..0,_)=a;simp
lemma qAvgK_flux (w:ℝ→ℝ)(u:ℝ):(1-u)*qAvgK w u=∫x in u..1,w x:=by by_cases E:u=1;subst u;simp;rw[qAvgK,if_neg E];field_simp[sub_ne_zero.mpr (Ne.symm E)]
#print axioms qHSolve_zero
end
end AdS4CFT3.Scalar.Thermal
