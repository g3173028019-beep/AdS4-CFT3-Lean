import AdS4CFT3.ThermalQuotientRenormalizedMass

/-! Reconciliation of the mass integrand with the independent cubic
scalar response. The discrepancy is a computed flux whose actual BF and
horizon endpoints both vanish. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qGravityMassDensity (u:ℝ):ℝ:=4*(1-u)*qQuarticDensity u*qSlopeExt u^3
def qGravitySurface (u:ℝ):ℝ:= -8*u*(1-u)*qQuarticDensity u*qSlopeExt u^2
lemma qGravityMass_cont:ContinuousOn qGravityMassDensity (Icc 0 1):=((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul qQuartic_cont).mul (qSlopeExt_cont.pow 3)
lemma qGravitySurface_cont:ContinuousOn qGravitySurface (Icc 0 1):=(((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)).mul qQuartic_cont).mul (qSlopeExt_cont.pow 2)
lemma qGravitySurface_value {u:ℝ}(U:0<u):qGravitySurface u=2*qStatic u*qMetricFlux 1 u:=by
  rw[qGravitySurface,qMetricFlux,qMass_factored 1 U,qQuartic_density_factor U,qSlopeExt,if_neg U.ne']
  have H:u*deriv qStatic u=qLogSlope u*qStatic u:=by rw[qLogSlope,div_mul_cancel₀ _ (qStatic_pos U).ne']
  have S:qStatic u^2=u*sqrt u*qRed u^2:=by rw[qStatic,mul_pow,←Real.rpow_mul_natCast U.le,Real.sqrt_eq_rpow,show (3/4:ℝ)*(2:ℕ)=1+1/2 by norm_num,Real.rpow_add U,Real.rpow_one]
  calc _= -4*(1-u)*qRed u^2*qLogSlope u^2*qStatic u^2:=by rw[S];ring
       _=_:=by linear_combination (4*qStatic u*(1-u)*qRed u^2*qLogSlope u)*H
lemma qGravitySurface_jet {u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt qGravitySurface (qGravityLoad u-4*qGravityMassDensity u) u:=by
  have E:qGravitySurface=ᶠ[𝓝 u] fun x=>2*qStatic x*qMetricFlux 1 x:=by filter_upwards[Ioi_mem_nhds U.1] with x X using qGravitySurface_value X
  have M:DifferentiableAt ℝ (qMetricFlux 1) u:=(((differentiableAt_id.const_mul (2:ℝ)).mul (qMass_jet 1 U).differentiableAt).mul (qStatic_diff2 U.1))
  apply HasDerivAt.congr_of_eventuallyEq _ E;apply (((qStatic_diff U.1).hasDerivAt.const_mul 2).fun_mul M.hasDerivAt).congr_deriv
  have G:=gravity_source_from_metric 1 U;rw[(qLapse_jet 1 ⟨U.1,U.2.le⟩).deriv,one_mul] at G
  rw[←G,qGravityMassDensity,qMetricFlux,qMass2,qNormSlope_factor U.1,qSlopeExt,if_neg U.1.ne',qQuartic_density_factor U.1]
  have P:=qMass_independent U.1;have S:=qNormSlope_factor U.1;unfold qNormSlope at S
  have K:2*deriv qStatic u*(2*u*(-1*(qP u*deriv qStatic u)*qStatic u)*deriv qStatic u)+2*qStatic u*deriv (qMetricFlux 1) u-
    2*qStatic u*(deriv (qMetricFlux 1) u+2*1*(sqrt u*qRed u^2*qLogSlope u^2)*qP u*deriv qStatic u)=
    -8*(qP u*deriv qStatic u*qStatic u)*(sqrt u*qRed u^2*qLogSlope u^2):=by
      linear_combination (-4*(qP u*deriv qStatic u*qStatic u))*S
  have B: -8*(qP u*deriv qStatic u*qStatic u)*(sqrt u*qRed u^2*qLogSlope u^2)= -4*(4*(1-u)*(1/2*sqrt u*qRed u^4)*qLogSlope u^3):=by rw[P];ring
  linear_combination K+B
theorem gravity_mass_quartic:(∫u in (0:ℝ)..1,qGravityMassDensity u)=qGravityOverlap/4:=by
  have I:=qGravityLoad_cont.intervalIntegrable_of_Icc (μ:=volume) zero_le_one;have J:=qGravityMass_cont.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one qGravitySurface_cont (fun u U=>qGravitySurface_jet U) (I.sub (J.const_mul 4))
  rw[intervalIntegral.integral_sub I (J.const_mul 4),intervalIntegral.integral_const_mul,show qGravitySurface 1=0 by simp[qGravitySurface],show qGravitySurface 0=0 by simp[qGravitySurface] ] at F
  have A:(∫u in (0:ℝ)..1,qGravityLoad u)=qGravityOverlap:=by rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];rfl
  linarith
#print axioms gravity_mass_quartic
end
end AdS4CFT3.Scalar.Thermal
