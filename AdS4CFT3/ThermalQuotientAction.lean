import AdS4CFT3.ThermalQuotientNonlinear

/-! Off-shell reduction of the probe radial action. A local background
quadratic boundary subtraction leaves the positive ground-state kinetic
density. For the interacting solution the conjugate radial momentum is
computed including both endpoints; the sign of the boundary scheme term
is not inferred from the expected free-energy difference. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qM (u:ℝ):ℝ:=qP u*qStatic u^2
def qKinetic (h:ℝ→ℝ)(u:ℝ):ℝ:=qM u*(deriv h u)^2
def qBare (h:ℝ→ℝ)(u:ℝ):ℝ:=qP u*(deriv (fun x=>qStatic x*h x) u)^2-(9/16)*u^(-(5/2):ℝ)*(qStatic u*h u)^2
def qCounter (h:ℝ→ℝ)(u:ℝ):ℝ:=(qP u*deriv qStatic u)*qStatic u*h u^2
lemma qPdiv_static {u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>qP x*deriv qStatic x) (-(9/16)*u^(-(5/2):ℝ)*qStatic u) u:=by
  apply (((qP_jet U.1).differentiableAt.hasDerivAt).fun_mul (qStatic_diff2 U.1).hasDerivAt).congr_deriv
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos U.1 (3/2:ℝ)).ne'
  obtain ⟨M,P⟩:=qP_scale U.1;have K:=qStatic_KG U;unfold qKG at K
  have X:u^(3/2:ℝ)*u^(-(5/2):ℝ)=u⁻¹:=by rw[←Real.rpow_add U.1,show (3/2:ℝ)+ -(5/2)= -1 by norm_num,Real.rpow_neg U.1.le,Real.rpow_one]
  rw[show u^(3/2:ℝ)*(deriv qP u*deriv qStatic u+qP u*deriv (deriv qStatic) u)=u^(3/2:ℝ)*deriv qP u*deriv qStatic u+(u^(3/2:ℝ)*qP u)*deriv (deriv qStatic) u by ring,P,M,show u^(3/2:ℝ)*(-(9/16)*u^(-(5/2):ℝ)*qStatic u)= -(9/16)*(u^(3/2:ℝ)*u^(-(5/2):ℝ))*qStatic u by ring,X]
  field_simp[U.1.ne'] at K ⊢;linear_combination K
/-- Pointwise off-shell identity on every finite cutoff slab. The
counterterm is local in field value, using only the known vacuum solution. -/
theorem ground_state_subtraction {h:ℝ→ℝ}{u:ℝ}(U:u∈Ioo (0:ℝ) 1)(H:DifferentiableAt ℝ h u):
    qBare h u=qKinetic h u+deriv (qCounter h) u:=by
  have F:=qStatic_diff U.1
  have C:=(((qPdiv_static U).fun_mul F.hasDerivAt).fun_mul (H.hasDerivAt.pow 2)).deriv
  change deriv (qCounter h) u=_ at C
  rw[qBare,qKinetic,qM,(F.hasDerivAt.fun_mul H.hasDerivAt).deriv,C];simp only[Pi.pow_apply];ring
def qRatioField (α t:ℝ)(u:ℝ):ℝ:=α*(1-t*qGreen (qBranchLoad t) u)
def qMomentum (α t:ℝ)(u:ℝ):ℝ:= -(α*t/2)*qTail (qBranchLoad t) u
lemma qRatio_cont (α t:ℝ):ContinuousOn (qRatioField α t) (Icc 0 1):=continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (qGreen_cont (qBranchLoad_cont t))))
lemma qRatio_zero (α t:ℝ):qRatioField α t 0=α:=by simp[qRatioField,qGreen]
lemma qRatio_field (α t u:ℝ):qFullField α t u=qStatic u*qRatioField α t u:=by unfold qFullField qCorrection qRatioField;ring
lemma qRatio_state {t:ℝ}(T:qSmall t)(α:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):qRatioField α t u=α*qEvaluate (qState t) u:=by rw[qRatioField,qState_scalar T U]
lemma qRatio_jet (α t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    HasDerivAt (qRatioField α t) (-(α*t)*qGreenSlope (qBranchLoad t) u) u:=by
  apply ((((qGreen_jet (qBranchLoad_cont t) U).const_mul t).const_sub 1).const_mul α).congr_deriv;ring
lemma qMomentum_value (α t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):qM u*deriv (qRatioField α t) u=qMomentum α t u:=by
  rw[qM,qP_mass U.1,(qRatio_jet α t U).deriv,qGreenSlope,qMomentum,←qTailAvg_eq _ u];field_simp[U.1.ne',(qRed_positive U.1).ne'] <;> ring
lemma qMomentum_zero (α t:ℝ):qMomentum α t 0= -(α*t/2)*qBranchCoeff t:=by rw[qMomentum,←qTailAvg_eq _ 0,sub_zero,one_mul,qTailAvg_zero];rfl
lemma qMomentum_one (α t:ℝ):qMomentum α t 1=0:=by simp[qMomentum,qTail]
lemma qMomentum_cont (α t:ℝ):Continuous (qMomentum α t):=by apply Continuous.const_mul;exact continuous_iff_continuousAt.mpr fun u=>(qTail_d (qBranchLoad_cont t) u).continuousAt
lemma qMomentum_jet (α t:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):HasDerivAt (qMomentum α t) (α*t/2*qBranchLoad t u) u:=by
  apply ((qTail_d (qBranchLoad_cont t) u).const_mul (-(α*t/2))).congr_deriv;rw[qLoad,qClamp_eq U];ring
lemma qMomentum_source (α g:ℝ)(T:qSmall (g*α^2)){u:ℝ}(U:u∈Icc (0:ℝ) 1):
    HasDerivAt (qMomentum α (g*α^2)) (g/2*qQuarticDensity u*qRatioField α (g*α^2) u^3) u:=by
  apply (qMomentum_jet α (g*α^2) U).congr_deriv;rw[qBranchLoad_eq,qRatio_state T α U];ring
#print axioms ground_state_subtraction
#print axioms qMomentum_source
end
end AdS4CFT3.Scalar.Thermal
