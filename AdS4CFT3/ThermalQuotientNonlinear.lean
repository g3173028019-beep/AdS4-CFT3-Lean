import AdS4CFT3.ThermalQuotientBranch
import AdS4CFT3.ThermalQuotientInhomogeneous

/-! The nonlinear fixed point is a genuine solution of the bulk equation
on the black-hole exterior, with a regular horizon and a renormalized BF
response. The metric is fixed: no gravitational backreaction is asserted. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qBranchLoad (t:ℝ):ℝ→ℝ:=qDatum ((qState t)^3)
def qBranchCoeff (t:ℝ):ℝ:=∫u in Ioo (0:ℝ) 1,qBranchLoad t u
def qFullField (α t:ℝ)(u:ℝ):ℝ:=α*qStatic u+(α*t)*qCorrection (qBranchLoad t) u
def qBeta (μ α t:ℝ):ℝ:=α*(3*Real.log 2+Real.log μ)-α*t*qBranchCoeff t
lemma qBranchLoad_cont (t:ℝ):ContinuousOn (qBranchLoad t) (Icc 0 1):=qDatum_cont _
lemma qEvaluate_pow (h:QProfile)(n:ℕ)(u:ℝ):qEvaluate (h^n) u=qEvaluate h u^n:=rfl
lemma qBranchLoad_eq (t u:ℝ):qBranchLoad t u=qQuarticDensity u*qEvaluate (qState t) u^3:=rfl
lemma qState_scalar {t:ℝ}(T:qSmall t){u:ℝ}(U:u∈Icc (0:ℝ) 1):qEvaluate (qState t) u=1-t*qGreen (qBranchLoad t) u:=by
  have X:=congrArg (fun h:QProfile=>h ⟨u,U⟩) (qState_nonlinear T)
  change qEvaluate (qState t) (⟨u,U⟩:QInterval)=_;rw[qEvaluate_apply];exact X
lemma qFullField_eq {t:ℝ}(T:qSmall t)(α:ℝ){u:ℝ}(U:u∈Icc (0:ℝ) 1):qFullField α t u=α*qStatic u*qEvaluate (qState t) u:=by
  rw[qState_scalar T U,qFullField,qCorrection];ring
lemma qCorrection_eqn {d:ℝ→ℝ}(D:ContinuousOn d (Icc 0 1)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qStatic u*qKG (qCorrection d) u=u^(3/2:ℝ)*d u/2:=by
  have V:=(qCorrection_jet D ⟨U.1,U.2.le⟩).differentiableAt
  have J:=qWronskian_KG qStatic (qCorrection d) U.1 (qStatic_diff U.1) (qStatic_diff2 U.1) V (qCorrection_diff2 D U)
  rw[qStatic_KG U,mul_zero,sub_zero,(qWronskian_source D U).deriv] at J;linear_combination J
lemma qBranchLoad_equation (t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qKG (qCorrection (qBranchLoad t)) u=qStatic u^3*qEvaluate (qState t) u^3/(4*u):=by
  have D:=qCorrection_eqn (qBranchLoad_cont t) U;rw[qBranchLoad_eq,qQuartic_weight U.1] at D
  have X:u^(3/2:ℝ)*u^(-(5/2):ℝ)=u⁻¹:=by rw[←Real.rpow_add U.1,show (3/2:ℝ)+ -(5/2)= -1 by norm_num,Real.rpow_neg U.1.le,Real.rpow_one]
  apply (mul_left_cancel₀ (qStatic_pos U.1).ne');calc
    _=u^(3/2:ℝ)*(1/2*u^(-(5/2):ℝ)*qStatic u^4*qEvaluate (qState t) u^3)/2:=D
    _=_:=by rw[show u^(3/2:ℝ)*(1/2*u^(-(5/2):ℝ)*qStatic u^4*qEvaluate (qState t) u^3)/2=u^(3/2:ℝ)*u^(-(5/2):ℝ)*qStatic u^4*qEvaluate (qState t) u^3/4 by ring,X];field_simp[U.1.ne'] <;> ring
lemma qFull_jet (α t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    HasDerivAt (qFullField α t) (α*deriv qStatic u+(α*t)*deriv (qCorrection (qBranchLoad t)) u) u:=
  ((qStatic_diff U.1).hasDerivAt.const_mul α).add (((qCorrection_jet (qBranchLoad_cont t) U).differentiableAt.hasDerivAt).const_mul _)
lemma qFull_jet2 (α t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (deriv (qFullField α t)) (α*deriv (deriv qStatic) u+(α*t)*deriv (deriv (qCorrection (qBranchLoad t))) u) u:=by
  have E:deriv (qFullField α t)=ᶠ[𝓝 u] fun v=>α*deriv qStatic v+(α*t)*deriv (qCorrection (qBranchLoad t)) v:=by filter_upwards[isOpen_Ioo.mem_nhds U] with v V;exact (qFull_jet α t ⟨V.1,V.2.le⟩).deriv
  exact (((qStatic_diff2 U.1).hasDerivAt.const_mul α).add ((qCorrection_diff2 (qBranchLoad_cont t) U).hasDerivAt.const_mul _)).congr_of_eventuallyEq E
lemma qFull_KG_linear (α t:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):qKG (qFullField α t) u=α*qKG qStatic u+(α*t)*qKG (qCorrection (qBranchLoad t)) u:=by
  unfold qKG;rw[(qFull_jet2 α t U).deriv,(qFull_jet α t ⟨U.1,U.2.le⟩).deriv,qFullField];ring
theorem nonlinear_quotient_KG (α g:ℝ)(T:qSmall (g*α^2)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    4*(u:ℂ)*compactKG 0 (-(9/4)) 0 (fun x=>(qFullField α (g*α^2) x:ℂ)) u=(g:ℂ)*(qFullField α (g*α^2) u:ℂ)^3:=by
  let t:=g*α^2
  rw[qEmbed_KG _ U (fun _ V=>(qFull_jet α t ⟨V.1,V.2.le⟩).differentiableAt) (qFull_jet2 α t U).differentiableAt,qFull_KG_linear α t U,qStatic_KG U,qBranchLoad_equation t U,qFullField_eq T α ⟨U.1.le,U.2.le⟩]
  unfold t;push_cast;field_simp[Complex.ofReal_ne_zero.mpr U.1.ne'] <;> ring
theorem nonlinear_boundary_trace {μ:ℝ}(M:0<μ)(α t:ℝ):
    Tendsto (fun u:ℝ=>qFullField α t u/u^(3/4:ℝ)+α*Real.log (μ*Real.sqrt u)) (𝓝[>]0) (𝓝 (qBeta μ α t)):=by
  have C:=qCorrection_trace (qBranchLoad_cont t)
  have J:=(qRed_trace.add_const (Real.log μ)).const_mul α |>.add (C.const_mul (α*t))
  apply (show Tendsto (fun u:ℝ=>α*(qRed u+Real.log u/2+Real.log μ)+(α*t)*(qCorrection (qBranchLoad t) u/u^(3/4:ℝ))) (𝓝[>]0) (𝓝 (qBeta μ α t)) by simpa [qBeta,qBranchCoeff,Pi.add_def,sub_eq_add_neg] using J).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;have X:0<u:=U
  rw[Real.log_mul M.ne' (Real.sqrt_pos.mpr X).ne',Real.log_sqrt X.le,qFullField,qStatic];field_simp[(Real.rpow_pos_of_pos X (3/4:ℝ)).ne'] <;> ring
#print axioms nonlinear_quotient_KG
#print axioms nonlinear_boundary_trace
end
end AdS4CFT3.Scalar.Thermal
