import AdS4CFT3.ThermalHairPolarDynamicUVCompletePotential

/-!
# Real mixed-Robin running BF counterterm preserves the finite-hair cancellation

At an AdS4 BF boundary, real Robin beta=kappa alpha permits a
nonvanishing logarithmic scalar source. The physical shifted
momentum requires an additional term −2γrs/(log(r/mu)+kappa).
In compact variables θ=(log(r/mu)+kappa)^-1, the added bHat is
−2γF θ, with exact normalized jet −2γFDot θ+2γF θ².

The earlier nonlinear scalar correction is exactly what makes
all terms linear in this Robin counterterm vanish on the full
finite-hair BF face. Its quadratic and derivative terms then
cancel. This is not an expansion in θ or in the background
hair. The mixed correction is again only cubic in the scalar
background amplitude P.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

def robinBhat (q:Data) (theta:ℝ):ℝ:= -2*q.gamma*q.F*theta
def robinBhatDot (q:Data) (theta:ℝ):ℝ:=
  -2*q.gamma*FDot q*theta+2*q.gamma*q.F*theta^2

def robinV22scaled (q:Data) (theta:ℝ):ℝ:=
  correctedV22scaled q+robinBhatDot q theta+3*robinBhat q theta+
    2*robinBhat q theta*drift22 q-2*q.rho*K12 q*cHat q*robinBhat q theta-
      K22 q*(2*correctedBhat q*robinBhat q theta+(robinBhat q theta)^2)

def robinV12 (q:Data) (theta:ℝ):ℝ:=
  correctedV12 q+robinBhat q theta*(drift21 q-q.rho*K12 q*aHat q-K22 q*cHat q)

/-- On the BF face the corrected finite-hair b shift is exactly
matched to the scalar drift: the Robin linear term vanishes. -/
theorem corrected_scalar_drift_matching (q:Data) (d:q.d≠0) (g:q.gamma≠0)
    (l2:q.lam+2≠0):
    3+2*drift22 (bfBoundaryData q)-
      2*K22 (bfBoundaryData q)*correctedBhat (bfBoundaryData q)=0:=by
  dsimp only [drift22,hV,K22,K12,correctedBhat,bHat,extraBhat,extraBload,bfBoundaryData]
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  field_simp [d,g,l2]
  ring

theorem robin_scalar_face_exact (q:Data) (theta:ℝ)
    (d:q.d≠0) (l:q.L≠0) (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0)
    (tn:q.L+2*q.d*q.gamma*q.P^2≠0):
    robinV22scaled (bfBoundaryData q) theta=0:=by
  have base:=corrected_scalarLeading_zero q d l g lam l2 tn
  have matching:=corrected_scalar_drift_matching q d g l2
  let y:=bfBoundaryData q
  have e:robinV22scaled y theta=
      correctedV22scaled y+robinBhat y theta*(3+2*drift22 y-2*K22 y*correctedBhat y) +
      robinBhatDot y theta-K22 y*(robinBhat y theta)^2-
      2*y.rho*K12 y*cHat y*robinBhat y theta:=by unfold robinV22scaled;ring
  rw [e,base,matching]
  dsimp only [y,robinBhat,robinBhatDot,K22,FDot,bfBoundaryData]
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  field_simp [d,g,l2]
  ring

theorem mixed_shift_direction_face (q:Data) (d:q.d≠0) (f:q.F≠0) (l:q.L≠0)
    (g:q.gamma≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    drift21 (atRho q 0)-(atRho q 0).rho*K12 (atRho q 0)*aHat (atRho q 0)-
      K22 (atRho q 0)*cHat (atRho q 0)=
        2*q.d*q.gamma*q.lam*q.F*q.P^3/(q.L*T q):=by
  have A:drift21 (atRho q 0)= -q.P*(q.lam*q.d/T q):=by
    change -q.P*(q.lam*q.d*(2*q.F-(q.lam*q.d+2*q.gamma*q.F*q.P^2)*0)/
      (2*q.F*T q))=_
    simp only [mul_zero,sub_zero]
    field_simp [f,tn]
  have B:K22 (atRho q 0)=1/(2*q.gamma*q.F):=by
    change (q.gamma*q.lam*q.P^2*0+q.lam+2)/(2*q.gamma*q.F*(q.lam+2))=_
    simp only [mul_zero,zero_add]
    field_simp [f,g,l2]
  have C:cHat (atRho q 0)= -2*q.d*q.gamma*q.lam*q.P*q.F/q.L:=rfl
  rw [A,B,C,show (atRho q 0).rho=0 by rfl,zero_mul,zero_mul,sub_zero]
  field_simp [d,f,l,g,l2,tn]
  unfold T
  ring

theorem robin_mixed_face_factored (q:Data) (theta:ℝ)
    (d:q.d≠0) (f:q.F≠0) (l:q.L≠0)
    (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    robinV12 (atRho q 0) theta=q.P^2*mixedPfactor q-
      4*q.d*q.gamma^2*q.lam*q.F^2*theta*q.P^3/(q.L*T q):=by
  unfold robinV12 robinBhat
  rw [corrected_mixed_face_factored q d f l g lam l2 tn,
    mixed_shift_direction_face q d f l g l2 tn]
  dsimp only [atRho]
  ring

#print axioms robin_scalar_face_exact
#print axioms robin_mixed_face_factored
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
