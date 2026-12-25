import AdS4CFT3.ThermalHairPolarDynamicUVScalarCancellation

/-!
# Complete compactified UV potential entries

The gravitation diagonal contains a regular factor rho before
deformation; after multiplying by the physical spectral weight
the remaining coefficient is F times this compactified expression.
The nonlinear scalar correction preserves the mixed cancellation:
indeed it is a term of fifth order in the decaying amplitudes P,Q
on rho=0. The scalar diagonal cancellation is exact on the full
BF face, not merely of fifth order.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

def aHatDot (q:Data):ℝ:=
  -q.lam^2*(q.lam+2)*(3*q.d^2*dDot q*q.L-2*q.d^3*LDot q)/q.L^3

def baseV11normalized (q:Data):ℝ:=
  q.d^2*q.lam*(q.lam+2)/T q*gravArea q+
    2*q.d*q.gamma*q.lam*q.P/T q*gravNormal q

/-- V11/rho for the actual symmetric S-shift, evaluated on the
compactified physical coefficient formulas. -/
def deformedV11normalized (q:Data):ℝ:=
  baseV11normalized q+aHatDot q-aHat q+
    2*q.rho*aHat q*drift11 q+2*cHat q*drift21 q-
      (q.rho*K11 q*(aHat q)^2+2*q.rho*K12 q*aHat q*cHat q+K22 q*(cHat q)^2)

/-- The corrected mixed coefficient retains the exact factor P²
on rho=0. Separate the linear and higher powers in the remaining
amplitude so that both BF logarithmic branches are allowed. -/
def mixedPfactor (q:Data):ℝ:=
  2*q.F*q.d*q.gamma^2*q.lam*
    (-6*q.Q*q.L^2*q.d-8*q.Q*q.L*q.P^2*q.F*q.d*q.gamma+
      9*q.L^2*q.P*q.F+18*q.L*q.P^3*q.F^2*q.gamma+
      4*q.L*q.P*q.F*q.d*(q.lam+2)+
      4*q.P^3*q.F^2*q.d*q.gamma*(q.lam+2))/(q.L^2*(T q)^2)+
  8*q.gamma^3*q.d^2*q.lam*q.F^2*q.P^2*(q.Q-3*q.P)/(q.L*(T q)^2)

theorem corrected_mixed_face_factored (q:Data)
    (d:q.d≠0) (f:q.F≠0) (l:q.L≠0)
    (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    correctedV12 (atRho q 0)=q.P^2*mixedPfactor q:=by
  have e:extraBhat (atRho q 0)*(drift21 (atRho q 0)-(atRho q 0).rho*
      K12 (atRho q 0)*aHat (atRho q 0)-K22 (atRho q 0)*cHat (atRho q 0))=
      8*q.gamma^3*q.d^2*q.lam*q.F^2*q.P^4*(q.Q-3*q.P)/(q.L*(T q)^2):=by
    have A:extraBhat (atRho q 0)=4*q.gamma^2*q.d*q.F*q.P*(q.Q-3*q.P)/T q:=rfl
    have B:drift21 (atRho q 0)= -q.P*(q.lam*q.d/T q):=by
      change -q.P*(q.lam*q.d*(2*q.F-(q.lam*q.d+2*q.gamma*q.F*q.P^2)*0)/
        (2*q.F*T q))=_
      simp only [mul_zero,sub_zero]
      field_simp [f,tn]
    have C:K22 (atRho q 0)=1/(2*q.gamma*q.F):=by
      change (q.gamma*q.lam*q.P^2*0+q.lam+2)/(2*q.gamma*q.F*(q.lam+2))=_
      simp only [mul_zero,zero_add]
      field_simp [f,g,l2]
    have D:cHat (atRho q 0)= -2*q.d*q.gamma*q.lam*q.P*q.F/q.L:=rfl
    rw [A,B,C,D,show (atRho q 0).rho=0 by rfl,zero_mul,zero_mul,sub_zero]
    field_simp [d,f,l,g,lam,l2,tn]
    unfold T
    ring
  unfold correctedV12
  rw [mixedLeading_exact q d f l g lam l2 tn,e]
  unfold mixedPfactor
  ring

/-- At P=Q=0 the compactification gravitation diagonal has a
finite strictly positive reference coefficient for positive lambda. -/
theorem grav_uv_bald_limit (g l:ℝ) (gn:g≠0) (ln:l≠0) (l2:l+2≠0):
    deformedV11normalized
      ⟨1,1,l+2,0,0,0,g,l,-(9/4)⟩=2*l^2/(l+2):=by
  dsimp [deformedV11normalized,baseV11normalized,gravArea,gravNormal,qforce,
    aHatDot,aHat,LDot,dDot,drift11,drift21,cHat,K11,K12,K22,E,T]
  field_simp [gn,ln,l2]
  <;> ring

#print axioms corrected_mixed_face_factored
#print axioms grav_uv_bald_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
