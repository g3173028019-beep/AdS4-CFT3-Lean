import AdS4CFT3.ThermalHairPolarDynamicUVScaleCore

/-!
# Nonlinear BF diagonal deformation: exact UV scalar cancellation

The linear mixed correction c removes the bad UV off-diagonal
term, but the scalar diagonal would still contain a negative
quadratic hair contribution at order 1/rho. The rational extra
shift below is not a truncated small-hair ansatz. At rho=0,
F=d and BF mass −9/4 the entire normalized scalar potential
vanishes identically, for arbitrary P,Q,L where the chart is
nondegenerate. Its expansion automatically cancels both the
quadratic and quartic logarithmic terms.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

def extraBload (q:Data):ℝ:=4*q.gamma^2*q.d*q.F*q.P*(q.Q-3*q.P)
def extraBloadDot (q:Data):ℝ:=
  4*q.gamma^2*((dDot q*q.F*q.P+q.d*FDot q*q.P+q.d*q.F*PDot q)*(q.Q-3*q.P)+
    q.d*q.F*q.P*(QDot q-3*PDot q))

def extraBhat (q:Data):ℝ:=extraBload q/T q

def extraBhatDot (q:Data):ℝ:=
  (extraBloadDot q*T q-extraBload q*TDot q)/(T q)^2

def correctedBhat (q:Data):ℝ:=bHat q+extraBhat q

def correctedBhatDot (q:Data):ℝ:=bHatDot q+extraBhatDot q

def correctedV12 (q:Data):ℝ:=
  deformedV12 q+extraBhat q*(drift21 q-q.rho*K12 q*aHat q-K22 q*cHat q)

def correctedV22scaled (q:Data):ℝ:=
  deformedV22scaled q+extraBhatDot q+3*extraBhat q+
    2*extraBhat q*drift22 q-2*q.rho*K12 q*cHat q*extraBhat q-
      K22 q*(2*bHat q*extraBhat q+(extraBhat q)^2)

def bfBoundaryData (q:Data):Data:=
  {q with F:=q.d,rho:=0,mass:= -(9/4)}

def scalarLeadingRaw (q:Data):ℝ:=
  q.gamma^2*q.d^2*(
    -4*q.Q^2*q.L+24*q.L*q.P*q.Q-27*q.L*q.P^2+
    24*q.P^3*q.Q*q.d*q.gamma-54*q.P^4*q.d*q.gamma+
    4*q.P*q.Q*q.d*(q.lam+2)-12*q.P^2*q.d*(q.lam+2))/(q.L+2*q.d*q.gamma*q.P^2)^2

/- The exact uncorrected scalar residue is nonzero even when the
bare scalar mass is precisely at the BF bound. Its polynomial form
is useful for auditing the nonlinear correction. -/
set_option maxHeartbeats 1600000 in
theorem scalarLeading_raw_exact (q:Data) (d:q.d≠0) (l:q.L≠0)
    (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0)
    (tn:q.L+2*q.d*q.gamma*q.P^2≠0):
    deformedV22scaled (bfBoundaryData q)=scalarLeadingRaw q:=by
  dsimp only [deformedV22scaled,baseV22scaled,KformDot,DhatDot,DloadDot,Dload,
    Kform,Cunit,Punit,Bhat,Dhat,Delta,normalVel,areaVel,Vunit,Hunit,qforce,hC,hV,hP,
    drift12,drift22,K11,K12,K22,cHat,bHat,bHatDot,TDot,LDot,FDot,PDot,QDot,rhoDot,dDot,E,T,bfBoundaryData,scalarLeadingRaw]
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  have tn':q.L+2*q.gamma*q.d*q.P^2≠0:=by convert tn using 1 <;> ring
  field_simp [d,l,g,lam,l2,tn,tn']
  ring

/- At the exact BF boundary face the nonlinear counterterm eliminates
the full scalar residue, not just its leading Taylor coefficients. -/
set_option maxHeartbeats 1200000 in
theorem corrected_scalarLeading_zero (q:Data) (d:q.d≠0) (l:q.L≠0)
    (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0)
    (tn:q.L+2*q.d*q.gamma*q.P^2≠0):
    correctedV22scaled (bfBoundaryData q)=0:=by
  unfold correctedV22scaled
  rw [scalarLeading_raw_exact q d l g lam l2 tn]
  dsimp only [extraBhat,extraBhatDot,extraBload,extraBloadDot,drift22,K22,K12,hV,cHat,bHat,
    TDot,LDot,FDot,PDot,QDot,dDot,E,T,bfBoundaryData,scalarLeadingRaw]
  simp only [zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero]
  have tn':q.L+2*q.gamma*q.d*q.P^2≠0:=by convert tn using 1 <;> ring
  field_simp [d,l,g,lam,l2,tn,tn']
  ring

#print axioms scalarLeading_raw_exact
#print axioms corrected_scalarLeading_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
