import AdS4CFT3.ThermalQuotientHairPhase
/-! Exact pushforward of the compact-radius constraints and scalar flux to
physical areal radius r>R, including the constant vacuum mass and R³ 
normalization of the matter mass. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qUAR (R r:ℝ):ℝ:=(R/r)^2
def qUDr (R r:ℝ):ℝ:= -2*qUAR R r/r
def qPull (R:ℝ)(v:ℝ→ℝ)(r:ℝ):ℝ:=v (qUAR R r)
def qPhysM (R:ℝ)(m:ℝ→ℝ)(r:ℝ):ℝ:=qVacMass R+R^3*qPull R m r
def qPhysB (R:ℝ)(m:ℝ→ℝ)(r:ℝ):ℝ:=qBlack r (qPhysM R m r)
lemma qUAR_mem {R r:ℝ}(A:0<R)(B:R<r):qUAR R r∈Ioo (0:ℝ) 1:=by
  have P:=div_pos A (A.trans B);have S:R/r<1:=(div_lt_one (A.trans B)).mpr B;exact ⟨sq_pos_of_pos P,by unfold qUAR;nlinarith [mul_pos (sub_pos.mpr S) (show 0<1+R/r by linarith)]⟩
lemma qUAR_sqrt {R r:ℝ}(A:0<R)(B:R<r):sqrt (qUAR R r)=R/r:=Real.sqrt_sq (div_pos A (A.trans B)).le
lemma qUAR_jet (R:ℝ){r:ℝ}(P:r≠0):HasDerivAt (qUAR R) (qUDr R r) r:=by
  apply (((hasDerivAt_const r R).fun_div (hasDerivAt_id r) P).pow 2).congr_deriv;unfold qUDr qUAR;dsimp;field_simp[P] <;> ring
lemma qPull_jet {R r:ℝ}(P:r≠0){v:ℝ→ℝ}{z:ℝ}(D:HasDerivAt v z (qUAR R r)):HasDerivAt (qPull R v) (z*qUDr R r) r:=D.comp r (qUAR_jet R P)
lemma qArealBlackFlux {R r:ℝ}(A:0<R)(B:R<r)(m:ℝ→ℝ):
    let u:=qUAR R r;let t:=qShapeShift R
    sqrt u*qPhysB R m r/R^2=qAreaP t u-2*u*m u:=by
  let u:=qUAR R r;have U:=qUAR_mem A B;have P:=A.trans B;have S:sqrt u=R/r:=qUAR_sqrt A B
  have E:R/sqrt u=r:=by rw[S];field_simp[A.ne',P.ne']
  have H:=qSchwarzschild_weight A U.1;change sqrt u*qBlack (R/sqrt u) (qVacMass R)/R^2=qAreaP (qShapeShift R) u at H;rw[E] at H
  dsimp only;change sqrt u*qBlack r (qVacMass R+R^3*m u)/R^2=qAreaP (qShapeShift R) u-2*u*m u;rw[←H,S];unfold qBlack u qUAR;field_simp[A.ne',P.ne'] <;> ring
lemma qLapse_radial {R r:ℝ}(A:0<R)(B:R<r)(z γ:ℝ):
    (2*γ*qUAR R r*z^2)*qUDr R r= -γ*r*(z*qUDr R r)^2:=by unfold qUDr;field_simp[(A.trans B).ne'] <;> ring
lemma qMass_radial {R r:ℝ}(A:0<R)(B:R<r)(m:ℝ→ℝ)(z V γ:ℝ):
    let u:=qUAR R r;let t:=qShapeShift R
    R^3*(2*γ*u*z^2*m u-γ*(qAreaP t u*z^2+(1/2)*u^(-(5/2):ℝ)*V))*qUDr R r=
    γ*r^2*(qPhysB R m r*(z*qUDr R r)^2/2+V):=by
  let u:=qUAR R r;have U:=qUAR_mem A B;have P:=A.trans B
  have E:=qArealBlackFlux A B m;change sqrt u*qPhysB R m r/R^2=qAreaP _ u-2*u*m u at E
  have K:qAreaP (qShapeShift R) u=sqrt u*qPhysB R m r/R^2+2*u*m u:=by linarith
  dsimp only;change R^3*(2*γ*u*z^2*m u-γ*(qAreaP _ u*z^2+(1/2)*u^(-(5/2):ℝ)*V))*(-2*u/r)=γ*r^2*(qPhysB R m r*(z*(-2*u/r))^2/2+V)
  rw[K,(qRadialFactors U.1).2.1,show sqrt u=R/r from qUAR_sqrt A B];unfold u qUAR;field_simp[A.ne',P.ne'] <;> ring
def qRadFlux (R:ℝ)(m χ v:ℝ→ℝ)(r:ℝ):ℝ:=r^2*Real.exp (-(qPull R χ r))*qPhysB R m r*deriv (qPull R v) r
def qCompFlux (t:ℝ)(m χ v:ℝ→ℝ)(u:ℝ):ℝ:=Real.exp (-(χ u))*(qAreaP t u-2*u*m u)*deriv v u
lemma qFlux_radial {R r:ℝ}(A:0<R)(B:R<r)(m χ v:ℝ→ℝ)(V:DifferentiableAt ℝ v (qUAR R r)):
    qRadFlux R m χ v r= -2*R^3*qCompFlux (qShapeShift R) m χ v (qUAR R r):=by
  let u:=qUAR R r;have P:=A.trans B;have E:=qArealBlackFlux A B m
  change sqrt u*qPhysB R m r/R^2=qAreaP (qShapeShift R) u-2*u*m u at E
  rw[qRadFlux,(qPull_jet P.ne' V.hasDerivAt).deriv,qCompFlux,←E,qUAR_sqrt A B];unfold qPull qUDr qUAR;field_simp[P.ne',A.ne'] <;> ring
def qPotentialD (g x:ℝ):ℝ:= -(9/4)*x+g*x^3
lemma qPotential_jet (g x:ℝ):HasDerivAt (qPotential g) (qPotentialD g x) x:=by
  apply ((((hasDerivAt_id x).pow 2).const_mul (-(9/8))).add (((hasDerivAt_id x).pow 4).const_mul (g/4))).congr_deriv;unfold qPotentialD;dsimp;ring
#print axioms qMass_radial
#print axioms qFlux_radial
end
end AdS4CFT3.Scalar.Thermal
