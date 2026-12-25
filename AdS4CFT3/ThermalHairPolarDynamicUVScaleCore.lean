import Mathlib

/-!
# Compactified finite-hair master coefficient scale

The genuine scalar/metric master system has an inconvenient UV
coordinate scaling. In the physical inverse radius u=1/r use
rho=u², F=s/r², P=r² p, Q=r b, L=rZ−2s+λd. The displayed
dimensionless coefficients are the exact rescalings of the new
Darboux and geometric master formulas. No global stability
hypothesis is imposed. The actual interface is connected separately
to the physical original coefficients.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

structure Data where
  d : ℝ
  F : ℝ
  L : ℝ
  P : ℝ
  Q : ℝ
  rho : ℝ
  gamma : ℝ
  lam : ℝ
  mass : ℝ

def E (q:Data):ℝ:=q.L-q.d*q.lam
def T (q:Data):ℝ:=q.L+2*q.gamma*q.F*q.P^2

def Bhat (q:Data):ℝ:=
  2*q.gamma*q.d*q.lam*(q.P*(4*q.F+E q*q.rho)-q.d*q.Q)/T q

def Dhat (q:Data):ℝ:=
  -2*q.gamma*(q.P*q.L*(4*q.F+E q*q.rho)-q.d*(q.lam+2)*q.P*q.F-
    q.Q*q.d*q.L)/T q

def Kform (q:Data):ℝ:=2*q.gamma*q.L/T q

def Delta (q:Data):ℝ:=2*q.d^2*q.gamma*q.lam*(q.lam+2)/T q

def Cunit (q:Data):ℝ:= -Kform q*Bhat q/Delta q
def Punit (q:Data):ℝ:= -Dhat q*Bhat q/Delta q

def hC (q:Data):ℝ:=
  -(2*q.F*(q.L-q.d*(q.lam+2))+q.L*E q*q.rho)/(q.F*T q)

def hV (q:Data):ℝ:=2*q.gamma*(q.P*(6*q.F+E q*q.rho)-2*q.d*q.Q)/T q

def hP (q:Data):ℝ:=4*q.gamma*q.P/T q

def Vunit (q:Data):ℝ:=1+q.P*Cunit q

def Hunit (q:Data):ℝ:=hC q*Cunit q+hV q*Vunit q+hP q*Punit q

def areaVel (q:Data):ℝ:=
  Hunit q/2+q.rho*((q.L/(2*q.F)-q.gamma*q.P^2)*Cunit q-q.gamma*q.P)

def qforce (q:Data):ℝ:=q.P*(2*q.F+E q*q.rho)-q.d*q.Q

def normalVel (q:Data):ℝ:=
  (q.d*(q.lam*q.rho+q.mass)+4*q.gamma*q.P^2*q.F*q.rho)*Vunit q-
    qforce q*Hunit q

/-- The physical radial jet divided by u. The rho component is
−2rho since rho=u². -/
def dDot (q:Data):ℝ:=q.gamma*q.d*q.P^2*q.rho
def FDot (q:Data):ℝ:=q.rho*(E q-q.gamma*q.P^2*q.F)
def LDot (q:Data):ℝ:= -q.L+q.d*(q.lam+2)+q.lam*dDot q
def PDot (q:Data):ℝ:=q.d*q.Q/q.F-2*q.P-E q*q.P*q.rho/q.F+q.gamma*q.P^3*q.rho
def QDot (q:Data):ℝ:=q.Q+q.mass*q.P
def rhoDot (q:Data):ℝ:= -2*q.rho

def TDot (q:Data):ℝ:=
  LDot q+2*q.gamma*(FDot q*q.P^2+2*q.F*q.P*PDot q)

def KformDot (q:Data):ℝ:=
  2*q.gamma*(LDot q*T q-q.L*TDot q)/(T q)^2

def Dload (q:Data):ℝ:=
  q.P*q.L*(4*q.F+E q*q.rho)-q.d*(q.lam+2)*q.P*q.F-q.Q*q.d*q.L

def DloadDot (q:Data):ℝ:=
  PDot q*q.L*(4*q.F+E q*q.rho)+q.P*LDot q*(4*q.F+E q*q.rho)+
  q.P*q.L*(4*FDot q+(LDot q-dDot q*q.lam)*q.rho+E q*rhoDot q)-
  (q.lam+2)*(dDot q*q.P*q.F+q.d*PDot q*q.F+q.d*q.P*FDot q)-
  (QDot q*q.d*q.L+q.Q*dDot q*q.L+q.Q*q.d*LDot q)

def DhatDot (q:Data):ℝ:=
  -2*q.gamma*(DloadDot q*T q-Dload q*TDot q)/(T q)^2

def K11 (q:Data):ℝ:=q.L^2/(2*q.d^2*q.lam*q.F*(q.lam+2))
def K12 (q:Data):ℝ:=-q.P*q.L/(2*q.d*q.F*(q.lam+2))
def K22 (q:Data):ℝ:=(q.gamma*q.lam*q.P^2*q.rho+q.lam+2)/(2*q.gamma*q.F*(q.lam+2))

def gravArea (q:Data):ℝ:=
  q.lam*q.d*(2*q.F-(q.lam*q.d+2*q.gamma*q.F*q.P^2)*q.rho)/(2*q.F*T q)

def gravNormal (q:Data):ℝ:=
  -qforce q*(2*q.F+E q*q.rho)*q.d*q.lam/(q.F*T q)

def drift11 (q:Data):ℝ:=-(q.lam*q.d+2*q.gamma*q.F*q.P^2)/(2*q.F)
def drift12 (q:Data):ℝ:=-q.gamma*q.P-K11 q*Bhat q
def drift21 (q:Data):ℝ:=-q.P*gravArea q
def drift22 (q:Data):ℝ:=-q.P*hV q/2+q.gamma*q.P^2*q.rho-K12 q*Bhat q*q.rho

def baseV12 (q:Data):ℝ:=Kform q*gravNormal q-Dhat q*gravArea q

/-- rho times the scalar zero-spectral potential. The denominator is
regular even at rho=0; its leading zero is the BF cancellation target. -/
def baseV22scaled (q:Data):ℝ:=
  KformDot q*Punit q+Kform q*normalVel q-(DhatDot q+2*Dhat q)*Cunit q-Dhat q*areaVel q

def aHat (q:Data):ℝ:=-q.d^3*q.lam^2*(q.lam+2)/q.L^2
def bHat (q:Data):ℝ:=3*q.gamma*q.F
def cHat (q:Data):ℝ:=-2*q.d*q.gamma*q.lam*q.P*q.F/q.L

def cHatDot (q:Data):ℝ:=
  -2*q.gamma*q.lam*((dDot q*q.P*q.F+q.d*PDot q*q.F+q.d*q.P*FDot q)*q.L-
    q.d*q.P*q.F*LDot q)/q.L^2

def bHatDot (q:Data):ℝ:=3*q.gamma*FDot q

def deformedV12 (q:Data):ℝ:=
  baseV12 q+cHatDot q+cHat q+q.rho*aHat q*drift12 q+cHat q*drift22 q+
    q.rho*drift11 q*cHat q+drift21 q*bHat q-
    (q.rho*K11 q*aHat q*cHat q+q.rho*K12 q*(aHat q*bHat q+(cHat q)^2)+
      K22 q*cHat q*bHat q)

def deformedV22scaled (q:Data):ℝ:=
  baseV22scaled q+bHatDot q+3*bHat q+
    2*(q.rho*cHat q*drift12 q+bHat q*drift22 q)-
    (q.rho*K11 q*(cHat q)^2+2*q.rho*K12 q*bHat q*cHat q+K22 q*(bHat q)^2)

def atRho (q:Data) (rho:ℝ):Data:={ q with rho:=rho }

theorem mixedLeading_exact (q:Data) (d:q.d≠0) (f:q.F≠0) (l:q.L≠0)
    (g:q.gamma≠0) (lam:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    deformedV12 (atRho q 0)=
      2*q.P^2*q.F*q.d*q.gamma^2*q.lam*
      (-6*q.Q*q.L^2*q.d-8*q.Q*q.L*q.P^2*q.F*q.d*q.gamma+
        9*q.L^2*q.P*q.F+18*q.L*q.P^3*q.F^2*q.gamma+
        4*q.L*q.P*q.F*q.d*(q.lam+2)+4*q.P^3*q.F^2*q.d*q.gamma*(q.lam+2))/
      (q.L^2*(T q)^2):=by
  dsimp only [deformedV12,baseV12,cHatDot,cHat,aHat,bHat,drift11,drift12,drift21,drift22,
    gravArea,gravNormal,qforce,hV,Bhat,Dhat,Kform,K11,K12,K22,LDot,FDot,PDot,dDot,E,T,atRho]
  simp only [mul_zero,zero_mul,add_zero,sub_zero]
  have t':q.L+2*q.gamma*q.F*q.P^2≠0:=tn
  field_simp [d,f,l,g,lam,l2,t']
  ring

#print axioms mixedLeading_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
