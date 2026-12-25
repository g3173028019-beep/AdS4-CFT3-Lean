import AdS4CFT3.ThermalHairPolarDynamicUVCompletePotential

/-!
# Regular F-weighted master coefficients at the nonextremal horizon

At the tip the compactified speed F vanishes while rho remains
positive. Multiplication by F is the physical conversion from
the reduced potential to the spectral weight comparison. Every
coefficient below replaces a potentially singular 1/F with its
exact weighted numerator, including the background scalar
gradient derivative. The original horizon KG condition is
P*(L−dλ)*rho=dQ; no higher radial smoothness is required.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
namespace Tip

def pDotW (q:Data):ℝ:=
  q.d*q.Q-2*q.P*q.F-E q*q.P*q.rho+q.gamma*q.P^3*q.rho*q.F

def tDotW (q:Data):ℝ:=
  q.F*LDot q+2*q.gamma*(q.F*FDot q*q.P^2+2*q.F*q.P*pDotW q)

def kDotW (q:Data):ℝ:=
  2*q.gamma*(q.F*LDot q*T q-q.L*tDotW q)/(T q)^2

def dLoadDotW (q:Data):ℝ:=
  pDotW q*q.L*(4*q.F+E q*q.rho)+q.F*q.P*LDot q*(4*q.F+E q*q.rho)+
  q.F*q.P*q.L*(4*FDot q+(LDot q-dDot q*q.lam)*q.rho+E q*rhoDot q)-
  (q.lam+2)*(q.F*dDot q*q.P*q.F+q.d*pDotW q*q.F+q.d*q.P*q.F*FDot q)-
  q.F*(QDot q*q.d*q.L+q.Q*dDot q*q.L+q.Q*q.d*LDot q)

def dDotW (q:Data):ℝ:=
  -2*q.gamma*(dLoadDotW q*T q-Dload q*tDotW q)/(T q)^2

def hcW (q:Data):ℝ:=
  -(2*q.F*(q.L-q.d*(q.lam+2))+q.L*E q*q.rho)/T q

def hU (q:Data):ℝ:=
  hcW q*Cunit q+q.F*hV q*Vunit q+q.F*hP q*Punit q

def areaW (q:Data):ℝ:=
  hU q/2+q.rho*((q.L/2-q.F*q.gamma*q.P^2)*Cunit q-q.F*q.gamma*q.P)

def normalW (q:Data):ℝ:=
  q.F*(q.d*(q.lam*q.rho+q.mass)+4*q.gamma*q.P^2*q.F*q.rho)*Vunit q-qforce q*hU q

def k11W (q:Data):ℝ:=q.L^2/(2*q.d^2*q.lam*(q.lam+2))
def k12W (q:Data):ℝ:=-q.P*q.L/(2*q.d*(q.lam+2))
def k22W (q:Data):ℝ:=(q.gamma*q.lam*q.P^2*q.rho+q.lam+2)/(2*q.gamma*(q.lam+2))

def gAreaW (q:Data):ℝ:=
  q.lam*q.d*(2*q.F-(q.lam*q.d+2*q.gamma*q.F*q.P^2)*q.rho)/(2*T q)

def gNormalW (q:Data):ℝ:=
  -qforce q*(2*q.F+E q*q.rho)*q.d*q.lam/T q

def d11W (q:Data):ℝ:=-(q.lam*q.d+2*q.gamma*q.F*q.P^2)/2
def d12W (q:Data):ℝ:=-q.F*q.gamma*q.P-k11W q*Bhat q
def d21W (q:Data):ℝ:=-q.P*gAreaW q
def d22W (q:Data):ℝ:=-q.F*q.P*hV q/2+q.F*q.gamma*q.P^2*q.rho-k12W q*Bhat q*q.rho

def cDotW (q:Data):ℝ:=
  -2*q.gamma*q.lam*((q.F*dDot q*q.P*q.F+q.d*pDotW q*q.F+q.d*q.P*q.F*FDot q)*q.L-
    q.d*q.P*q.F^2*LDot q)/q.L^2

def extraLoadDotW (q:Data):ℝ:=
  4*q.gamma^2*((q.F*dDot q*q.F*q.P+q.d*q.F*FDot q*q.P+
    q.d*q.F*pDotW q)*(q.Q-3*q.P)+q.d*q.F*q.P*(q.F*QDot q-3*pDotW q))

def extraDotW (q:Data):ℝ:=
  (extraLoadDotW q*T q-extraBload q*tDotW q)/(T q)^2

theorem pDotW_exact (q:Data) (f:q.F≠0):pDotW q=q.F*PDot q:=by
  unfold pDotW PDot
  field_simp [f] <;> ring

theorem tDotW_exact (q:Data) (f:q.F≠0):tDotW q=q.F*TDot q:=by
  unfold tDotW TDot
  rw [pDotW_exact q f]
  ring

theorem kDotW_exact (q:Data) (f:q.F≠0):kDotW q=q.F*KformDot q:=by
  unfold kDotW KformDot
  rw [tDotW_exact q f]
  ring

theorem dLoadDotW_exact (q:Data) (f:q.F≠0):dLoadDotW q=q.F*DloadDot q:=by
  unfold dLoadDotW DloadDot
  rw [pDotW_exact q f]
  ring

theorem dDotW_exact (q:Data) (f:q.F≠0):dDotW q=q.F*DhatDot q:=by
  unfold dDotW DhatDot
  rw [dLoadDotW_exact q f,tDotW_exact q f]
  ring

theorem hcW_exact (q:Data) (f:q.F≠0) (tn:T q≠0):hcW q=q.F*hC q:=by
  unfold hcW hC
  field_simp [f,tn] <;> ring

theorem hU_exact (q:Data) (f:q.F≠0) (tn:T q≠0):hU q=q.F*Hunit q:=by
  unfold hU Hunit
  rw [hcW_exact q f tn]
  ring

theorem areaW_exact (q:Data) (f:q.F≠0) (tn:T q≠0):areaW q=q.F*areaVel q:=by
  unfold areaW areaVel
  rw [hU_exact q f tn]
  field_simp [f] <;> ring

theorem normalW_exact (q:Data) (f:q.F≠0) (tn:T q≠0):normalW q=q.F*normalVel q:=by
  unfold normalW normalVel
  rw [hU_exact q f tn]
  ring

theorem kineticW_exact (q:Data) (f:q.F≠0) (d:q.d≠0) (g:q.gamma≠0)
    (l:q.lam≠0) (l2:q.lam+2≠0):
    k11W q=q.F*K11 q ∧ k12W q=q.F*K12 q ∧ k22W q=q.F*K22 q:=by
  unfold k11W k12W k22W K11 K12 K22
  refine ⟨?_,?_,?_⟩ <;> field_simp [f,d,g,l,l2] <;> ring

theorem gravW_exact (q:Data) (f:q.F≠0) (tn:T q≠0):
    gAreaW q=q.F*gravArea q ∧ gNormalW q=q.F*gravNormal q:=by
  unfold gAreaW gNormalW gravArea gravNormal
  refine ⟨?_,?_⟩ <;> field_simp [f,tn] <;> ring

theorem driftW_exact (q:Data) (f:q.F≠0) (d:q.d≠0) (g:q.gamma≠0)
    (l:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    d11W q=q.F*drift11 q ∧ d12W q=q.F*drift12 q ∧
      d21W q=q.F*drift21 q ∧ d22W q=q.F*drift22 q:=by
  obtain ⟨k1,k2,k3⟩:=kineticW_exact q f d g l l2
  obtain ⟨a,n⟩:=gravW_exact q f tn
  unfold d11W d12W d21W d22W drift11 drift12 drift21 drift22
  rw [k1,k2,a]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [f] <;> ring

theorem cDotW_exact (q:Data) (f:q.F≠0):cDotW q=q.F*cHatDot q:=by
  unfold cDotW cHatDot
  rw [pDotW_exact q f]
  ring

theorem extraLoadDotW_exact (q:Data) (f:q.F≠0):
    extraLoadDotW q=q.F*extraBloadDot q:=by
  unfold extraLoadDotW extraBloadDot
  rw [pDotW_exact q f]
  ring

theorem extraDotW_exact (q:Data) (f:q.F≠0):extraDotW q=q.F*extraBhatDot q:=by
  unfold extraDotW extraBhatDot
  rw [extraLoadDotW_exact q f,tDotW_exact q f]
  ring

def gravV (q:Data):ℝ:=
  q.d^2*q.lam*(q.lam+2)/T q*gAreaW q+
    2*q.d*q.gamma*q.lam*q.P/T q*gNormalW q+q.F*(aHatDot q-aHat q)+
    2*q.rho*aHat q*d11W q+2*cHat q*d21W q-
      (q.rho*k11W q*(aHat q)^2+2*q.rho*k12W q*aHat q*cHat q+k22W q*(cHat q)^2)

def mixedV (q:Data):ℝ:=
  Kform q*gNormalW q-Dhat q*gAreaW q+cDotW q+q.F*cHat q+
    q.rho*aHat q*d12W q+cHat q*d22W q+q.rho*d11W q*cHat q+
    d21W q*correctedBhat q-
      (q.rho*k11W q*aHat q*cHat q+
        q.rho*k12W q*(aHat q*correctedBhat q+(cHat q)^2)+k22W q*cHat q*correctedBhat q)

def scalarV (q:Data):ℝ:=
  kDotW q*Punit q+Kform q*normalW q-(dDotW q+2*q.F*Dhat q)*Cunit q-Dhat q*areaW q+
    q.F*bHatDot q+extraDotW q+3*q.F*correctedBhat q+
    2*(q.rho*cHat q*d12W q+correctedBhat q*d22W q)-
      (q.rho*k11W q*(cHat q)^2+2*q.rho*k12W q*cHat q*correctedBhat q+
        k22W q*(correctedBhat q)^2)

theorem weighted_potential_exact (q:Data) (f:q.F≠0) (d:q.d≠0) (g:q.gamma≠0)
    (l:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0):
    gravV q=q.F*deformedV11normalized q ∧ mixedV q=q.F*correctedV12 q ∧
      scalarV q=q.F*correctedV22scaled q:=by
  obtain ⟨k1,k2,k3⟩:=kineticW_exact q f d g l l2
  obtain ⟨A,N⟩:=gravW_exact q f tn
  obtain ⟨d1,d2,d3,d4⟩:=driftW_exact q f d g l l2 tn
  unfold gravV mixedV scalarV
  rw [k1,k2,k3,A,N,d1,d2,d3,d4,cDotW_exact q f,kDotW_exact q f,dDotW_exact q f,
    areaW_exact q f tn,normalW_exact q f tn,extraDotW_exact q f]
  unfold deformedV11normalized baseV11normalized correctedV12 deformedV12 baseV12
    correctedV22scaled deformedV22scaled baseV22scaled correctedBhat
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms weighted_potential_exact
end Tip
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
