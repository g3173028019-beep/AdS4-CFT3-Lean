import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipData

/-!
# Horizon-regular drift and shift jets in the inverse-angular chart

The coefficients K11, K12, K22 and two gravitation drifts
contain a factor 1/F. The nonlinear scalar shift, the
off-diagonal shift and the original mixed fluxes all
contain compensating factors F. The following exact
rescaling removes every such factor before taking the
horizon limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip

def K11F (A:TipBackground) (n:ℝ):ℝ:=(ellBar (background A) n)^2/(2*A.d^2*(1+2*n))
def K12F (A:TipBackground) (n:ℝ):ℝ:=-A.P*ellBar (background A) n/(2*A.d*(1+2*n))
def K22F (A:TipBackground) (n:ℝ):ℝ:=(A.g*A.P^2*A.rho+1+2*n)/(2*A.g*(1+2*n))
def gravAreaF (A:TipBackground) (n:ℝ):ℝ:=
  A.d*(2*n*A.F-(A.d+n*H (background A))*A.rho)/(2*totalBar (background A) n)
def gravNormalTip (A:TipBackground) (n:ℝ):ℝ:=
  -A.h*(2*A.F+A.e*A.rho)*A.d/totalBar (background A) n
def dr11F (A:TipBackground) (n:ℝ):ℝ:=-(A.d+n*H (background A))/2
def dr12Tip (A:TipBackground) (n:ℝ):ℝ:=-A.g*A.P-K11F A n*B1 A n
def dr21F (A:TipBackground) (n:ℝ):ℝ:=-A.P*gravAreaF A n
def dr22Tip (A:TipBackground) (n:ℝ):ℝ:=
  -n*A.P*HV0 A n/2+A.g*A.P^2*A.rho-K12F A n*B1 A n*A.rho

theorem tip_inverse_kinetic (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (gn:A.g≠0) (np:1+2*n≠0):
    k11 (background A) n=K11F A n/A.F ∧ k12 (background A) n=K12F A n/A.F ∧
      k22 (background A) n=K22F A n/A.F:=by
  unfold k11 k12 k22 K11F K12F K22F
  dsimp only [background]
  refine ⟨?_,?_,?_⟩ <;> field_simp [dn,fn,gn,np] <;> ring

theorem tip_grav_column_regular (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (tn:totalBar (background A) n≠0):
    gravAreaBar (background A) n=gravAreaF A n/A.F ∧
      gravNormal0 (background A) n=gravNormalTip A n:=by
  unfold gravAreaBar gravNormal0 gravAreaF gravNormalTip
  rw [qforce_tip_factor A dn]
  dsimp only [background]
  refine ⟨?_,?_⟩ <;> field_simp [fn,tn] <;> ring

theorem tip_drifts_regular (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (gn:A.g≠0) (np:1+2*n≠0) (tn:totalBar (background A) n≠0):
    dr11Bar (background A) n=dr11F A n/A.F ∧
      dr12 (background A) n=dr12Tip A n ∧
      dr21Bar (background A) n=dr21F A n/A.F ∧
      dr22 (background A) n=dr22Tip A n:=by
  obtain ⟨a,b,c⟩:=tip_inverse_kinetic A n dn fn gn np
  obtain ⟨G,N⟩:=tip_grav_column_regular A n dn fn tn
  obtain ⟨B0,D0⟩:=tip_form_factors A n dn tn
  obtain ⟨_,hv⟩:=tip_lapse_factors A n dn fn tn
  unfold dr11Bar dr12 dr21Bar dr22 dr11F dr12Tip dr21F dr22Tip
  rw [a,b,G,B0,hv]
  dsimp only [background]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [fn] <;> ring

def totalDotTip (A:TipBackground) (n:ℝ):ℝ:=
  ellDotBar (background A) n+2*n*A.g*(fDot0 (background A)*A.P^2+2*A.F*A.P*pDotTip A)
def dLoadDotTip (A:TipBackground) (n:ℝ):ℝ:=
  let B:=background A
  pDotTip A*ellBar B n*(4*A.F+A.e*A.rho)+A.P*ellDotBar B n*(4*A.F+A.e*A.rho)+
  A.P*ellBar B n*(4*fDot0 B+eDot0 B*A.rho+A.e*rhoDot0 B)-
  (1+2*n)*(dDot0 B*A.P*A.F+A.d*pDotTip A*A.F+A.d*A.P*fDot0 B)-
  (qDot0 B*A.d*ellBar B n+B.Q*dDot0 B*ellBar B n+B.Q*A.d*ellDotBar B n)

def kDotTip (A:TipBackground) (n:ℝ):ℝ:=
  2*A.g*(ellDotBar (background A) n*totalBar (background A) n-
    ellBar (background A) n*totalDotTip A n)/(totalBar (background A) n)^2
def dFormDotTip (A:TipBackground) (n:ℝ):ℝ:=
  -2*A.g*(dLoadDotTip A n*totalBar (background A) n-
    dLoadBar (background A) n*totalDotTip A n)/(totalBar (background A) n)^2

theorem tip_form_jet_exact (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0):
    totalDotBar (background A) n=totalDotTip A n ∧
      dLoadDotBar (background A) n=dLoadDotTip A n ∧
      kDot (background A) n=kDotTip A n ∧
      dFormDot (background A) n=dFormDotTip A n:=by
  have p:=tip_gradient_jet_exact A dn fn
  have t:totalDotBar (background A) n=totalDotTip A n:=by
    unfold totalDotBar totalDotTip;rw [p];rfl
  have d:dLoadDotBar (background A) n=dLoadDotTip A n:=by
    unfold dLoadDotBar dLoadDotTip;rw [p];rfl
  exact ⟨t,d,by unfold kDot kDotTip;rw [t];rfl,by unfold dFormDot dFormDotTip;rw [t,d];rfl⟩

def c1 (A:TipBackground) (n:ℝ):ℝ:=-2*A.d*A.g*A.P/ellBar (background A) n
def b1 (A:TipBackground) (n theta:ℝ):ℝ:=
  3*A.g+n*(4*A.g^2*A.d*A.P*((background A).Q-3*A.P))/totalBar (background A) n-2*A.g*theta

def cDotTip (A:TipBackground) (n:ℝ):ℝ:=
  let B:=background A;
  -2*A.g*((dDot0 B*A.P*A.F+A.d*pDotTip A*A.F+A.d*A.P*fDot0 B)*ellBar B n-
      A.d*A.P*A.F*ellDotBar B n)/(ellBar B n)^2
def extraLoadDotTip (A:TipBackground):ℝ:=
  let B:=background A
  4*A.g^2*((dDot0 B*A.F*A.P+A.d*fDot0 B*A.P+A.d*A.F*pDotTip A)*(B.Q-3*A.P)+
    A.d*A.F*A.P*(qDot0 B-3*pDotTip A))
def bDotTip (A:TipBackground) (n theta tau:ℝ):ℝ:=
  let B:=background A
  3*A.g*fDot0 B+n*(extraLoadDotTip A*totalBar B n-
    extraBload (data B 0)*totalDotTip A n)/(totalBar B n)^2-
    2*A.g*fDot0 B*theta-2*A.g*A.F*tau

theorem tip_shift_coefficients_exact (A:TipBackground) (n theta:ℝ):
    c0 (background A) n=A.F*c1 A n ∧ b0 (background A) n theta=A.F*b1 A n theta:=by
  unfold c0 c1 b0 b1 extraBload
  dsimp only [data,background]
  constructor <;> ring

theorem tip_shift_jet_exact (A:TipBackground) (n theta tau:ℝ) (dn:A.d≠0) (fn:A.F≠0):
    cDot (background A) n=cDotTip A n ∧ bDot (background A) n theta tau=bDotTip A n theta tau:=by
  have p:=tip_gradient_jet_exact A dn fn
  have t:totalDotBar (background A) n=totalDotTip A n:=(tip_form_jet_exact A n dn fn).1
  have e:extraBloadDot (data (background A) 0)=extraLoadDotTip A:=by
    unfold extraBloadDot extraLoadDotTip
    change 4*A.g^2*((dDot0 (background A)*A.F*A.P+A.d*fDot0 (background A)*A.P+
      A.d*A.F*pDot0 (background A))*((background A).Q-3*A.P)+
      A.d*A.F*A.P*(qDot0 (background A)-3*pDot0 (background A)))=_
    rw [p]
  exact ⟨by unfold cDot cDotTip;rw [p];rfl,by unfold bDot bDotTip;rw [e,t];rfl⟩

#print axioms tip_drifts_regular
#print axioms tip_form_jet_exact
#print axioms tip_shift_jet_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
