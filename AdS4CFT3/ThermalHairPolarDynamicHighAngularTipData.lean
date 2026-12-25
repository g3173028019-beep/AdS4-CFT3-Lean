import AdS4CFT3.ThermalHairPolarDynamicHighAngularPotential

/-!
# Horizon-regular large-angular chart

Use the finite physical force quotient h=qforce/F as a
coordinate instead of the raw scalar normal Q. The regular
Einstein–KG jet is then Pdot=−h+γP³ρ. This substitution
exhibits the exact speed factors in all columns of the
large-angle matrix. No use is made of a planar approximation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip

structure TipBackground where
  d:ℝ
  F:ℝ
  e:ℝ
  P:ℝ
  h:ℝ
  rho:ℝ
  g:ℝ
  mass:ℝ

def background (A:TipBackground):Background:=
  ⟨A.d,A.F,A.e,A.P,(A.P*(2*A.F+A.e*A.rho)-A.F*A.h)/A.d,A.rho,A.g,A.mass⟩

def forceRatio (B:Background):ℝ:=qforce (data B 0)/B.F

def fromBackground (B:Background):TipBackground:=
  ⟨B.d,B.F,B.e,B.P,forceRatio B,B.rho,B.g,B.mass⟩

theorem background_fromBackground (B:Background) (dn:B.d≠0) (fn:B.F≠0):
    background (fromBackground B)=B:=by
  cases B with
  | mk d F e P Q rho g mass =>
    have E0:E (data ⟨d,F,e,P,Q,rho,g,mass⟩ 0)=e:=excess_exact _ _
    unfold background fromBackground forceRatio qforce
    rw [E0]
    dsimp [data] at *
    congr 1
    field_simp [dn,fn] <;> ring

theorem qforce_tip_factor (A:TipBackground) (dn:A.d≠0):
    qforce (data (background A) 0)=A.F*A.h:=by
  unfold qforce
  rw [excess_exact]
  dsimp [data,background]
  field_simp [dn] <;> ring

def B1 (A:TipBackground) (n:ℝ):ℝ:=
  2*A.g*A.d*(2*A.P+A.h)/totalBar (background A) n
def D1 (A:TipBackground) (n:ℝ):ℝ:=
  -2*A.g*(ellBar (background A) n*(2*A.P+A.h)-A.d*(1+2*n)*A.P)/totalBar (background A) n
def Area1 (A:TipBackground) (n:ℝ):ℝ:=
  -kForm (background A) n*B1 A n/detBar (background A) n
def Normal2 (A:TipBackground) (n:ℝ):ℝ:=
  -D1 A n*B1 A n/detBar (background A) n

theorem tip_form_factors (A:TipBackground) (n:ℝ) (dn:A.d≠0) (tn:totalBar (background A) n≠0):
    bForm (background A) n=A.F*B1 A n ∧ dForm (background A) n=A.F*D1 A n:=by
  unfold bForm dForm B1 D1
  dsimp only [background]
  refine ⟨?_,?_⟩ <;> field_simp [dn,tn] <;> ring

theorem tip_column_factors (A:TipBackground) (n:ℝ) (dn:A.d≠0)
    (tn:totalBar (background A) n≠0):
    areaBar (background A) n=A.F*Area1 A n ∧
      normalBar (background A) n=A.F^2*Normal2 A n:=by
  obtain ⟨b,d⟩:=tip_form_factors A n dn tn
  unfold areaBar normalBar Area1 Normal2
  rw [b,d]
  constructor <;> ring

def HC1 (A:TipBackground) (n:ℝ):ℝ:=
  -(2*A.F*(ellBar (background A) n-A.d*(1+2*n))+
    ellBar (background A) n*A.e*A.rho)/totalBar (background A) n
def HV0 (A:TipBackground) (n:ℝ):ℝ:=
  2*A.g*(A.P*(2*A.F-A.e*A.rho)+2*A.F*A.h)/totalBar (background A) n
def field0 (A:TipBackground) (n:ℝ):ℝ:=
  1+n*A.P*A.F*Area1 A n
def lapse0 (A:TipBackground) (n:ℝ):ℝ:=
  HC1 A n*Area1 A n+HV0 A n*field0 A n+
    n*hpBar (background A) n*A.F^2*Normal2 A n

theorem tip_lapse_factors (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (tn:totalBar (background A) n≠0):
    A.F*hcBar (background A) n=HC1 A n ∧ hvBar (background A) n=HV0 A n:=by
  unfold hcBar HC1 hvBar HV0
  dsimp only [background]
  refine ⟨?_,?_⟩ <;> field_simp [fn,dn,tn] <;> ring

theorem tip_field_lapse_exact (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (tn:totalBar (background A) n≠0):
    field (background A) n=field0 A n ∧ lapseBar (background A) n=lapse0 A n:=by
  obtain ⟨ar,no⟩:=tip_column_factors A n dn tn
  obtain ⟨hc,hv⟩:=tip_lapse_factors A n dn fn tn
  have hc':hcBar (background A) n=HC1 A n/A.F:=(eq_div_iff fn).mpr (by rw [mul_comm];exact hc)
  have v:field (background A) n=field0 A n:=by unfold field field0;rw [ar];dsimp [background];ring
  refine ⟨v,?_⟩
  unfold lapseBar lapse0
  rw [ar,no,hc',hv,v]
  field_simp [fn] <;> ring

def areaVelocity0 (A:TipBackground) (n:ℝ):ℝ:=
  n*lapse0 A n/2+A.rho*((ellBar (background A) n/2-n*A.g*A.P^2*A.F)*Area1 A n-A.g*A.P)
def normalVelocity0 (A:TipBackground) (n:ℝ):ℝ:=
  (A.d*(A.rho+n*A.mass)+4*n*A.g*A.P^2*A.F*A.rho)*field0 A n-
    n^2*A.F*A.h*lapse0 A n

theorem tip_velocity_exact (A:TipBackground) (n:ℝ) (dn:A.d≠0) (fn:A.F≠0)
    (tn:totalBar (background A) n≠0):
    areaVelocity (background A) n=areaVelocity0 A n ∧
      normalVelocityBar (background A) n=normalVelocity0 A n:=by
  obtain ⟨a,b⟩:=tip_column_factors A n dn tn
  obtain ⟨v,h⟩:=tip_field_lapse_exact A n dn fn tn
  unfold areaVelocity normalVelocityBar areaVelocity0 normalVelocity0
  rw [a,v,h,qforce_tip_factor A dn]
  dsimp only [background]
  refine ⟨?_,?_⟩ <;> field_simp [fn] <;> ring

def pDotTip (A:TipBackground):ℝ:=-A.h+A.g*A.P^3*A.rho

theorem tip_gradient_jet_exact (A:TipBackground) (dn:A.d≠0) (fn:A.F≠0):
    pDot0 (background A)=pDotTip A:=by
  unfold pDot0 PDot pDotTip
  rw [excess_exact]
  dsimp only [data,background]
  field_simp [dn,fn] <;> ring

#print axioms tip_form_factors
#print axioms tip_velocity_exact
#print axioms tip_gradient_jet_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
