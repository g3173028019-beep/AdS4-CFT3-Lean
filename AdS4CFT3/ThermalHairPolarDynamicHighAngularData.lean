import AdS4CFT3.ThermalHairPolarDynamicRobinReference

/-!
# Inverse angular compactification of the physical coupled master chart

For large positive compact hyperbolic harmonics lambda, set
n=lambda^-1 while retaining the actual background excess
E=rZ−2s independently of lambda. The scaled Darboux frame
Lbar=d+nE and Tbar=d+n(E+2γFP²) remain nondegenerate at n=0.
All primitive frames and their physical radial jets below
are exactly equivalent to the original coefficients when n>0.
This is the starting point for the high-harmonic angular
coercivity analysis, not a planar-momentum replacement.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

structure Background where
  d : ℝ
  F : ℝ
  e : ℝ
  P : ℝ
  Q : ℝ
  rho : ℝ
  g : ℝ
  mass : ℝ

def data (B:Background) (n:ℝ):Data:=
  ⟨B.d,B.F,B.d*n⁻¹+B.e,B.P,B.Q,B.rho,B.g,n⁻¹,B.mass⟩

def ellBar (B:Background) (n:ℝ):ℝ:=B.d+n*B.e
def totalBar (B:Background) (n:ℝ):ℝ:=ellBar B n+2*n*B.g*B.F*B.P^2

theorem excess_exact (B:Background) (n:ℝ):E (data B n)=B.e:=by
  unfold E data;ring

theorem ell_exact (B:Background) (n:ℝ) (nn:n≠0):(data B n).L=ellBar B n/n:=by
  unfold data ellBar;field_simp [nn] <;> ring

theorem total_exact (B:Background) (n:ℝ) (nn:n≠0):T (data B n)=totalBar B n/n:=by
  unfold T
  rw [ell_exact B n nn]
  dsimp [data,totalBar]
  field_simp [nn] <;> ring

def bForm (B:Background) (n:ℝ):ℝ:=
  2*B.g*B.d*(B.P*(4*B.F+B.e*B.rho)-B.d*B.Q)/totalBar B n
def dForm (B:Background) (n:ℝ):ℝ:=
  -2*B.g*(B.P*ellBar B n*(4*B.F+B.e*B.rho)-
    B.d*(1+2*n)*B.P*B.F-B.Q*B.d*ellBar B n)/totalBar B n
def kForm (B:Background) (n:ℝ):ℝ:=2*B.g*ellBar B n/totalBar B n
def detBar (B:Background) (n:ℝ):ℝ:=2*B.d^2*B.g*(1+2*n)/totalBar B n

def areaBar (B:Background) (n:ℝ):ℝ:=-kForm B n*bForm B n/detBar B n
def normalBar (B:Background) (n:ℝ):ℝ:=-dForm B n*bForm B n/detBar B n

def hcBar (B:Background) (n:ℝ):ℝ:=
  -(2*B.F*(ellBar B n-B.d*(1+2*n))+ellBar B n*B.e*B.rho)/(B.F*totalBar B n)
def hvBar (B:Background) (n:ℝ):ℝ:=
  2*B.g*(B.P*(6*B.F+B.e*B.rho)-2*B.d*B.Q)/totalBar B n
def hpBar (B:Background) (n:ℝ):ℝ:=4*B.g*B.P/totalBar B n

def field (B:Background) (n:ℝ):ℝ:=1+n*B.P*areaBar B n
def lapseBar (B:Background) (n:ℝ):ℝ:=
  hcBar B n*areaBar B n+hvBar B n*field B n+n*hpBar B n*normalBar B n

def areaVelocity (B:Background) (n:ℝ):ℝ:=
  n*lapseBar B n/2+B.rho*((ellBar B n/(2*B.F)-n*B.g*B.P^2)*areaBar B n-B.g*B.P)
def normalVelocityBar (B:Background) (n:ℝ):ℝ:=
  (B.d*(B.rho+n*B.mass)+4*n*B.g*B.P^2*B.F*B.rho)*field B n-
    n^2*qforce (data B 0)*lapseBar B n

theorem primitive_forms (B:Background) (n:ℝ) (nn:n≠0) (tn:totalBar B n≠0):
    Bhat (data B n)=bForm B n ∧ Dhat (data B n)=dForm B n ∧
    Kform (data B n)=kForm B n ∧ Delta (data B n)=detBar B n/n:=by
  unfold Bhat Dhat Kform Delta bForm dForm kForm detBar
  rw [total_exact B n nn,ell_exact B n nn,excess_exact]
  dsimp [data]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nn,tn] <;> ring

theorem column_rescaling (B:Background) (n:ℝ) (nn:n≠0) (tn:totalBar B n≠0)
    (dn:detBar B n≠0):
    Cunit (data B n)=n*areaBar B n ∧ Punit (data B n)=n*normalBar B n:=by
  obtain ⟨b,d,k,e⟩:=primitive_forms B n nn tn
  unfold Cunit Punit areaBar normalBar
  rw [b,d,k,e]
  refine ⟨?_,?_⟩ <;> field_simp [nn,dn] <;> ring

theorem lapse_rescaling (B:Background) (n:ℝ) (nn:n≠0)
    (fn:B.F≠0) (tn:totalBar B n≠0):
    hC (data B n)=hcBar B n ∧ hV (data B n)=n*hvBar B n ∧
      hP (data B n)=n*hpBar B n:=by
  unfold hC hV hP hcBar hvBar hpBar
  rw [total_exact B n nn,ell_exact B n nn,excess_exact]
  dsimp [data]
  refine ⟨?_,?_,?_⟩ <;> field_simp [nn,fn,tn] <;> ring

theorem qforce_independent (B:Background) (n:ℝ):
    qforce (data B n)=qforce (data B 0):=by
  unfold qforce
  rw [excess_exact,excess_exact]
  rfl

theorem field_lapse_rescaling (B:Background) (n:ℝ) (nn:n≠0)
    (fn:B.F≠0) (tn:totalBar B n≠0) (dn:detBar B n≠0):
    Vunit (data B n)=field B n ∧ Hunit (data B n)=n*lapseBar B n:=by
  obtain ⟨c,p⟩:=column_rescaling B n nn tn dn
  obtain ⟨a,b,e⟩:=lapse_rescaling B n nn fn tn
  have v:Vunit (data B n)=field B n:=by
    unfold Vunit field
    rw [c]
    dsimp [data];ring
  refine ⟨v,?_⟩
  unfold Hunit lapseBar
  rw [a,b,e,c,p,v]
  ring

theorem column_velocity_rescaling (B:Background) (n:ℝ) (nn:n≠0)
    (fn:B.F≠0) (tn:totalBar B n≠0) (dn:detBar B n≠0):
    areaVel (data B n)=areaVelocity B n ∧
    n*normalVel (data B n)=normalVelocityBar B n:=by
  obtain ⟨c,p⟩:=column_rescaling B n nn tn dn
  obtain ⟨v,h⟩:=field_lapse_rescaling B n nn fn tn dn
  unfold areaVel normalVel areaVelocity normalVelocityBar
  rw [c,v,h,ell_exact B n nn,qforce_independent B n]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn,fn] <;> ring

def dDot0 (B:Background):ℝ:=dDot (data B 0)
def fDot0 (B:Background):ℝ:=FDot (data B 0)
def pDot0 (B:Background):ℝ:=PDot (data B 0)
def qDot0 (B:Background):ℝ:=QDot (data B 0)
def rhoDot0 (B:Background):ℝ:=rhoDot (data B 0)
def eDot0 (B:Background):ℝ:= -B.e+2*B.d

def ellDotBar (B:Background) (n:ℝ):ℝ:=n*eDot0 B+dDot0 B
def totalDotBar (B:Background) (n:ℝ):ℝ:=
  ellDotBar B n+2*n*B.g*(fDot0 B*B.P^2+2*B.F*B.P*pDot0 B)

theorem radial_basic_independent (B:Background) (n:ℝ):
    dDot (data B n)=dDot0 B ∧ FDot (data B n)=fDot0 B ∧
      PDot (data B n)=pDot0 B ∧ QDot (data B n)=qDot0 B ∧ rhoDot (data B n)=rhoDot0 B:=by
  unfold dDot0 fDot0 pDot0 qDot0 rhoDot0 FDot PDot
  rw [excess_exact,excess_exact]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem radial_ell_rescaling (B:Background) (n:ℝ) (nn:n≠0):
    n*LDot (data B n)=ellDotBar B n ∧
      LDot (data B n)-dDot (data B n)*(data B n).lam=eDot0 B:=by
  unfold LDot ellDotBar eDot0
  rw [(radial_basic_independent B n).1]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn] <;> ring

theorem radial_total_rescaling (B:Background) (n:ℝ) (nn:n≠0):
    n*TDot (data B n)=totalDotBar B n:=by
  obtain ⟨d,f,p,b,r⟩:=radial_basic_independent B n
  have e:LDot (data B n)=ellDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact (radial_ell_rescaling B n nn).1)
  unfold TDot totalDotBar
  rw [e,f,p]
  dsimp [data]
  field_simp [nn] <;> ring

#print axioms column_velocity_rescaling
#print axioms radial_total_rescaling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
