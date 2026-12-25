import AdS4CFT3.ThermalHairPolarDynamicHighAngularData

/-!
# Regular inverse-harmonic canonical frame and radial jet

These coefficients retain the actual mass and backreacted
background. Both radial and angular normalizations are exact
for every positive harmonic and extend rationally to n=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

def H (B:Background):ℝ:=2*B.g*B.F*B.P^2
def k11 (B:Background) (n:ℝ):ℝ:=ellBar B n^2/(2*B.d^2*B.F*(1+2*n))
def k12 (B:Background) (n:ℝ):ℝ:=-B.P*ellBar B n/(2*B.d*B.F*(1+2*n))
def k22 (B:Background) (n:ℝ):ℝ:=(B.g*B.P^2*B.rho+1+2*n)/(2*B.g*B.F*(1+2*n))
def gravAreaBar (B:Background) (n:ℝ):ℝ:=
  B.d*(2*n*B.F-(B.d+n*H B)*B.rho)/(2*B.F*totalBar B n)
def gravNormal0 (B:Background) (n:ℝ):ℝ:=
  -qforce (data B 0)*(2*B.F+B.e*B.rho)*B.d/(B.F*totalBar B n)
def dr11Bar (B:Background) (n:ℝ):ℝ:=-(B.d+n*H B)/(2*B.F)
def dr12 (B:Background) (n:ℝ):ℝ:=-B.g*B.P-k11 B n*bForm B n
def dr21Bar (B:Background) (n:ℝ):ℝ:=-B.P*gravAreaBar B n
def dr22 (B:Background) (n:ℝ):ℝ:=
  -n*B.P*hvBar B n/2+B.g*B.P^2*B.rho-k12 B n*bForm B n*B.rho

theorem kinetic_rescaling (B:Background) (n:ℝ) (nn:n≠0) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0):
    K11 (data B n)=k11 B n ∧ K12 (data B n)=k12 B n ∧
      K22 (data B n)=k22 B n:=by
  unfold K11 K12 K22 k11 k12 k22
  rw [ell_exact B n nn]
  dsimp [data]
  refine ⟨?_,?_,?_⟩ <;> field_simp [nn,dn,fn,gn,np] <;> ring

theorem grav_column_rescaling (B:Background) (n:ℝ) (nn:n≠0)
    (fn:B.F≠0) (tn:totalBar B n≠0):
    n*gravArea (data B n)=gravAreaBar B n ∧
      gravNormal (data B n)=gravNormal0 B n:=by
  unfold gravArea gravNormal gravAreaBar gravNormal0 H
  rw [total_exact B n nn,excess_exact,qforce_independent B n]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn,fn,tn] <;> ring

theorem drift_rescaling (B:Background) (n:ℝ) (nn:n≠0) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0) (tn:totalBar B n≠0):
    n*drift11 (data B n)=dr11Bar B n ∧
      drift12 (data B n)=dr12 B n ∧ n*drift21 (data B n)=dr21Bar B n ∧
      drift22 (data B n)=dr22 B n:=by
  obtain ⟨a,b,c⟩:=kinetic_rescaling B n nn dn fn gn np
  obtain ⟨A,N⟩:=grav_column_rescaling B n nn fn tn
  obtain ⟨bb,_,_,_⟩:=primitive_forms B n nn tn
  obtain ⟨_,hv,_⟩:=lapse_rescaling B n nn fn tn
  have A':gravArea (data B n)=gravAreaBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact A)
  unfold drift11 drift12 drift21 drift22 dr11Bar dr12 dr21Bar dr22 H
  rw [a,b,bb,A',hv]
  dsimp [data]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nn,fn] <;> ring

def dLoadBar (B:Background) (n:ℝ):ℝ:=
  B.P*ellBar B n*(4*B.F+B.e*B.rho)-B.d*(1+2*n)*B.P*B.F-B.Q*B.d*ellBar B n
def dLoadDotBar (B:Background) (n:ℝ):ℝ:=
  pDot0 B*ellBar B n*(4*B.F+B.e*B.rho)+B.P*ellDotBar B n*(4*B.F+B.e*B.rho)+
  B.P*ellBar B n*(4*fDot0 B+eDot0 B*B.rho+B.e*rhoDot0 B)-
  (1+2*n)*(dDot0 B*B.P*B.F+B.d*pDot0 B*B.F+B.d*B.P*fDot0 B)-
  (qDot0 B*B.d*ellBar B n+B.Q*dDot0 B*ellBar B n+B.Q*B.d*ellDotBar B n)

def kDot (B:Background) (n:ℝ):ℝ:=
  2*B.g*(ellDotBar B n*totalBar B n-ellBar B n*totalDotBar B n)/(totalBar B n)^2
def dFormDot (B:Background) (n:ℝ):ℝ:=
  -2*B.g*(dLoadDotBar B n*totalBar B n-dLoadBar B n*totalDotBar B n)/(totalBar B n)^2

theorem dload_rescaling (B:Background) (n:ℝ) (nn:n≠0):
    n*Dload (data B n)=dLoadBar B n ∧ n*DloadDot (data B n)=dLoadDotBar B n:=by
  obtain ⟨d,f,p,b,r⟩:=radial_basic_independent B n
  obtain ⟨E0,E1⟩:=radial_ell_rescaling B n nn
  have el:LDot (data B n)=ellDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact E0)
  unfold Dload DloadDot dLoadBar dLoadDotBar
  rw [E1,ell_exact B n nn,excess_exact,el,d,f,p,b,r]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn] <;> ring

theorem form_jet_rescaling (B:Background) (n:ℝ) (nn:n≠0) (tn:totalBar B n≠0):
    KformDot (data B n)=kDot B n ∧ DhatDot (data B n)=dFormDot B n:=by
  obtain ⟨a,b⟩:=dload_rescaling B n nn
  have dl:Dload (data B n)=dLoadBar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact a)
  have dd:DloadDot (data B n)=dLoadDotBar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact b)
  have el:LDot (data B n)=ellDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact (radial_ell_rescaling B n nn).1)
  have et:TDot (data B n)=totalDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact radial_total_rescaling B n nn)
  unfold KformDot DhatDot kDot dFormDot
  rw [el,et,ell_exact B n nn,total_exact B n nn,dl,dd]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn,tn] <;> ring

#print axioms drift_rescaling
#print axioms form_jet_rescaling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
