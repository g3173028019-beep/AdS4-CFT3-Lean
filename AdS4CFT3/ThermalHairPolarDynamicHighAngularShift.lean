import AdS4CFT3.ThermalHairPolarDynamicHighAngularFrame

/-!
# Large-harmonic exact finite-hair Robin shift

The physical shift has one linearly growing entry aHat.
The off-diagonal shift and running BF scalar shift have
regular inverse-harmonic limits. The radial derivative
of the cutoff is retained here independently of its value.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

def aBar (B:Background) (n:ℝ):ℝ:=
  -B.d^3*(1+2*n)/(ellBar B n)^2
def aDotBar (B:Background) (n:ℝ):ℝ:=
  -(1+2*n)*(3*B.d^2*dDot0 B*ellBar B n-2*B.d^3*ellDotBar B n)/(ellBar B n)^3
def c0 (B:Background) (n:ℝ):ℝ:=-2*B.d*B.g*B.P*B.F/ellBar B n
def cDot (B:Background) (n:ℝ):ℝ:=
  -2*B.g*((dDot0 B*B.P*B.F+B.d*pDot0 B*B.F+B.d*B.P*fDot0 B)*ellBar B n-
    B.d*B.P*B.F*ellDotBar B n)/(ellBar B n)^2
def b0 (B:Background) (n theta:ℝ):ℝ:=
  3*B.g*B.F+n*extraBload (data B 0)/totalBar B n-2*B.g*B.F*theta
def bDot (B:Background) (n theta tau:ℝ):ℝ:=
  3*B.g*fDot0 B+n*(extraBloadDot (data B 0)*totalBar B n-
    extraBload (data B 0)*totalDotBar B n)/(totalBar B n)^2-
    2*B.g*fDot0 B*theta-2*B.g*B.F*tau

theorem ac_shift_rescaling (B:Background) (n:ℝ) (nn:n≠0) (en:ellBar B n≠0):
    n*aHat (data B n)=aBar B n ∧ n*aHatDot (data B n)=aDotBar B n ∧
      cHat (data B n)=c0 B n ∧ cHatDot (data B n)=cDot B n:=by
  obtain ⟨d,f,p,b,r⟩:=radial_basic_independent B n
  have el:LDot (data B n)=ellDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact (radial_ell_rescaling B n nn).1)
  unfold aHat aHatDot cHat cHatDot aBar aDotBar c0 cDot
  rw [ell_exact B n nn,el,d,f,p]
  dsimp [data]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [nn,en] <;> ring

theorem extra_load_independent (B:Background) (n:ℝ):
    extraBload (data B n)=extraBload (data B 0) ∧
      extraBloadDot (data B n)=extraBloadDot (data B 0):=by
  obtain ⟨d,f,p,b,r⟩:=radial_basic_independent B n
  unfold extraBload extraBloadDot
  rw [d,f,p,b]
  exact ⟨rfl,rfl⟩

theorem b_shift_rescaling (B:Background) (n theta tau:ℝ) (nn:n≠0) (tn:totalBar B n≠0):
    correctedBhat (data B n)+robinBhat (data B n) theta=b0 B n theta ∧
      correctedBhatDot (data B n)+robinBhatJet (data B n) theta tau=bDot B n theta tau:=by
  obtain ⟨h,j⟩:=extra_load_independent B n
  have et:TDot (data B n)=totalDotBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact radial_total_rescaling B n nn)
  unfold correctedBhat robinBhat correctedBhatDot robinBhatJet bHat bHatDot extraBhat extraBhatDot b0 bDot
  rw [h,j,total_exact B n nn,et,(radial_basic_independent B n).2.1]
  dsimp [data]
  refine ⟨?_,?_⟩ <;> field_simp [nn,tn] <;> ring

/-- The unexpanded physical scalar shift is convenient for rescaling:
it uses the full shifted coefficient, rather than a perturbative
power series in finite hair or theta. -/
theorem mixed_shift_full (q:Data) (theta:ℝ):
    robinV12 q theta=
      baseV12 q+cHatDot q+cHat q+q.rho*aHat q*drift12 q+cHat q*drift22 q+
      q.rho*drift11 q*cHat q+drift21 q*(correctedBhat q+robinBhat q theta)-
      (q.rho*K11 q*aHat q*cHat q+
        q.rho*K12 q*(aHat q*(correctedBhat q+robinBhat q theta)+(cHat q)^2)+
        K22 q*cHat q*(correctedBhat q+robinBhat q theta)):=by
  unfold robinV12 correctedV12 deformedV12 correctedBhat
  ring

theorem scalar_shift_full (q:Data) (theta tau:ℝ):
    robinV22scaleJet q theta tau=
      baseV22scaled q+correctedBhatDot q+robinBhatJet q theta tau+
      3*(correctedBhat q+robinBhat q theta)+
      2*(q.rho*cHat q*drift12 q+(correctedBhat q+robinBhat q theta)*drift22 q)-
      (q.rho*K11 q*(cHat q)^2+
        2*q.rho*K12 q*(correctedBhat q+robinBhat q theta)*cHat q+
        K22 q*(correctedBhat q+robinBhat q theta)^2):=by
  unfold robinV22scaleJet robinV22scaled correctedV22scaled deformedV22scaled correctedBhatDot correctedBhat
  ring

#print axioms ac_shift_rescaling
#print axioms b_shift_rescaling
#print axioms scalar_shift_full
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
