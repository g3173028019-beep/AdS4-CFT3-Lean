import AdS4CFT3.ThermalHairPolarDynamicHighAngularShift

/-!
# Regular exact normalized high-harmonic potential

The apparently quadratic angular growth of the gravitational
entry cancels between the original base potential, the
geometric drift, and the square of the Darboux S-shift.
The cancellation is exact, retains the finite scalar hair,
and removes the pole at inverse harmonic n=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

def gravCancellation (B:Background) (n:ℝ):ℝ:=
  B.rho*B.d^3*(1+2*n)/(2*B.F)*
    (H B/(ellBar B n)^2+(B.d+n*H B)*H B*(2*ellBar B n+n*H B)/
      ((ellBar B n)^2*(totalBar B n)^2))

def gBar (B:Background) (n:ℝ):ℝ:=
  B.d^3*(1+2*n)/(totalBar B n)^2+
  2*n*B.d*B.g*B.P/totalBar B n*gravNormal0 B n+
  aDotBar B n-aBar B n+2*c0 B n*dr21Bar B n-
  2*B.rho*k12 B n*aBar B n*c0 B n-n*k22 B n*(c0 B n)^2+gravCancellation B n

def mBar (B:Background) (n theta:ℝ):ℝ:=
  n*kForm B n*gravNormal0 B n-dForm B n*gravAreaBar B n+
  n*(cDot B n+c0 B n)+B.rho*aBar B n*dr12 B n+n*c0 B n*dr22 B n+
  B.rho*dr11Bar B n*c0 B n+dr21Bar B n*b0 B n theta-
  (B.rho*k11 B n*aBar B n*c0 B n+
    B.rho*k12 B n*(aBar B n*b0 B n theta+n*(c0 B n)^2)+
    n*k22 B n*c0 B n*b0 B n theta)

def sBar (B:Background) (n theta tau:ℝ):ℝ:=
  n^2*kDot B n*normalBar B n+kForm B n*normalVelocityBar B n-
  n^2*(dFormDot B n+2*dForm B n)*areaBar B n-n*dForm B n*areaVelocity B n+
  n*bDot B n theta tau+3*n*b0 B n theta+
  2*n*(B.rho*c0 B n*dr12 B n+b0 B n theta*dr22 B n)-
  n*(B.rho*k11 B n*(c0 B n)^2+
    2*B.rho*k12 B n*b0 B n theta*c0 B n+k22 B n*(b0 B n theta)^2)

/-- This identity isolates the potentially singular difference
of the two chart denominators. The numerator is divisible by n. -/
theorem two_denominator_cancellation (B:Background) (n:ℝ)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    (B.d+2*n*H B)/(ellBar B n)^2-(B.d+n*H B)/(totalBar B n)^2=
      n*(H B/(ellBar B n)^2+(B.d+n*H B)*H B*(2*ellBar B n+n*H B)/
        ((ellBar B n)^2*(totalBar B n)^2)):=by
  have e:totalBar B n=ellBar B n+n*H B:=by unfold totalBar H;ring
  field_simp [en,tn]
  rw [e]
  ring

theorem grav_pole_cancellation (B:Background) (n:ℝ) (nn:n≠0) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    n*((data B n).d^2*(data B n).lam*((data B n).lam+2)/T (data B n)*
      gravArea (data B n)+2*(data B n).rho*aHat (data B n)*drift11 (data B n)-
      (data B n).rho*K11 (data B n)*(aHat (data B n))^2)=
        B.d^3*(1+2*n)/(totalBar B n)^2+gravCancellation B n:=by
  obtain ⟨ka,_,_⟩:=kinetic_rescaling B n nn dn fn gn np
  obtain ⟨a,_,_,_⟩:=ac_shift_rescaling B n nn en
  obtain ⟨ga,_⟩:=grav_column_rescaling B n nn fn tn
  obtain ⟨dr,_,_,_⟩:=drift_rescaling B n nn dn fn gn np tn
  have a':aHat (data B n)=aBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact a)
  have ga':gravArea (data B n)=gravAreaBar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact ga)
  have dr':drift11 (data B n)=dr11Bar B n/n:=
    (eq_div_iff nn).mpr (by rw [mul_comm];exact dr)
  rw [total_exact B n nn,ka,a',ga',dr']
  dsimp only [data]
  calc
    _=B.d^3*(1+2*n)/(totalBar B n)^2+
       B.rho*B.d^3*(1+2*n)/(2*n*B.F)*
        ((B.d+2*n*H B)/(ellBar B n)^2-(B.d+n*H B)/(totalBar B n)^2):=by
      unfold aBar gravAreaBar dr11Bar k11
      field_simp [nn,dn,fn,np,en,tn] <;> ring
    _=_:=by
      rw [two_denominator_cancellation B n en tn]
      unfold gravCancellation
      field_simp [nn,fn,en,tn] <;> ring

theorem grav_potential_rescaling (B:Background) (n:ℝ) (nn:n≠0) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    n*deformedV11normalized (data B n)=gBar B n:=by
  let q:=data B n
  have GP:=grav_pole_cancellation B n nn dn fn gn np en tn
  obtain ⟨_,k12',k22'⟩:=kinetic_rescaling B n nn dn fn gn np
  obtain ⟨a,ad,c,cd⟩:=ac_shift_rescaling B n nn en
  obtain ⟨_,G⟩:=grav_column_rescaling B n nn fn tn
  obtain ⟨_,_,dr21',_⟩:=drift_rescaling B n nn dn fn gn np tn
  change n*deformedV11normalized q=gBar B n
  unfold deformedV11normalized baseV11normalized gBar
  change n*(q.d^2*q.lam*(q.lam+2)/T q*gravArea q+2*q.d*q.gamma*q.lam*q.P/T q*gravNormal q+
    aHatDot q-aHat q+2*q.rho*aHat q*drift11 q+2*cHat q*drift21 q-
    (q.rho*K11 q*(aHat q)^2+2*q.rho*K12 q*aHat q*cHat q+K22 q*(cHat q)^2))=_
  have t:q.lam/T q=(totalBar B n)⁻¹:=by
    change (data B n).lam/T (data B n)=_
    rw [total_exact B n nn];dsimp [data]
    field_simp [nn,tn]
  calc
    _=n*(q.d^2*q.lam*(q.lam+2)/T q*gravArea q+2*q.rho*aHat q*drift11 q-
      q.rho*K11 q*(aHat q)^2)+
      2*n*q.d*q.gamma*q.P*(q.lam/T q)*gravNormal q+n*aHatDot q-n*aHat q+
      2*cHat q*(n*drift21 q)-2*q.rho*K12 q*(n*aHat q)*cHat q-
      n*K22 q*(cHat q)^2:=by ring
    _=_:=by
      dsimp only [q] at t ⊢
      rw [GP,t,a,ad,c,G,dr21',k12',k22']
      dsimp [data];ring

theorem mixed_potential_rescaling (B:Background) (n theta:ℝ) (nn:n≠0) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0):
    n*robinV12 (data B n) theta=mBar B n theta:=by
  obtain ⟨a,_,c,cd⟩:=ac_shift_rescaling B n nn en
  obtain ⟨b,_⟩:=b_shift_rescaling B n theta 0 nn tn
  obtain ⟨k1,k2,k3⟩:=kinetic_rescaling B n nn dn fn gn np
  obtain ⟨_,d,k,_⟩:=primitive_forms B n nn tn
  obtain ⟨G,P⟩:=grav_column_rescaling B n nn fn tn
  obtain ⟨d1,d2,d3,d4⟩:=drift_rescaling B n nn dn fn gn np tn
  have a':aHat (data B n)=aBar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact a)
  have G':gravArea (data B n)=gravAreaBar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact G)
  have d1':drift11 (data B n)=dr11Bar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact d1)
  have d3':drift21 (data B n)=dr21Bar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact d3)
  rw [mixed_shift_full]
  unfold baseV12 mBar
  rw [b,a',c,cd,k1,k2,k3,d,k,G',P,d1',d2,d3',d4]
  dsimp [data]
  field_simp [nn] <;> ring

theorem scalar_potential_rescaling (B:Background) (n theta tau:ℝ)
    (nn:n≠0) (dn:B.d≠0) (fn:B.F≠0) (gn:B.g≠0) (np:1+2*n≠0)
    (en:ellBar B n≠0) (tn:totalBar B n≠0) (det:detBar B n≠0):
    n*robinV22scaleJet (data B n) theta tau=sBar B n theta tau:=by
  obtain ⟨_,_,c,_⟩:=ac_shift_rescaling B n nn en
  obtain ⟨b,bd⟩:=b_shift_rescaling B n theta tau nn tn
  obtain ⟨k1,k2,k3⟩:=kinetic_rescaling B n nn dn fn gn np
  obtain ⟨_,d,k,_⟩:=primitive_forms B n nn tn
  obtain ⟨C,P⟩:=column_rescaling B n nn tn det
  obtain ⟨v,p⟩:=column_velocity_rescaling B n nn fn tn det
  obtain ⟨kd,dd⟩:=form_jet_rescaling B n nn tn
  obtain ⟨_,d2,_,d4⟩:=drift_rescaling B n nn dn fn gn np tn
  have p':normalVel (data B n)=normalVelocityBar B n/n:=(eq_div_iff nn).mpr (by rw [mul_comm];exact p)
  rw [scalar_shift_full]
  rw [add_assoc (baseV22scaled (data B n)) (correctedBhatDot (data B n)) (robinBhatJet (data B n) theta tau),bd]
  unfold baseV22scaled sBar
  rw [b,c,k1,k2,k3,d,k,C,P,v,p',kd,dd,d2,d4]
  dsimp [data]
  field_simp [nn] <;> ring

#print axioms grav_potential_rescaling
#print axioms mixed_potential_rescaling
#print axioms scalar_potential_rescaling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
