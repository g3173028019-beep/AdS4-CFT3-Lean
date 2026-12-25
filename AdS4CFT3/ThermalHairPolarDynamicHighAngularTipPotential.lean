import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipShift
import AdS4CFT3.ThermalHairPolarDynamicHighAngularLeading

/-!
# Regular horizon extension of the complete high-angle potential

Only the regular force quotient h and radial jets appear
in these expressions. In particular, both dangerous
denominators (inverse angle n and speed F) cancel in
each of the three shifted coupled entries.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip

def cancelTip (A:TipBackground) (n:ℝ):ℝ:=
  let B:=background A
  A.rho*A.d^3*(1+2*n)/2*
    (2*A.g*A.P^2/(ellBar B n)^2+
    (A.d+n*H B)*(2*A.g*A.P^2)*(2*ellBar B n+n*H B)/
      ((ellBar B n)^2*(totalBar B n)^2))
def gTip (A:TipBackground) (n:ℝ):ℝ:=
  let B:=background A
  A.d^3*(1+2*n)/(totalBar B n)^2+
  2*n*A.d*A.g*A.P/totalBar B n*gravNormalTip A n+
  aDotBar B n-aBar B n+2*c1 A n*dr21F A n-
  2*A.rho*K12F A n*aBar B n*c1 A n-
  n*A.F*K22F A n*(c1 A n)^2+cancelTip A n
def mTip (A:TipBackground) (n theta:ℝ):ℝ:=
  let B:=background A
  n*kForm B n*gravNormalTip A n-D1 A n*gravAreaF A n+
  n*(cDotTip A n+A.F*c1 A n)+A.rho*aBar B n*dr12Tip A n+
  n*A.F*c1 A n*dr22Tip A n+A.rho*dr11F A n*c1 A n+
  dr21F A n*b1 A n theta-
  (A.rho*K11F A n*aBar B n*c1 A n+
    A.rho*K12F A n*(aBar B n*b1 A n theta+n*A.F*(c1 A n)^2)+
    n*A.F*K22F A n*c1 A n*b1 A n theta)
def sTip (A:TipBackground) (n theta tau:ℝ):ℝ:=
  let B:=background A
  n^2*kDotTip A n*A.F^2*Normal2 A n+kForm B n*normalVelocity0 A n-
  n^2*(dFormDotTip A n+2*A.F*D1 A n)*A.F*Area1 A n-
  n*A.F*D1 A n*areaVelocity0 A n+n*bDotTip A n theta tau+
  3*n*A.F*b1 A n theta+
  2*n*A.F*(A.rho*c1 A n*dr12Tip A n+b1 A n theta*dr22Tip A n)-
  n*A.F*(A.rho*K11F A n*(c1 A n)^2+
    2*A.rho*K12F A n*b1 A n theta*c1 A n+K22F A n*(b1 A n theta)^2)

theorem cancellation_tip_regular (A:TipBackground) (n:ℝ) (fn:A.F≠0)
    (en:ellBar (background A) n≠0) (tn:totalBar (background A) n≠0):
    gravCancellation (background A) n=cancelTip A n:=by
  unfold gravCancellation cancelTip H
  dsimp only [background]
  field_simp [fn,en,tn] <;> ring

theorem tip_potential_regular (A:TipBackground) (n theta tau:ℝ)
    (dn:A.d≠0) (fn:A.F≠0) (gn:A.g≠0) (np:1+2*n≠0)
    (en:ellBar (background A) n≠0) (tn:totalBar (background A) n≠0):
    gBar (background A) n=gTip A n ∧ mBar (background A) n theta=mTip A n theta ∧
      sBar (background A) n theta tau=sTip A n theta tau:=by
  obtain ⟨k1,k2,k3⟩:=tip_inverse_kinetic A n dn fn gn np
  obtain ⟨G,N⟩:=tip_grav_column_regular A n dn fn tn
  obtain ⟨d1,d2,d3,d4⟩:=tip_drifts_regular A n dn fn gn np tn
  obtain ⟨b,d⟩:=tip_form_factors A n dn tn
  obtain ⟨ar,no⟩:=tip_column_factors A n dn tn
  obtain ⟨v,p⟩:=tip_velocity_exact A n dn fn tn
  obtain ⟨_,_,kd,dd⟩:=tip_form_jet_exact A n dn fn
  obtain ⟨c,bb⟩:=tip_shift_coefficients_exact A n theta
  obtain ⟨cd,bd⟩:=tip_shift_jet_exact A n theta tau dn fn
  have C:=cancellation_tip_regular A n fn en tn
  unfold gBar gTip mBar mTip sBar sTip
  rw [k1,k2,k3,G,N,d1,d2,d3,d4,d,ar,no,v,p,kd,dd,c,bb,cd,bd,C]
  dsimp only [background]
  refine ⟨?_,?_,?_⟩ <;> field_simp [fn] <;> ring

theorem tip_angular_denominators_zero (A:TipBackground):
    ellBar (background A) 0=A.d ∧ totalBar (background A) 0=A.d:=by
  simp [ellBar,totalBar,background]

theorem tip_kinetic_zero (A:TipBackground) (dn:A.d≠0) (gn:A.g≠0):
    K11F A 0=1/2 ∧ K12F A 0= -A.P/2 ∧ K22F A 0=(A.g*A.P^2*A.rho+1)/(2*A.g):=by
  unfold K11F K12F K22F
  rw [(tip_angular_denominators_zero A).1]
  norm_num
  constructor <;> field_simp [dn] <;> ring

theorem tip_shift_zero (A:TipBackground) (theta:ℝ) (dn:A.d≠0):
    c1 A 0= -2*A.g*A.P ∧ b1 A 0 theta=3*A.g-2*A.g*theta:=by
  unfold c1 b1
  rw [(tip_angular_denominators_zero A).1]
  simp only [zero_mul,zero_div,add_zero]
  constructor
  · field_simp [dn] <;> ring
  · trivial

theorem tip_grav_zero (A:TipBackground) (dn:A.d≠0):
    gravAreaF A 0= -A.d*A.rho/2 ∧ dr11F A 0= -A.d/2 ∧ dr21F A 0=A.P*A.d*A.rho/2:=by
  unfold dr21F gravAreaF dr11F
  rw [(tip_angular_denominators_zero A).2]
  simp only [zero_mul,zero_sub,add_zero]
  refine ⟨?_,trivial,?_⟩ <;> field_simp [dn] <;> ring

theorem tip_forms_zero (A:TipBackground) (dn:A.d≠0):
    B1 A 0=2*A.g*(2*A.P+A.h) ∧ D1 A 0= -2*A.g*(A.P+A.h) ∧
      kForm (background A) 0=2*A.g:=by
  unfold B1 D1 kForm
  rw [(tip_angular_denominators_zero A).1,(tip_angular_denominators_zero A).2]
  simp only [background,zero_mul,zero_add,add_zero,one_mul,mul_one]
  refine ⟨?_,?_,?_⟩ <;> field_simp [dn] <;> ring

theorem tip_cancellation_zero (A:TipBackground) (dn:A.d≠0):
    cancelTip A 0=3*A.d*A.rho*A.g*A.P^2:=by
  dsimp only [cancelTip]
  rw [(tip_angular_denominators_zero A).1,(tip_angular_denominators_zero A).2]
  simp only [mul_zero,zero_mul,add_zero,mul_one]
  field_simp [dn] <;> ring

theorem tip_high_angular_grav_leading (A:TipBackground) (dn:A.d≠0) (gn:A.g≠0):
    gTip A 0=2*A.d*(1+A.g*A.P^2*A.rho):=by
  obtain ⟨a,ad,c,b⟩:=angular_shift_zero (background A) dn
  obtain ⟨cc,bb⟩:=tip_shift_zero A 0 dn
  obtain ⟨_,k2,k3⟩:=tip_kinetic_zero A dn gn
  obtain ⟨_,_,g3⟩:=tip_grav_zero A dn
  dsimp only [gTip]
  rw [a,ad,cc,k2,k3,g3,tip_cancellation_zero A dn,(tip_angular_denominators_zero A).2]
  dsimp [background,dDot0,dDot,data]
  simp only [mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_div,mul_one]
  field_simp [dn] <;> ring

theorem tip_high_angular_mixed_leading (A:TipBackground) (theta:ℝ) (dn:A.d≠0) (gn:A.g≠0):
    mTip A 0 theta=2*A.d*A.g*A.P*A.rho:=by
  obtain ⟨a,_,_,_⟩:=angular_shift_zero (background A) dn
  obtain ⟨c,b⟩:=tip_shift_zero A theta dn
  obtain ⟨g1,g2,g3⟩:=tip_grav_zero A dn
  obtain ⟨k1,k2,k3⟩:=tip_kinetic_zero A dn gn
  obtain ⟨B,D,K⟩:=tip_forms_zero A dn
  dsimp only [mTip,dr12Tip]
  rw [a,c,b,g1,g2,g3,k1,k2,k3,B,D,K]
  simp only [background,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  ring

theorem tip_high_angular_scalar_leading (A:TipBackground) (theta tau:ℝ) (dn:A.d≠0):
    sTip A 0 theta tau=2*A.d*A.g*A.rho:=by
  dsimp only [sTip,normalVelocity0,field0]
  rw [(tip_forms_zero A dn).2.2]
  norm_num
  ring

theorem tip_high_angular_leading_positive (A:TipBackground) (theta tau:ℝ)
    (d:0<A.d) (g:0<A.g) (r:0<A.rho):
    0<gTip A 0 ∧ 0<gTip A 0*sTip A 0 theta tau-(mTip A 0 theta)^2:=by
  rw [tip_high_angular_grav_leading A d.ne' g.ne',tip_high_angular_mixed_leading A theta d.ne' g.ne',
    tip_high_angular_scalar_leading A theta tau d.ne']
  constructor
  · positivity
  · have h:2*A.d*(1+A.g*A.P^2*A.rho)*(2*A.d*A.g*A.rho)-
        (2*A.d*A.g*A.P*A.rho)^2=4*A.d^2*A.g*A.rho:=by ring
    rw [h];positivity

#print axioms tip_potential_regular
#print axioms tip_high_angular_leading_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
