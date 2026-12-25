import AdS4CFT3.ThermalHairPolarDynamicHighAngularPotential

/-!
# Exact leading angular Gram matrix on a finite-hair background

The lower-order scalar mass, physical background jet and
the running BF counterterm drop out of the highest angular
coefficient. The surviving matrix is a positive Gram
form in the coupled gauge-invariant metric/scalar variables.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

theorem angular_denominators_zero (B:Background):
    ellBar B 0=B.d ∧ totalBar B 0=B.d:=by simp [ellBar,totalBar]

theorem angular_kinetic_zero (B:Background) (dn:B.d≠0) (fn:B.F≠0) (gn:B.g≠0):
    k11 B 0=1/(2*B.F) ∧ k12 B 0= -B.P/(2*B.F) ∧
      k22 B 0=(B.g*B.P^2*B.rho+1)/(2*B.g*B.F):=by
  unfold k11 k12 k22
  rw [(angular_denominators_zero B).1]
  norm_num
  refine ⟨?_,?_⟩ <;> field_simp [dn,fn] <;> ring

theorem angular_shift_zero (B:Background) (dn:B.d≠0):
    aBar B 0= -B.d ∧ aDotBar B 0= -dDot0 B ∧ c0 B 0= -2*B.g*B.P*B.F ∧
      ∀theta,b0 B 0 theta=3*B.g*B.F-2*B.g*B.F*theta:=by
  unfold aBar aDotBar c0 b0 ellDotBar
  rw [(angular_denominators_zero B).1,(angular_denominators_zero B).2]
  simp only [zero_mul,add_zero,zero_add,one_mul,zero_div]
  refine ⟨?_,?_,?_,fun _=>trivial⟩ <;> field_simp [dn] <;> ring

theorem angular_grav_column_zero (B:Background) (dn:B.d≠0) (fn:B.F≠0):
    gravAreaBar B 0= -B.d*B.rho/(2*B.F) ∧ dr11Bar B 0= -B.d/(2*B.F) ∧
      dr21Bar B 0=B.P*B.d*B.rho/(2*B.F):=by
  unfold dr21Bar gravAreaBar dr11Bar
  rw [(angular_denominators_zero B).2]
  simp only [zero_mul,zero_sub,add_zero]
  refine ⟨?_,trivial,?_⟩ <;> field_simp [dn,fn] <;> ring

theorem angular_forms_zero (B:Background) (dn:B.d≠0):
    bForm B 0=2*B.g*(B.P*(4*B.F+B.e*B.rho)-B.d*B.Q) ∧
      dForm B 0= -2*B.g*(B.P*(3*B.F+B.e*B.rho)-B.Q*B.d) ∧
      kForm B 0=2*B.g:=by
  unfold bForm dForm kForm
  rw [(angular_denominators_zero B).2,(angular_denominators_zero B).1]
  simp only [mul_zero,add_zero,zero_mul,one_mul]
  refine ⟨?_,?_,?_⟩ <;> field_simp [dn] <;> ring

theorem angular_grav_cancellation_zero (B:Background) (dn:B.d≠0) (fn:B.F≠0):
    gravCancellation B 0=3*B.d*B.rho*B.g*B.P^2:=by
  unfold gravCancellation H
  rw [(angular_denominators_zero B).1,(angular_denominators_zero B).2]
  simp only [mul_zero,zero_mul,add_zero,one_mul,mul_one]
  field_simp [dn,fn] <;> ring

theorem high_angular_grav_leading (B:Background) (dn:B.d≠0) (fn:B.F≠0) (gn:B.g≠0):
    gBar B 0=2*B.d*(1+B.g*B.P^2*B.rho):=by
  obtain ⟨a,ad,c,b⟩:=angular_shift_zero B dn
  obtain ⟨_,_,d3⟩:=angular_grav_column_zero B dn fn
  obtain ⟨_,k2,k3⟩:=angular_kinetic_zero B dn fn gn
  unfold gBar
  rw [a,ad,c,d3,k2,k3,angular_grav_cancellation_zero B dn fn,
    (angular_denominators_zero B).2]
  unfold dDot0 dDot data
  simp only [mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_div,mul_one]
  field_simp [dn,fn] <;> ring

theorem high_angular_mixed_leading (B:Background) (theta:ℝ) (dn:B.d≠0)
    (fn:B.F≠0) (gn:B.g≠0):
    mBar B 0 theta=2*B.d*B.g*B.P*B.rho:=by
  obtain ⟨a,ad,c,b⟩:=angular_shift_zero B dn
  obtain ⟨ga,d1,d3⟩:=angular_grav_column_zero B dn fn
  obtain ⟨k1,k2,k3⟩:=angular_kinetic_zero B dn fn gn
  obtain ⟨B0,D,K⟩:=angular_forms_zero B dn
  unfold mBar dr12
  rw [a,c,b,ga,d1,d3,k1,k2,k3,B0,D,K]
  simp only [mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  field_simp [fn] <;> ring

theorem high_angular_scalar_leading (B:Background) (theta tau:ℝ) (dn:B.d≠0):
    sBar B 0 theta tau=2*B.d*B.g*B.rho:=by
  unfold sBar normalVelocityBar field
  rw [(angular_forms_zero B dn).2.2]
  norm_num
  ring

theorem high_angular_matrix_leading (B:Background) (theta tau:ℝ)
    (dn:B.d≠0) (fn:B.F≠0) (gn:B.g≠0):
    gBar B 0=2*B.d*(1+B.g*B.P^2*B.rho) ∧
      mBar B 0 theta=2*B.d*B.g*B.P*B.rho ∧
      sBar B 0 theta tau=2*B.d*B.g*B.rho:=
  ⟨high_angular_grav_leading B dn fn gn,high_angular_mixed_leading B theta dn fn gn,
    high_angular_scalar_leading B theta tau dn⟩

theorem high_angular_determinant_leading (B:Background) (theta tau:ℝ)
    (dn:B.d≠0) (fn:B.F≠0) (gn:B.g≠0):
    gBar B 0*sBar B 0 theta tau-(mBar B 0 theta)^2=
      4*B.d^2*B.g*B.rho:=by
  obtain ⟨a,b,c⟩:=high_angular_matrix_leading B theta tau dn fn gn
  rw [a,b,c]
  ring

theorem high_angular_leading_positive (B:Background) (theta tau:ℝ)
    (d:0<B.d) (f:0<B.F) (g:0<B.g) (r:0<B.rho):
    0<gBar B 0 ∧ 0<gBar B 0*sBar B 0 theta tau-(mBar B 0 theta)^2:=by
  rw [high_angular_determinant_leading B theta tau d.ne' f.ne' g.ne',
    high_angular_grav_leading B d.ne' f.ne' g.ne']
  constructor <;> positivity

#print axioms high_angular_matrix_leading
#print axioms high_angular_determinant_leading
#print axioms high_angular_leading_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
