import AdS4CFT3.ThermalHairPolarDynamicHighAngularLimits
import AdS4CFT3.ThermalHairPolarDynamicHighAngularPotential

/-!
# Joint limits of the angularly regular kinetic and drift coefficients
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology
variable {ι:Type*} {f:Filter ι} {B:ι→Background} {B0:Background} {n:ι→ℝ}

theorem joint_kinetic (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0):
    Tendsto (fun t=>k11 (B t) (n t)) f (𝓝 (k11 B0 0)) ∧
      Tendsto (fun t=>k12 (B t) (n t)) f (𝓝 (k12 B0 0)) ∧
      Tendsto (fun t=>k22 (B t) (n t)) f (𝓝 (k22 B0 0)):=by
  have z:(1+2*(0:ℝ))≠0:=by norm_num
  have a:=joint_angular_factor J
  have l:=joint_ell J
  refine ⟨?_,?_,?_⟩
  · exact (l.pow 2).div ((((J.d.pow 2).const_mul 2).mul J.F).mul a)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ d0)) f0) z)
  · exact (J.P.neg.mul l).div (((J.d.const_mul 2).mul J.F).mul a)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) d0) f0) z)
  · exact ((((J.g.mul (J.P.pow 2)).mul J.rho).add_const 1).add (J.n0.const_mul 2)).div
      (((J.g.const_mul 2).mul J.F).mul a)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) g0) f0) z)

theorem joint_grav_column (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0):
    Tendsto (fun t=>gravAreaBar (B t) (n t)) f (𝓝 (gravAreaBar B0 0)) ∧
      Tendsto (fun t=>gravNormal0 (B t) (n t)) f (𝓝 (gravNormal0 B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have t:=joint_total J
  have h:=joint_hair J
  have q:=joint_qforce J
  refine ⟨?_,?_⟩
  · exact (J.d.mul (((J.n0.const_mul 2).mul J.F).sub ((J.d.add (J.n0.mul h)).mul J.rho))).div
      ((J.F.const_mul 2).mul t) (mul_ne_zero (mul_ne_zero (by norm_num) f0) t0)
  · exact ((q.neg.mul ((J.F.const_mul 2).add (J.e.mul J.rho))).mul J.d).div
      (J.F.mul t) (mul_ne_zero f0 t0)

theorem joint_drifts (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0):
    Tendsto (fun t=>dr11Bar (B t) (n t)) f (𝓝 (dr11Bar B0 0)) ∧
      Tendsto (fun t=>dr12 (B t) (n t)) f (𝓝 (dr12 B0 0)) ∧
      Tendsto (fun t=>dr21Bar (B t) (n t)) f (𝓝 (dr21Bar B0 0)) ∧
      Tendsto (fun t=>dr22 (B t) (n t)) f (𝓝 (dr22 B0 0)):=by
  have h:=joint_hair J
  have B':=joint_bform J d0
  obtain ⟨k1,k2,k3⟩:=joint_kinetic J d0 f0 g0
  obtain ⟨A,_⟩:=joint_grav_column J d0 f0
  obtain ⟨_,hv,_⟩:=joint_lapse_primitives J d0 f0
  refine ⟨?_,?_,?_,?_⟩
  · exact (J.d.add (J.n0.mul h)).neg.div (J.F.const_mul 2) (mul_ne_zero (by norm_num) f0)
  · exact ((J.g.neg.mul J.P).sub (k1.mul B'))
  · exact J.P.neg.mul A
  · exact ((((J.n0.neg.mul J.P).mul hv).div_const 2).add ((J.g.mul (J.P.pow 2)).mul J.rho)).sub
      ((k2.mul B').mul J.rho)

theorem joint_grav_cancellation (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0):
    Tendsto (fun t=>gravCancellation (B t) (n t)) f (𝓝 (gravCancellation B0 0)):=by
  have l0:ellBar B0 0≠0:=by simpa [ellBar] using d0
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have l:=joint_ell J
  have t:=joint_total J
  have h:=joint_hair J
  have a:=joint_angular_factor J
  have L: Tendsto (fun i=>((B i).rho*(B i).d^3*(1+2*n i))/(2*(B i).F))
      f (𝓝 (B0.rho*B0.d^3*(1+2*(0:ℝ))/(2*B0.F))):=
    ((J.rho.mul (J.d.pow 3)).mul a).div (J.F.const_mul 2) (mul_ne_zero (by norm_num) f0)
  exact L.mul ((h.div (l.pow 2) (pow_ne_zero _ l0)).add
    ((((J.d.add (J.n0.mul h)).mul h).mul ((l.const_mul 2).add (J.n0.mul h))).div
      ((l.pow 2).mul (t.pow 2)) (mul_ne_zero (pow_ne_zero _ l0) (pow_ne_zero _ t0))))

#print axioms joint_drifts
#print axioms joint_grav_cancellation
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
