import AdS4CFT3.ThermalHairPolarDynamicHighAngularJetLimits
import AdS4CFT3.ThermalHairPolarDynamicHighAngularFrameLimits
import AdS4CFT3.ThermalHairPolarDynamicHighAngularLeading

/-!
# Joint continuity of the exact shifted physical angular matrix

This establishes angular convergence uniformly locally
in the physical variables. In particular, positivity at the
leading matrix persists jointly as n tends to zero and the
radial background varies continuously inside the exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology
variable {ι:Type*} {f:Filter ι} {B:ι→Background} {B0:Background} {n:ι→ℝ}

theorem joint_grav_potential (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0):
    Tendsto (fun t=>gBar (B t) (n t)) f (𝓝 (gBar B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have t:=joint_total J
  obtain ⟨a,ad,c,cd⟩:=joint_ac_shifts J d0 f0
  obtain ⟨_,G⟩:=joint_grav_column J d0 f0
  obtain ⟨_,_,d3,_⟩:=joint_drifts J d0 f0 g0
  obtain ⟨_,k2,k3⟩:=joint_kinetic J d0 f0 g0
  have W:=joint_grav_cancellation J d0 f0
  have base:=((J.d.pow 3).mul (joint_angular_factor J)).div (t.pow 2) (pow_ne_zero _ t0)
  have mix:=(((((J.n0.const_mul 2).mul J.d).mul J.g).mul J.P).div t t0).mul G
  have shift:=((c.const_mul 2).mul d3)
  exact ((((((base.add mix).add ad).sub a).add shift).sub
    ((((J.rho.const_mul 2).mul k2).mul a).mul c)).sub ((J.n0.mul k3).mul (c.pow 2))).add W

theorem joint_mixed_potential {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun t=>mBar (B t) (n t) (theta t)) f (𝓝 (mBar B0 0 theta0)):=by
  obtain ⟨a,_,c,cd⟩:=joint_ac_shifts J d0 f0
  obtain ⟨b,_⟩:=joint_b_shifts J d0 f0 T D
  obtain ⟨G,N⟩:=joint_grav_column J d0 f0
  obtain ⟨d1,d2,d3,d4⟩:=joint_drifts J d0 f0 g0
  obtain ⟨k1,k2,k3⟩:=joint_kinetic J d0 f0 g0
  have k:=joint_kform J d0
  have d:=joint_dform J d0
  have base:=((J.n0.mul k).mul N).sub (d.mul G)
  have ph:=((J.rho.mul a).mul d2)
  have drift:=(J.n0.mul c).mul d4
  have cdrift:=(J.rho.mul d1).mul c
  have S:=(((J.rho.mul k1).mul a).mul c).add
    ((J.rho.mul k2).mul ((a.mul b).add (J.n0.mul (c.pow 2)))) |>.add (((J.n0.mul k3).mul c).mul b)
  exact (((((base.add (J.n0.mul (cd.add c))).add ph).add drift).add cdrift).add (d3.mul b)).sub S

theorem joint_scalar_potential {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    Tendsto (fun t=>sBar (B t) (n t) (theta t) (tau t)) f (𝓝 (sBar B0 0 theta0 tau0)):=by
  obtain ⟨_,_,c,_⟩:=joint_ac_shifts J d0 f0
  obtain ⟨b,bd⟩:=joint_b_shifts J d0 f0 T D
  obtain ⟨A,N⟩:=joint_area_normal J d0 g0
  obtain ⟨v,p⟩:=joint_velocity J d0 f0 g0
  obtain ⟨kd,dd⟩:=joint_form_jets J d0 f0
  obtain ⟨_,d2,_,d4⟩:=joint_drifts J d0 f0 g0
  obtain ⟨k1,k2,k3⟩:=joint_kinetic J d0 f0 g0
  have k:=joint_kform J d0
  have d:=joint_dform J d0
  have base:=((((J.n0.pow 2).mul kd).mul N).add (k.mul p)).sub
    (((J.n0.pow 2).mul (dd.add (d.const_mul 2))).mul A) |>.sub ((J.n0.mul d).mul v)
  have drift:=((J.n0.const_mul 2).mul (((J.rho.mul c).mul d2).add (b.mul d4)))
  have square:=(((J.rho.mul k1).mul (c.pow 2)).add
    ((((J.rho.const_mul 2).mul k2).mul b).mul c)).add (k3.mul (b.pow 2))
  exact (((base.add (J.n0.mul bd)).add ((J.n0.const_mul 3).mul b)).add drift).sub (J.n0.mul square)

theorem joint_high_angular_positive {theta tau:ι→ℝ} {theta0 tau0:ℝ}
    (J:JointLimit f B B0 n) (d0:0<B0.d) (f0:0<B0.F) (g0:0<B0.g) (r0:0<B0.rho)
    (T:Tendsto theta f (𝓝 theta0)) (D:Tendsto tau f (𝓝 tau0)):
    ∀ᶠ i in f,0<gBar (B i) (n i) ∧
      0<gBar (B i) (n i)*sBar (B i) (n i) (theta i) (tau i)-(mBar (B i) (n i) (theta i))^2:=by
  have G:=joint_grav_potential J d0.ne' f0.ne' g0.ne'
  have M:=joint_mixed_potential J d0.ne' f0.ne' g0.ne' T D
  have S:=joint_scalar_potential J d0.ne' f0.ne' g0.ne' T D
  obtain ⟨a,b⟩:=high_angular_leading_positive B0 theta0 tau0 d0 f0 g0 r0
  exact (G.eventually (Ioi_mem_nhds a)).and (((G.mul S).sub (M.pow 2)).eventually (Ioi_mem_nhds b))

#print axioms joint_high_angular_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
