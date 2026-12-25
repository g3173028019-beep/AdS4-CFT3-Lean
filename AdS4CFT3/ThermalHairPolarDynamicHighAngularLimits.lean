import AdS4CFT3.ThermalHairPolarDynamicHighAngularShift

/-!
# Joint inverse-harmonic/background limits

The angular coefficient convergence must be joint in the
background and inverse harmonic; pointwise limits alone
cannot give uniform compact-annulus coercivity. We use
componentwise convergence, including the Robin cutoff and
its radial jet as independent finite real limits. No
extra differentiability in the angular parameter is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

structure JointLimit {ι:Type*} (f:Filter ι) (B:ι→Background) (B0:Background)
    (n:ι→ℝ) : Prop where
  d : Tendsto (fun t=>(B t).d) f (𝓝 B0.d)
  F : Tendsto (fun t=>(B t).F) f (𝓝 B0.F)
  e : Tendsto (fun t=>(B t).e) f (𝓝 B0.e)
  P : Tendsto (fun t=>(B t).P) f (𝓝 B0.P)
  Q : Tendsto (fun t=>(B t).Q) f (𝓝 B0.Q)
  rho : Tendsto (fun t=>(B t).rho) f (𝓝 B0.rho)
  g : Tendsto (fun t=>(B t).g) f (𝓝 B0.g)
  mass : Tendsto (fun t=>(B t).mass) f (𝓝 B0.mass)
  n0 : Tendsto n f (𝓝 0)

variable {ι:Type*} {f:Filter ι} {B:ι→Background} {B0:Background} {n:ι→ℝ}

theorem joint_ell (J:JointLimit f B B0 n):
    Tendsto (fun t=>ellBar (B t) (n t)) f (𝓝 (ellBar B0 0)):=by
  exact J.d.add (J.n0.mul J.e)

theorem joint_hair (J:JointLimit f B B0 n):
    Tendsto (fun t=>H (B t)) f (𝓝 (H B0)):=by
  exact ((J.g.const_mul 2).mul J.F).mul (J.P.pow 2)

theorem joint_total (J:JointLimit f B B0 n):
    Tendsto (fun t=>totalBar (B t) (n t)) f (𝓝 (totalBar B0 0)):=by
  exact ((joint_ell J).add ((((J.n0.const_mul 2).mul J.g).mul J.F).mul (J.P.pow 2)))

theorem joint_angular_factor (J:JointLimit f B B0 n):
    Tendsto (fun t=>1+2*n t) f (𝓝 (1+2*(0:ℝ))):=
  (J.n0.const_mul 2).const_add 1

theorem joint_bform (J:JointLimit f B B0 n) (d0:B0.d≠0):
    Tendsto (fun t=>bForm (B t) (n t)) f (𝓝 (bForm B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  exact (((J.g.const_mul 2).mul J.d).mul
    ((J.P.mul ((J.F.const_mul 4).add (J.e.mul J.rho))).sub (J.d.mul J.Q))).div (joint_total J) t0

theorem joint_dload (J:JointLimit f B B0 n):
    Tendsto (fun t=>dLoadBar (B t) (n t)) f (𝓝 (dLoadBar B0 0)):=by
  exact (((J.P.mul (joint_ell J)).mul ((J.F.const_mul 4).add (J.e.mul J.rho))).sub
    (((J.d.mul (joint_angular_factor J)).mul J.P).mul J.F)).sub ((J.Q.mul J.d).mul (joint_ell J))

theorem joint_dform (J:JointLimit f B B0 n) (d0:B0.d≠0):
    Tendsto (fun t=>dForm (B t) (n t)) f (𝓝 (dForm B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  exact ((J.g.const_mul (-2)).mul (joint_dload J)).div (joint_total J) t0

theorem joint_kform (J:JointLimit f B B0 n) (d0:B0.d≠0):
    Tendsto (fun t=>kForm (B t) (n t)) f (𝓝 (kForm B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  exact ((J.g.const_mul 2).mul (joint_ell J)).div (joint_total J) t0

theorem joint_det (J:JointLimit f B B0 n) (d0:B0.d≠0):
    Tendsto (fun t=>detBar (B t) (n t)) f (𝓝 (detBar B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  exact ((((J.d.pow 2).const_mul 2).mul J.g).mul (joint_angular_factor J)).div (joint_total J) t0

theorem det_at_zero_nonzero (B0:Background) (d0:B0.d≠0) (g0:B0.g≠0):detBar B0 0≠0:=by
  simp [detBar,totalBar,ellBar,d0,g0]

theorem joint_area_normal (J:JointLimit f B B0 n) (d0:B0.d≠0) (g0:B0.g≠0):
    Tendsto (fun t=>areaBar (B t) (n t)) f (𝓝 (areaBar B0 0)) ∧
      Tendsto (fun t=>normalBar (B t) (n t)) f (𝓝 (normalBar B0 0)):=by
  have k:=joint_kform J d0
  have b:=joint_bform J d0
  have d:=joint_dform J d0
  have det:=joint_det J d0
  have h:=det_at_zero_nonzero B0 d0 g0
  exact ⟨(k.neg.mul b).div det h,(d.neg.mul b).div det h⟩

theorem joint_qforce (J:JointLimit f B B0 n):
    Tendsto (fun t=>qforce (data (B t) 0)) f (𝓝 (qforce (data B0 0))):=by
  have L:= (J.P.mul ((J.F.const_mul 2).add (J.e.mul J.rho))).sub (J.d.mul J.Q)
  simp only [qforce,excess_exact]
  exact L

theorem joint_lapse_primitives (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0):
    Tendsto (fun t=>hcBar (B t) (n t)) f (𝓝 (hcBar B0 0)) ∧
      Tendsto (fun t=>hvBar (B t) (n t)) f (𝓝 (hvBar B0 0)) ∧
      Tendsto (fun t=>hpBar (B t) (n t)) f (𝓝 (hpBar B0 0)):=by
  have t0:totalBar B0 0≠0:=by simpa [totalBar,ellBar] using d0
  have e:=joint_ell J
  have t:=joint_total J
  have a:=joint_angular_factor J
  refine ⟨?_,?_,?_⟩
  · exact ((((J.F.const_mul 2).mul (e.sub (J.d.mul a))).add ((e.mul J.e).mul J.rho)).neg).div
      (J.F.mul t) (mul_ne_zero f0 t0)
  · exact ((J.g.const_mul 2).mul
      ((J.P.mul ((J.F.const_mul 6).add (J.e.mul J.rho))).sub ((J.d.const_mul 2).mul J.Q))).div t t0
  · exact ((J.g.const_mul 4).mul J.P).div t t0

theorem joint_field_lapse (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0):
    Tendsto (fun t=>field (B t) (n t)) f (𝓝 (field B0 0)) ∧
      Tendsto (fun t=>lapseBar (B t) (n t)) f (𝓝 (lapseBar B0 0)):=by
  obtain ⟨a,b⟩:=joint_area_normal J d0 g0
  obtain ⟨hc,hv,hp⟩:=joint_lapse_primitives J d0 f0
  have v:Tendsto (fun t=>field (B t) (n t)) f (𝓝 (field B0 0)):=
    ((J.n0.mul J.P).mul a).const_add 1
  exact ⟨v,((hc.mul a).add (hv.mul v)).add ((J.n0.mul hp).mul b)⟩

theorem joint_velocity (J:JointLimit f B B0 n) (d0:B0.d≠0) (f0:B0.F≠0) (g0:B0.g≠0):
    Tendsto (fun t=>areaVelocity (B t) (n t)) f (𝓝 (areaVelocity B0 0)) ∧
      Tendsto (fun t=>normalVelocityBar (B t) (n t)) f (𝓝 (normalVelocityBar B0 0)):=by
  obtain ⟨a,b⟩:=joint_area_normal J d0 g0
  obtain ⟨v,h⟩:=joint_field_lapse J d0 f0 g0
  have q:=joint_qforce J
  have e:=joint_ell J
  refine ⟨?_,?_⟩
  · exact ((J.n0.mul h).div_const 2).add (J.rho.mul
      ((((e.div (J.F.const_mul 2) (mul_ne_zero (by norm_num) f0)).sub
      ((J.n0.mul J.g).mul (J.P.pow 2))).mul a).sub (J.g.mul J.P)))
  · exact (((J.d.mul (J.rho.add (J.n0.mul J.mass))).add
      (((((J.n0.const_mul 4).mul J.g).mul (J.P.pow 2)).mul J.F).mul J.rho)).mul v).sub
      (((J.n0.pow 2).mul q).mul h)

#print axioms joint_velocity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
