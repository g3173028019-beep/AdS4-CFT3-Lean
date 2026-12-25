import AdS4CFT3.ThermalHairPolarDynamicHighAngularTipPotential
import AdS4CFT3.ThermalHairPolarDynamicHighAngularJetLimits
import AdS4CFT3.ThermalHairPolarDynamicHighAngularCompact

/-!
# Joint approach to the nonextremal horizon and high harmonics

The regular force quotient is assumed finite, an explicit
stronger radial endpoint hypothesis than mere KG horizon
balance. Unlike the interior angular limit, the lapse
speed is allowed to be zero at the limiting point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
open Set Filter
open scoped Topology

structure JointTip {ι:Type*} (f:Filter ι) (A:ι→TipBackground) (A0:TipBackground)
    (n:ι→ℝ):Prop where
  d : Tendsto (fun i=>(A i).d) f (𝓝 A0.d)
  F : Tendsto (fun i=>(A i).F) f (𝓝 A0.F)
  e : Tendsto (fun i=>(A i).e) f (𝓝 A0.e)
  P : Tendsto (fun i=>(A i).P) f (𝓝 A0.P)
  h : Tendsto (fun i=>(A i).h) f (𝓝 A0.h)
  rho : Tendsto (fun i=>(A i).rho) f (𝓝 A0.rho)
  g : Tendsto (fun i=>(A i).g) f (𝓝 A0.g)
  mass : Tendsto (fun i=>(A i).mass) f (𝓝 A0.mass)
  n0 : Tendsto n f (𝓝 0)

variable {ι:Type*} {f:Filter ι} {A:ι→TipBackground} {A0:TipBackground} {n:ι→ℝ}

theorem joint_tip_background (J:JointTip f A A0 n) (d0:A0.d≠0):
    JointLimit f (fun i=>background (A i)) (background A0) n:=by
  have Q:=((J.P.mul ((J.F.const_mul 2).add (J.e.mul J.rho))).sub (J.F.mul J.h)).div J.d d0
  exact ⟨J.d,J.F,J.e,J.P,Q,J.rho,J.g,J.mass,J.n0⟩

theorem joint_tip_denominators (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>ellBar (background (A i)) (n i)) f (𝓝 (ellBar (background A0) 0)) ∧
    Tendsto (fun i=>totalBar (background (A i)) (n i)) f (𝓝 (totalBar (background A0) 0)):=
  ⟨joint_ell (joint_tip_background J d0),joint_total (joint_tip_background J d0)⟩

theorem joint_tip_forms (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>B1 (A i) (n i)) f (𝓝 (B1 A0 0)) ∧
    Tendsto (fun i=>D1 (A i) (n i)) f (𝓝 (D1 A0 0)) ∧
    Tendsto (fun i=>Area1 (A i) (n i)) f (𝓝 (Area1 A0 0)) ∧
    Tendsto (fun i=>Normal2 (A i) (n i)) f (𝓝 (Normal2 A0 0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have l:=joint_ell B
  have t:=joint_total B
  have k:=joint_kform B d0
  have det:=joint_det B d0
  have h:=det_at_zero_nonzero (background A0) d0 g0
  have a:=joint_angular_factor B
  have PH: Tendsto (fun i=>2*(A i).P+(A i).h) f (𝓝 (2*A0.P+A0.h)):=
    (J.P.const_mul 2).add J.h
  have b:Tendsto (fun i=>B1 (A i) (n i)) f (𝓝 (B1 A0 0)):=
    (((J.g.const_mul 2).mul J.d).mul PH).div t t0
  have d:Tendsto (fun i=>D1 (A i) (n i)) f (𝓝 (D1 A0 0)):=
    ((J.g.const_mul (-2)).mul ((l.mul PH).sub ((J.d.mul a).mul J.P))).div t t0
  exact ⟨b,d,(k.neg.mul b).div det h,(d.neg.mul b).div det h⟩

theorem joint_tip_lapse (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>HC1 (A i) (n i)) f (𝓝 (HC1 A0 0)) ∧
    Tendsto (fun i=>HV0 (A i) (n i)) f (𝓝 (HV0 A0 0)) ∧
    Tendsto (fun i=>field0 (A i) (n i)) f (𝓝 (field0 A0 0)) ∧
    Tendsto (fun i=>lapse0 (A i) (n i)) f (𝓝 (lapse0 A0 0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have l:=joint_ell B
  have t:=joint_total B
  have n1:=joint_angular_factor B
  obtain ⟨_,_,a,b⟩:=joint_tip_forms J d0 g0
  have hc:Tendsto (fun i=>HC1 (A i) (n i)) f (𝓝 (HC1 A0 0)):=
    ((((J.F.const_mul 2).mul (l.sub (J.d.mul n1))).add ((l.mul J.e).mul J.rho)).neg).div t t0
  have hv:Tendsto (fun i=>HV0 (A i) (n i)) f (𝓝 (HV0 A0 0)):=
    ((J.g.const_mul 2).mul ((J.P.mul ((J.F.const_mul 2).sub (J.e.mul J.rho))).add
      ((J.F.const_mul 2).mul J.h))).div t t0
  have hp:Tendsto (fun i=>hpBar (background (A i)) (n i)) f (𝓝 (hpBar (background A0) 0)):=
    ((J.g.const_mul 4).mul J.P).div t t0
  have v:Tendsto (fun i=>field0 (A i) (n i)) f (𝓝 (field0 A0 0)):=
    (((J.n0.mul J.P).mul J.F).mul a).const_add 1
  exact ⟨hc,hv,v,((hc.mul a).add (hv.mul v)).add (((J.n0.mul hp).mul (J.F.pow 2)).mul b)⟩

theorem joint_tip_velocity (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>areaVelocity0 (A i) (n i)) f (𝓝 (areaVelocity0 A0 0)) ∧
      Tendsto (fun i=>normalVelocity0 (A i) (n i)) f (𝓝 (normalVelocity0 A0 0)):=by
  let B:=joint_tip_background J d0
  have l:=joint_ell B
  obtain ⟨_,_,a,b⟩:=joint_tip_forms J d0 g0
  obtain ⟨_,_,v,h⟩:=joint_tip_lapse J d0 g0
  exact ⟨((J.n0.mul h).div_const 2).add (J.rho.mul
    (((l.div_const 2).sub (((J.n0.mul J.g).mul (J.P.pow 2)).mul J.F)).mul a |>.sub (J.g.mul J.P))),
    (((J.d.mul (J.rho.add (J.n0.mul J.mass))).add
      (((((J.n0.const_mul 4).mul J.g).mul (J.P.pow 2)).mul J.F).mul J.rho)).mul v).sub
      ((((J.n0.pow 2).mul J.F).mul J.h).mul h)⟩

theorem joint_tip_kinetic (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>K11F (A i) (n i)) f (𝓝 (K11F A0 0)) ∧
      Tendsto (fun i=>K12F (A i) (n i)) f (𝓝 (K12F A0 0)) ∧
      Tendsto (fun i=>K22F (A i) (n i)) f (𝓝 (K22F A0 0)):=by
  let B:=joint_tip_background J d0
  have l:=joint_ell B
  have n1:=joint_angular_factor B
  have z:1+2*(0:ℝ)≠0:=by norm_num
  exact ⟨(l.pow 2).div (((J.d.pow 2).const_mul 2).mul n1)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ d0)) z),
    (J.P.neg.mul l).div ((J.d.const_mul 2).mul n1) (mul_ne_zero (mul_ne_zero (by norm_num) d0) z),
    ((((J.g.mul (J.P.pow 2)).mul J.rho).add_const 1).add (J.n0.const_mul 2)).div
      ((J.g.const_mul 2).mul n1) (mul_ne_zero (mul_ne_zero (by norm_num) g0) z)⟩

theorem joint_tip_grav (J:JointTip f A A0 n) (d0:A0.d≠0):
    Tendsto (fun i=>gravAreaF (A i) (n i)) f (𝓝 (gravAreaF A0 0)) ∧
      Tendsto (fun i=>gravNormalTip (A i) (n i)) f (𝓝 (gravNormalTip A0 0)):=by
  let B:=joint_tip_background J d0
  have t0:totalBar (background A0) 0≠0:=by simpa [totalBar,ellBar,background] using d0
  have t:=joint_total B
  have h:=joint_hair B
  refine ⟨?_,?_⟩
  · exact (J.d.mul (((J.n0.const_mul 2).mul J.F).sub ((J.d.add (J.n0.mul h)).mul J.rho))).div
      (t.const_mul 2) (mul_ne_zero (by norm_num) t0)
  · exact ((J.h.neg.mul ((J.F.const_mul 2).add (J.e.mul J.rho))).mul J.d).div t t0

theorem joint_tip_drifts (J:JointTip f A A0 n) (d0:A0.d≠0) (g0:A0.g≠0):
    Tendsto (fun i=>dr11F (A i) (n i)) f (𝓝 (dr11F A0 0)) ∧
      Tendsto (fun i=>dr12Tip (A i) (n i)) f (𝓝 (dr12Tip A0 0)) ∧
      Tendsto (fun i=>dr21F (A i) (n i)) f (𝓝 (dr21F A0 0)) ∧
      Tendsto (fun i=>dr22Tip (A i) (n i)) f (𝓝 (dr22Tip A0 0)):=by
  let B:=joint_tip_background J d0
  have h:=joint_hair B
  obtain ⟨b,_,_,_⟩:=joint_tip_forms J d0 g0
  obtain ⟨k1,k2,k3⟩:=joint_tip_kinetic J d0 g0
  obtain ⟨G,N⟩:=joint_tip_grav J d0
  obtain ⟨_,hv,_,_⟩:=joint_tip_lapse J d0 g0
  exact ⟨(J.d.add (J.n0.mul h)).neg.div_const 2,
    (J.g.neg.mul J.P).sub (k1.mul b),J.P.neg.mul G,
    ((((J.n0.neg.mul J.P).mul hv).div_const 2).add ((J.g.mul (J.P.pow 2)).mul J.rho)).sub
      ((k2.mul b).mul J.rho)⟩

#print axioms joint_tip_velocity
#print axioms joint_tip_drifts
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular.Tip
