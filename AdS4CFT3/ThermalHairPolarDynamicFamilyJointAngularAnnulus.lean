import AdS4CFT3.ThermalHairPolarDynamicHighAngularCompact
import AdS4CFT3.ThermalHairPolarDynamicFamilyHighAngularCompactification

/-! # Actual high-angle leading matrix on a neighboring compact annulus

The old compact-annulus theorem varied inverse angle at
one background. At a reference-family element b and each
strictly exterior tip-distance t, allow the actual normalized
background coordinates and real Robin shift to vary jointly
with the physical parameter and radius. Their pointwise
joint continuity gives the leading positivity on neighborhoods
in (background, inverse angle, tip distance). This is exactly
the interior hypothesis needed by the new moving-horizon
three-region compactification.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

structure ContinuousAtBackground {X:Type*} [TopologicalSpace X] (B:X→Background) (x:X):Prop where
  d:ContinuousAt (fun y=>(B y).d) x
  F:ContinuousAt (fun y=>(B y).F) x
  e:ContinuousAt (fun y=>(B y).e) x
  P:ContinuousAt (fun y=>(B y).P) x
  Q:ContinuousAt (fun y=>(B y).Q) x
  rho:ContinuousAt (fun y=>(B y).rho) x
  g:ContinuousAt (fun y=>(B y).g) x
  mass:ContinuousAt (fun y=>(B y).mass) x

theorem family_annular_joint_limit
    {X:Type*} [TopologicalSpace X] {b:X} {t:ℝ}
    {B:X×ℝ→Background} (C:ContinuousAtBackground B (b,t)):
    JointLimit (𝓝 ((b,(0:ℝ)),t)) (fun v:(X×ℝ)×ℝ=>B (v.1.1,v.2)) (B (b,t)) (fun v=>v.1.2):=by
  have P:Continuous (fun v:(X×ℝ)×ℝ=>(v.1.1,v.2)):=
    (continuous_fst.fst).prodMk continuous_snd
  have T:Tendsto (fun v:(X×ℝ)×ℝ=>(v.1.1,v.2)) (𝓝 ((b,(0:ℝ)),t)) (𝓝 (b,t)):=P.tendsto _
  have N:Tendsto (fun v:(X×ℝ)×ℝ=>v.1.2) (𝓝 ((b,(0:ℝ)),t)) (𝓝 0):=continuous_fst.snd.tendsto _
  exact ⟨C.d.tendsto.comp T,C.F.tendsto.comp T,C.e.tendsto.comp T,C.P.tendsto.comp T,
    C.Q.tendsto.comp T,C.rho.tendsto.comp T,C.g.tendsto.comp T,C.mass.tendsto.comp T,N⟩

theorem family_annular_joint_high_angle_positive
    {X:Type*} [TopologicalSpace X] {b:X} {t:ℝ}
    {B:X×ℝ→Background} {theta tau:X×ℝ→ℝ}
    (C:ContinuousAtBackground B (b,t))
    (T:ContinuousAt theta (b,t)) (D:ContinuousAt tau (b,t))
    (d:0<(B (b,t)).d) (f:0<(B (b,t)).F)
    (g:0<(B (b,t)).g) (rho:0<(B (b,t)).rho):
    ∀ᶠ v:(X×ℝ)×ℝ in 𝓝 ((b,(0:ℝ)),t),
      AngularPositive (B (v.1.1,v.2)) v.1.2 (theta (v.1.1,v.2)) (tau (v.1.1,v.2)):=by
  have P:Continuous (fun v:(X×ℝ)×ℝ=>(v.1.1,v.2)):=
    (continuous_fst.fst).prodMk continuous_snd
  have T0:Tendsto (fun v:(X×ℝ)×ℝ=>(v.1.1,v.2)) (𝓝 ((b,(0:ℝ)),t)) (𝓝 (b,t)):=P.tendsto _
  have J:=family_annular_joint_limit C
  have E:=denominators_eventually_nonzero J d g
  have Q:=joint_high_angular_positive J d f g rho (T.tendsto.comp T0) (D.tendsto.comp T0)
  filter_upwards [E,Q] with v e q
  exact ⟨e.1,e.2.1,e.2.2,q.1,q.2⟩

theorem family_high_angle_cutoff_from_physical_end_joints
    {X:Type*} [TopologicalSpace X] {b:X}
    {B:X×ℝ→Background} {theta tau:X×ℝ→ℝ}
    (IR:∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ 𝓝[>](0:ℝ)) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (B v.1) v.2 (theta v.1) (tau v.1))
    (UV:∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ atTop) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (B v.1) v.2 (theta v.1) (tau v.1))
    (C:∀t>0,ContinuousAtBackground B (b,t))
    (T:∀t>0,ContinuousAt theta (b,t))
    (D:∀t>0,ContinuousAt tau (b,t))
    (d:∀t>0,0<(B (b,t)).d) (f:∀t>0,0<(B (b,t)).F)
    (g:∀t>0,0<(B (b,t)).g) (rho:∀t>0,0<(B (b,t)).rho):
    ∃L:ℝ,0<L∧∀ᶠ x in 𝓝 b,∀t>0,∀lam>L,
      AngularPositive (B (x,t)) lam⁻¹ (theta (x,t)) (tau (x,t)):=by
  obtain ⟨ε,ep,Q⟩:=family_high_angle_three_regions (b:=b)
    (P:=fun x t n=>AngularPositive (B (x,t)) n (theta (x,t)) (tau (x,t))) IR UV
    (fun t tp=>family_annular_joint_high_angle_positive (C t tp) (T t tp) (D t tp) (d t tp) (f t tp) (g t tp) (rho t tp))
  exact family_high_angle_cutoff_from_inverse ep Q

#print axioms family_annular_joint_high_angle_positive
#print axioms family_high_angle_cutoff_from_physical_end_joints
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
