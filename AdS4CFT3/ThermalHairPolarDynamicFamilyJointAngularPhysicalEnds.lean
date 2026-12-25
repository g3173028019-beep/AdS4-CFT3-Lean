import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularAnnulus
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularTip
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularUV
import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets

/-! # Joint moving-family high-angular limits at the true tip and UV end

Use tip distance t=r−R(x) as the radial control. The physical
background and inverse-log Robin shift are the actual original
areal fields of each PhysicalWeylProblem. The tip criterion
uses the regular force-quotient chart and its joint family
limit; the actual Robin cutoff is identically zero at this
joint limit. The UV criterion uses the original compactified
zero-angle coordinates, their joint limit, uniform transverse
BF bounds and uniform cubic rates. The physical running shift
satisfies its true UV Riccati jet. These are joint conditions
on a genuine family, not a preassigned uniform angular cutoff.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X]

def movingPhysicalRadius (P:X→PhysicalWeylProblem) (w:X×ℝ):ℝ:=(P w.1).R+w.2

def movingAngularPhysicalBackground (P:X→PhysicalWeylProblem) (w:X×ℝ):Background:=
  let A:=P w.1
  physicalBackground A.d A.s A.Z A.p A.b A.M A.g (movingPhysicalRadius P w)

def movingAngularTheta (P:X→PhysicalWeylProblem) (μ κ a:ℝ) (w:X×ℝ):ℝ:=
  robinTheta μ κ a (movingPhysicalRadius P w)

def movingAngularTau (P:X→PhysicalWeylProblem) (μ κ a:ℝ) (w:X×ℝ):ℝ:=
  robinTau μ κ a (movingPhysicalRadius P w)

def movingZeroAngleCoordinates (P:X→PhysicalWeylProblem) (w:X×ℝ):Coordinates:=
  let A:=P w.1
  physicalCoordinates A.d A.s A.Z A.p A.b A.M A.g 0 (movingPhysicalRadius P w)

def movingAngularUVFace (P:X→PhysicalWeylProblem) (μ κ a:ℝ) (v:(X×ℝ)×ℝ):AngularFaceCoordinates:=
  ((movingZeroAngleCoordinates P v.1,movingAngularTheta P μ κ a v.1),v.2)

theorem moving_angular_UV_face_actual_background
    (P:X→PhysicalWeylProblem) (μ κ a:ℝ) (v:(X×ℝ)×ℝ):
    uvBackground (P v.1.1).g (movingAngularUVFace P μ κ a v)=movingAngularPhysicalBackground P v.1:=by
  let A:=P v.1.1
  have e:=physical_background_from_fixed A.d A.s A.Z A.p A.b A.M A.g 0 (movingPhysicalRadius P v.1)
  unfold fromFixedCoordinates at e
  simpa [movingAngularUVFace,movingZeroAngleCoordinates,movingAngularPhysicalBackground,uvBackground,A] using e

theorem moving_physical_radius_joint_tip
    {P:X→PhysicalWeylProblem} {b:X} (R:ContinuousAt (fun x=>(P x).R) b):
    Tendsto (movingPhysicalRadius P) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (P b).R):=by
  have H:=R.tendsto.comp (tendsto_fst : Tendsto (Prod.fst:X×ℝ→X) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 b))
  have T:Tendsto (Prod.snd:X×ℝ→ℝ) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0):=tendsto_snd.mono_right nhdsWithin_le_nhds
  unfold movingPhysicalRadius
  simpa only [Function.comp_apply,add_zero] using (H.add T)

theorem moving_physical_radius_joint_UV
    {P:X→PhysicalWeylProblem} {b:X} (R:ContinuousAt (fun x=>(P x).R) b):
    Tendsto (movingPhysicalRadius P) (𝓝 b ×ˢ atTop) atTop:=by
  have H:=R.tendsto.comp (tendsto_fst : Tendsto (Prod.fst:X×ℝ→X) (𝓝 b ×ˢ atTop) (𝓝 b))
  apply tendsto_atTop.mpr
  intro C
  have bound:=H.eventually (Ioi_mem_nhds (show (P b).R-1<(P b).R by linarith))
  have r:=(tendsto_snd : Tendsto (Prod.snd:X×ℝ→ℝ) (𝓝 b ×ˢ atTop) atTop).eventually (eventually_ge_atTop (C-((P b).R-1)))
  filter_upwards [bound,r] with w hw wr
  change (P b).R-1<(P w.1).R at hw
  unfold movingPhysicalRadius
  linarith

theorem moving_actual_angular_tip_joint_positive
    {P:X→PhysicalWeylProblem} {b:X} {μ κ a:ℝ}
    (R:ContinuousAt (fun x=>(P x).R) b) (ra:(P b).R<a)
    {A0:Tip.TipBackground}
    (J:Tip.JointTip (𝓝 b ×ˢ 𝓝[>](0:ℝ))
      (fun w=>Tip.fromBackground (movingAngularPhysicalBackground P w)) A0 (fun _=>0))
    (d0:0<A0.d) (g0:0<A0.g) (rho0:0<A0.rho)
    (dp:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),0<(movingAngularPhysicalBackground P w).d)
    (fp:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),0<(movingAngularPhysicalBackground P w).F):
    ∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ 𝓝[>](0:ℝ)) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (movingAngularPhysicalBackground P v.1) v.2
        (movingAngularTheta P μ κ a v.1) (movingAngularTau P μ κ a v.1):=by
  let l:=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let Filt:=l ×ˢ 𝓝[>](0:ℝ)
  let B:=movingAngularPhysicalBackground P
  let A:=fun w=>Tip.fromBackground (B w)
  have fr:Tendsto (Prod.fst:(X×ℝ)×ℝ→X×ℝ) Filt l:=tendsto_fst
  have fn:Tendsto (Prod.snd:(X×ℝ)×ℝ→ℝ) Filt (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have J0:Tip.JointTip Filt (fun v=>A v.1) A0 Prod.snd:=
    ⟨J.d.comp fr,J.F.comp fr,J.e.comp fr,J.P.comp fr,J.h.comp fr,J.rho.comp fr,J.g.comp fr,J.mass.comp fr,fn⟩
  have fp0:∀ᶠ v in Filt,0<(A v.1).F:=fr.eventually fp
  have n0:∀ᶠ v:(X×ℝ)×ℝ in Filt,0≤v.2:=
    (tendsto_snd.eventually (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).mono fun _ h=>h.le
  have RT:=(moving_physical_radius_joint_tip R).comp fr
  have cut:=RT.eventually (Iio_mem_nhds ra)
  have T:Tendsto (fun v:(X×ℝ)×ℝ=>movingAngularTheta P μ κ a v.1) Filt (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [cut] with v h
    exact (robinTheta_zero_below h.le).symm
  have D:Tendsto (fun v:(X×ℝ)×ℝ=>movingAngularTau P μ κ a v.1) Filt (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [cut] with v h
    exact (robinTau_zero_below h).symm
  have U:=Tip.joint_tip_angular_positive J0 d0 g0 rho0 fp0 n0 T D
  filter_upwards [U,fr.eventually dp,fr.eventually fp] with v e d f
  change AngularPositive (B v.1) v.2 _ _
  rw [←Tip.background_fromBackground (B v.1) d.ne' f.ne']
  exact e

theorem moving_actual_angular_UV_joint_positive
    {P:X→PhysicalWeylProblem} {b:X} {μ κ a g C:ℝ}
    (gp:0<g) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (R:ContinuousAt (fun x=>(P x).R) b)
    (coupling:∀ᶠ x in 𝓝 b,(P x).g=g)
    (U:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ atTop) (𝓝 (uvOrigin 0)))
    (C1:1≤C)
    (F:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,|movingZeroAngleCoordinates P w 1-movingZeroAngleCoordinates P w 0|≤C*movingZeroAngleCoordinates P w 5)
    (M:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,|movingZeroAngleCoordinates P w 6+9/4|≤C*movingZeroAngleCoordinates P w 5)
    (P3:Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^3) (𝓝 b ×ˢ atTop) (𝓝 0))
    (P2Q:Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^2*movingZeroAngleCoordinates P w 4) (𝓝 b ×ˢ atTop) (𝓝 0)):
    ∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ atTop) ×ˢ 𝓝[>](0:ℝ),
      AngularPositive (movingAngularPhysicalBackground P v.1) v.2
        (movingAngularTheta P μ κ a v.1) (movingAngularTau P μ κ a v.1):=by
  let l:Filter (X×ℝ):=𝓝 b ×ˢ atTop
  let Filt:=l ×ˢ 𝓝[>](0:ℝ)
  let r:=fun v:(X×ℝ)×ℝ=>movingPhysicalRadius P v.1
  let x:=movingAngularUVFace P μ κ a
  have fr:Tendsto (Prod.fst:(X×ℝ)×ℝ→X×ℝ) Filt l:=tendsto_fst
  have fn:Tendsto (Prod.snd:(X×ℝ)×ℝ→ℝ) Filt (𝓝 (0:ℝ)):=tendsto_snd.mono_right nhdsWithin_le_nhds
  have RT:Tendsto r Filt atTop:=(moving_physical_radius_joint_UV R).comp fr
  have TH:Tendsto (fun v:(X×ℝ)×ℝ=>movingAngularTheta P μ κ a v.1) Filt (𝓝 0):=
    (robinTheta_atTop mp).comp RT
  have UX:Tendsto x Filt (𝓝 angularUVOrigin):=((U.comp fr).prodMk_nhds TH).prodMk_nhds fn
  have RP:∀ᶠ v in Filt,0<r v:=RT.eventually (eventually_gt_atTop 0)
  have RN:∀ᶠ v:(X×ℝ)×ℝ in Filt,0≤uvAngle (x v):=
    (tendsto_snd.eventually (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).mono fun _ h=>h.le
  have Rho:∀ᶠ v in Filt,(x v).1.1 5=(r v)⁻¹^2:=Eventually.of_forall fun _=>rfl
  have small:Tendsto (fun v=>r v*|(x v).1.1 5|) Filt (𝓝 0):=by
    apply (tendsto_inv_atTop_zero.comp RT).congr'
    filter_upwards [RP,Rho] with v rp e
    rw [e,abs_of_nonneg (sq_nonneg _)]
    simp only [Function.comp_apply]
    field_simp [rp.ne'] <;> ring
  have H:=high_angular_UV_positive gp UX RP Rho RN C1 (fr.eventually F) (fr.eventually M) small (P3.comp fr) (P2Q.comp fr)
  have c:Tendsto (fun v:(X×ℝ)×ℝ=>v.1.1) Filt (𝓝 b):=tendsto_fst.comp fr
  filter_upwards [H,RP,RT.eventually (eventually_gt_atTop (a+1)),c.eventually coupling] with v h rp va gv
  have tau: movingAngularTau P μ κ a v.1=-(movingAngularTheta P μ κ a v.1)^2:=
    robinTau_uv_eq rp mp cut va
  rw [tau]
  rw [←moving_angular_UV_face_actual_background P μ κ a v,gv]
  exact h

#print axioms moving_actual_angular_tip_joint_positive
#print axioms moving_actual_angular_UV_joint_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
