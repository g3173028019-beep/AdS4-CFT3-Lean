import AdS4CFT3.ThermalHairPolarDynamicHighAngularUVMixedLimit
import AdS4CFT3.ThermalHairPolarDynamicHighAngularGlue

/-!
# Physical compactified AdS end jointly in radius and inverse harmonic

The angular UV coordinates are the genuine compactified
background at reference harmonic zero; this is only a
coordinate choice for the background, not a zero-harmonic
perturbation. The inverse harmonic varies independently.
The actual Robin cutoff has τ=−θ² on the UV tail, so the
joint positive-matrix theorem applies to the original
running shifted potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

theorem physical_uv_coordinate_reangle (d s Z p b M:ℝ→ℝ) (g l r:ℝ) (i:Fin 7):
    physicalCoordinates d s Z p b M g 0 r i=
      if i=2 then physicalCoordinates d s Z p b M g l r 2-l*physicalCoordinates d s Z p b M g l r 0
      else physicalCoordinates d s Z p b M g l r i:=by
  fin_cases i <;> simp [physicalCoordinates,physicalPath,physicalData,toCoordinates,ellR] <;> ring

theorem physical_zero_angle_uv_limit {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)):
    Tendsto (physicalCoordinates d s Z p b M g 0) atTop (𝓝 (uvOrigin 0)):=by
  have J:=tendsto_pi_nhds.mp H.uv
  rw [tendsto_pi_nhds]
  intro i
  simp_rw [physical_uv_coordinate_reangle d s Z p b M g l]
  fin_cases i
  · simpa [uvOrigin] using J 0
  · simpa [uvOrigin] using J 1
  · have q: Tendsto (fun r=>physicalCoordinates d s Z p b M g l r 2-
        l*physicalCoordinates d s Z p b M g l r 0) atTop (𝓝 (2:ℝ)):=by
      convert (J 2).sub ((J 0).const_mul l) using 1
      simp [uvOrigin]
    simpa [uvOrigin] using q
  · simpa [uvOrigin] using J 3
  · simpa [uvOrigin] using J 4
  · simpa [uvOrigin] using J 5
  · simpa [uvOrigin] using J 6

def actualAngularUVCoordinates (d s Z p b M:ℝ→ℝ) (g:ℝ) (theta:ℝ→ℝ)
    (v:ℝ×ℝ):AngularFaceCoordinates:=((physicalCoordinates d s Z p b M g 0 v.1,theta v.1),v.2)

theorem actual_uv_angular_background (d s Z p b M:ℝ→ℝ) (g:ℝ)
    (theta:ℝ→ℝ) (v:ℝ×ℝ):
    uvBackground g (actualAngularUVCoordinates d s Z p b M g theta v)=
      physicalBackground d s Z p b M g v.1:=by
  have a:=physical_background_from_fixed d s Z p b M g 0 v.1
  unfold fromFixedCoordinates at a
  simpa only [uvBackground,actualAngularUVCoordinates,zero_mul,sub_zero] using a

theorem actual_angular_uv_positive
    {R g l μ κ a:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r):
    ∀ᶠ v:ℝ×ℝ in atTop ×ˢ 𝓝[>] (0:ℝ),
      AngularPositive (physicalBackground d s Z p b M g v.1) v.2
        (robinTheta μ κ a v.1) (robinTau μ κ a v.1):=by
  let Filt:=atTop (α:=ℝ) ×ˢ 𝓝[>] (0:ℝ)
  let th:=robinTheta μ κ a
  let x:=actualAngularUVCoordinates d s Z p b M g th
  have FR:Tendsto (Prod.fst:ℝ×ℝ→ℝ) Filt atTop:=tendsto_fst
  have FN:Tendsto (Prod.snd:ℝ×ℝ→ℝ) Filt (𝓝 (0:ℝ)):=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have TH:Tendsto th atTop (𝓝 0):=robinTheta_atTop mp
  have X:Tendsto x Filt (𝓝 angularUVOrigin):=
    (((physical_zero_angle_uv_limit H).comp FR).prodMk_nhds (TH.comp FR)).prodMk_nhds FN
  have RP:∀ᶠ v:ℝ×ℝ in Filt,0<v.1:=FR.eventually (eventually_gt_atTop 0)
  have RN:∀ᶠ v:ℝ×ℝ in Filt,0≤uvAngle (x v):=
    (tendsto_snd.eventually (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).mono fun _ h=>h.le
  have Rho:∀ᶠ v in Filt,(x v).1.1 5=(v.1)⁻¹^2:=by
    filter_upwards with v
    rfl
  have small:Tendsto (fun v=>v.1*|(x v).1.1 5|) Filt (𝓝 0):=by
    apply ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp FR).congr'
    filter_upwards [RP,Rho] with v rp e
    rw [e,abs_of_nonneg (sq_nonneg _)]
    change v.1⁻¹=v.1*(v.1⁻¹)^2
    field_simp [rp.ne'] <;> ring
  have P3:Tendsto (fun v=>v.1*((x v).1.1 3)^3) Filt (𝓝 0):=by
    apply (H.cubicP.comp FR).congr'
    filter_upwards with v
    rfl
  have P2Q:Tendsto (fun v=>v.1*((x v).1.1 3)^2*(x v).1.1 4) Filt (𝓝 0):=by
    apply (H.cubicPQ.comp FR).congr'
    filter_upwards with v
    rfl
  obtain ⟨C,C1,CF,CM⟩:=H.transverse
  have F:∀ᶠ v in Filt,|(x v).1.1 1-(x v).1.1 0|≤C*(x v).1.1 5:=FR.eventually CF
  have M':∀ᶠ v in Filt,|(x v).1.1 6+9/4|≤C*(x v).1.1 5:=FR.eventually CM
  have U:=high_angular_UV_positive gp X RP Rho RN C1 F M' small P3 P2Q
  filter_upwards [U,RP,FR.eventually (eventually_gt_atTop (a+1))] with v h rp vr
  have tau:robinTau μ κ a v.1=-(th v.1)^2:=robinTau_uv_eq rp mp cut vr
  rw [tau]
  rw [←actual_uv_angular_background d s Z p b M g th v]
  exact h

#print axioms actual_angular_uv_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
