import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPolarUniform
import AdS4CFT3.HydroElectricRNComplexBallUniformExtension
/-!
# Actual hot incoherent diffusion extends through the special scaling ray

The physical hot polar Robin curve is holomorphic throughout
the open causal half-plane, even at finite-K special
frequencies. Off the limiting positive-real special ratio
B the joint radial limit is locally uniform. A small disk
around B stays entirely in the open causal half-plane
and its boundary avoids B. The genuine maximum modulus
principle on the difference to the diffusive propagator
therefore promotes convergence to the whole disk. No
division by a vanishing formal Darboux factor is needed.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotShearHydro

lemma special_closedBall_openRight {a:ℝ} (ha:0<a):
    closedBall (specialScale a:ℂ) (specialScale a/2)⊆openRight:=by
  intro z Z
  have B:=specialScale_pos ha
  rw [mem_closedBall,dist_eq_norm] at Z
  have E:=Complex.abs_re_le_norm (z-(specialScale a:ℂ))
  have D:=E.trans Z
  simp only [sub_re,ofReal_re] at D
  have H:-(specialScale a/2)≤z.re-specialScale a:=(abs_le.mp D).1
  change 0<z.re
  linarith

lemma special_sphere_off {a:ℝ} (ha:0<a):
    sphere (specialScale a:ℂ) (specialScale a/2)⊆incoherentOffSpecial a:=by
  intro z Z
  have B:=specialScale_pos ha
  refine ⟨open_closed (special_closedBall_openRight ha (sphere_subset_closedBall Z)),?_⟩
  have D:0<specialScale a/2:=by positivity
  exact ne_of_mem_sphere Z D.ne'

lemma scaled_incoherent_holomorphic {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K):
    DifferentiableOn ℂ (scaledIncoherentPolar a K ha.le hot K0) openRight:=by
  let F:=minusFamily a K ha.le hot K0
  have H:MapsTo (fun ell:ℂ=>ell*(K:ℂ)) openRight openRight:=by
    intro ell L
    change 0<(ell*(K:ℂ)).re
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_pos L K0
  have D: DifferentiableOn ℂ (fun ell:ℂ=>F.greenCurve (ell*(K:ℂ))) openRight:=
    F.true_green_holomorphic.comp (differentiable_id.mul_const _).differentiableOn H
  exact D.neg.const_mul _

lemma limiting_incoherent_holomorphic {a:ℝ} (ha:0<a) (hot:a<3):
    DifferentiableOn ℂ (limitingIncoherentPolar a) openRight:=by
  have P:DifferentiableOn ℂ (fun _:ℂ=> -(opticalIncoherentResidue a)) openRight:=
    differentiableOn_const _
  have Q:DifferentiableOn ℂ (fun x:ℂ=>x+(incoherentD a:ℂ)) openRight:=
    differentiableOn_id.add_const _
  exact P.div Q (fun ell L=>incoherent_den_nonzero ha hot (open_closed L))

theorem actual_hot_incoherent_uniform_special_disk {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)):
    TendstoUniformlyOn (fun i=>scaledIncoherentPolar a (K i) ha.le hot (Kpos i))
      (limitingIncoherentPolar a) l (closedBall (specialScale a:ℂ) (specialScale a/2)):=by
  have B:=specialScale_pos ha
  have rad:0<specialScale a/2:=by positivity
  have T:=actual_hot_incoherent_uniform_compact ha hot Kpos KL
    (isCompact_sphere (specialScale a:ℂ) (specialScale a/2)) (special_sphere_off ha)
  exact complex_uniform_on_ball_of_sphere rad
    (fun i=>(scaled_incoherent_holomorphic ha hot (Kpos i)).diffContOnCl_ball (special_closedBall_openRight ha))
    ((limiting_incoherent_holomorphic ha hot).diffContOnCl_ball (special_closedBall_openRight ha)) T

theorem actual_hot_incoherent_special_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0))
    {ell:ι→ℂ} (EL:Tendsto ell l (𝓝 (specialScale a:ℂ))):
    Tendsto (fun i=>scaledIncoherentPolar a (K i) ha.le hot (Kpos i) (ell i)) l
      (𝓝 (limitingIncoherentPolar a (specialScale a:ℂ))) :=by
  let F:=fun i=>scaledIncoherentPolar a (K i) ha.le hot (Kpos i)
  let g:=limitingIncoherentPolar a
  let C:=closedBall (specialScale a:ℂ) (specialScale a/2)
  have b0:=specialScale_pos ha
  have h0:0<specialScale a/2:=by positivity
  have U:TendstoUniformlyOn F g l C:=actual_hot_incoherent_uniform_special_disk ha hot Kpos KL
  have E:∀ᶠ i in l,ell i∈C:=EL.eventually (mem_of_superset (Metric.ball_mem_nhds _ h0) ball_subset_closedBall)
  have D:Tendsto (fun i=>F i (ell i)-g (ell i)) l (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε ep
    rw [Metric.tendstoUniformlyOn_iff] at U
    filter_upwards [E,U ε ep] with i Ei Hi
    have H:=Hi (ell i) Ei
    rw [dist_comm,dist_eq_norm] at H
    simpa only [dist_zero_right] using H
  have G:Tendsto (fun i=>g (ell i)) l (𝓝 (g (specialScale a:ℂ))):=
    (limiting_incoherent_continuousAt ha hot (ell:=(specialScale a:ℂ)) (by change 0≤(specialScale a:ℂ).re;simpa only [ofReal_re] using b0.le)).tendsto.comp EL
  simpa only [sub_add_cancel,zero_add] using D.add G

theorem actual_hot_incoherent_diffusion_all_ratios {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    {a:ℝ} (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ} {ell:ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (Lc:ell∈closedRight):
    Tendsto (fun i=>(K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)) l
      (𝓝 (-(opticalIncoherentResidue a)/(ell+(incoherentD a:ℂ)))):=by
  by_cases E:ell=(specialScale a:ℂ)
  · rw [E] at ratio ⊢
    have T:=actual_hot_incoherent_special_limit ha hot Kpos KL ratio
    apply T.congr'
    exact Eventually.of_forall (fun i=>by
      change (K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) ((s i/(K i:ℂ))*(K i:ℂ))=
        (K i:ℂ)*trueHotPolarMinusTrace a (K i) ha.le hot (Kpos i) (s i)
      rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Kpos i).ne')])
  · exact actual_hot_incoherent_polar_diffusion ha hot Kpos KL SL S ratio Lc E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
