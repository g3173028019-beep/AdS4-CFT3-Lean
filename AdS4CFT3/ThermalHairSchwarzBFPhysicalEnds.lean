import AdS4CFT3.ThermalHairSchwarzBFDeformation
import AdS4CFT3.ThermalHairSchwarzPolarGeometry
import AdS4CFT3.ThermalHairPolarFluxRegularTip
import AdS4CFT3.ThermalHairPolarFluxUVScalar

/-!
# A renormalized Dirichlet BF endpoint, not a bare scalar energy condition

At the BF bound a source-free scalar may have a nonzero finite r^(3/2)ϕ.
Its deformed canonical momentum nevertheless tends to zero. We derive
this from the physical strong BF normal, including the log and an
arbitrary positive renormalization scale. The horizon estimates use only
the advanced scalar and its regular first normal from the actual metric
and scalar packet.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
open Set Filter Complex
open scoped Topology

theorem thermal_weight {r : ℝ} (e : 0<r) :
    ((r^(3/2:ℝ):ℝ):ℂ)=(r:ℂ)*sqrtC r := by
  dsimp [sqrtC]
  exact_mod_cast (show r^(3/2:ℝ)=r*Real.sqrt r by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add e,Real.rpow_one])

theorem speed_ratio (R : ℝ) : Tendsto (fun r : ℝ=>(f R r:ℂ)/(r:ℂ)^2) atTop (𝓝 1) := by
  have i:Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  apply (show Tendsto (fun r : ℝ=>1-((r:ℂ)⁻¹)^2-(mass R:ℂ)*((r:ℂ)⁻¹)^3) atTop (𝓝 1) by
    simpa using ((tendsto_const_nhds (x:=(1:ℂ))).sub (i.pow 2)).sub ((i.pow 3).const_mul (mass R:ℂ))).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r er
  dsimp [f];push_cast;field_simp [Complex.ofReal_ne_zero.mpr er] <;> ring

theorem source_free_BF {R μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (mp : 0<μ) {w : ℝ→Cell} {β : ℂ}
    (B : BFPacket (fun r : ℝ=>(Real.log (r/μ):ℂ)) (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)) (fun r=>(f R r:ℂ)) w 0 β) :
    Tendsto (field w) atTop (𝓝 β) ∧ Tendsto (normal (f R) w) atTop (𝓝 0) := by
  let log:=fun r : ℝ=>Real.log (r/μ)
  have l:Tendsto log atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have il:Tendsto (fun r : ℝ=>(log r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp l)
  have nlog:∀ᶠ r in atTop,(log r:ℂ)≠0:=(l.eventually (eventually_ne_atTop (0:ℝ))).mono (fun _ e=>Complex.ofReal_ne_zero.mpr e)
  constructor
  · apply B.response.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
    rw [thermal_weight er];simp [field,sf]
  · apply (show Tendsto (fun r : ℝ=>((f R r:ℂ)/(r:ℂ)^2)*
        (((Real.log (r/μ):ℂ)*(((r^(3/2:ℝ):ℝ):ℂ)*((3/2)*w r 3+w r 4/((r:ℂ)*(f R r:ℂ)))-0))*(log r:ℂ)⁻¹)) atTop (𝓝 0) by
      simpa only [mul_zero] using (speed_ratio R).mul (B.normal.mul il)).congr'
    filter_upwards [eventually_gt_atTop R,nlog] with r er n
    rw [thermal_weight (rp.trans er)]
    dsimp [normal,sp,log] at n ⊢
    field_simp [n,Complex.ofReal_ne_zero.mpr (rp.trans er).ne',Complex.ofReal_ne_zero.mpr (physical_speed rp hot er).ne'] <;> ring

theorem ingoing_decay {R lam : ℝ} (rp : 0<R) {γ z : ℂ} {w : ℝ→Cell} {h : ℝ→ℂ} {a : ℝ→Advanced} {tip : Advanced}
    (A : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w h a tip)
    (ph : Tendsto h (𝓝[>]R) (𝓝 0)) :
    Tendsto (field w) (𝓝[>]R) (𝓝 0) ∧ Tendsto (normal (f R) w) (𝓝[>]R) (𝓝 0) := by
  have r0:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have b:Tendsto sqrtC (𝓝[>]R) (𝓝 (sqrtC R)):=((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto R).mono_left nhdsWithin_le_nhds
  have s0:Tendsto (fun r : ℝ=>(f R r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (horizon_geometry (lam:=lam) rp).1
  have v : Tendsto (fun r=>(a r).matter) (𝓝[>]R) (𝓝 tip.matter):=tendsto_pi_nhds.mp A.regular 1
  have n : Tendsto (fun r=>(a r).normal) (𝓝[>]R) (𝓝 tip.normal):=tendsto_pi_nhds.mp A.regular 3
  have t:Tendsto (fun r=>w r 3) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>h r*(a r).matter) _ _ by simpa only [zero_mul] using ph.mul v).congr'
    filter_upwards [A.state] with r e;rw [e];rfl
  have p:Tendsto (fun r=>w r 4) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>h r*(r:ℂ)^2*((f R r:ℂ)*(a r).normal+z*(a r).matter)) _ _ by
      simpa only [zero_mul] using (ph.mul (r0.pow 2)).mul ((s0.mul n).add (v.const_mul z))).congr'
    filter_upwards [A.state] with r e;rw [e];rfl
  have rr:=Complex.ofReal_ne_zero.mpr rp.ne'
  constructor
  · have j:= (r0.mul b).mul t
    rw [mul_zero] at j
    apply j.congr'
    filter_upwards with r;rfl
  · have j:= (b.div (r0.pow 2) (pow_ne_zero _ rr)).mul (p.add ((((r0.const_mul (3/2:ℂ)).mul s0).mul t)))
    simp only [mul_zero,add_zero] at j
    apply j.congr'
    filter_upwards with r;rfl

#print axioms source_free_BF
#print axioms ingoing_decay
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF
