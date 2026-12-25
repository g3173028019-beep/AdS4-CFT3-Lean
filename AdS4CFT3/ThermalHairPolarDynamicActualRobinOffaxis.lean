import AdS4CFT3.ThermalHairPolarDynamicRobinImaginaryEndLimit
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth

/-!
# Original real Robin coupled polar off-axis exclusion

A complex growing mode with nonzero imaginary frequency
has Im(z²)≠0. The real symmetric physical pencil has a
positive spectral Gram weight, so its imaginary canonical
energy cannot vanish at both physical ends unless the
entire original five-field mode vanishes. This argument
does not require positivity of the zero-frequency
potential or a large-angular assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}

theorem actual_robin_offaxis_growth_exclusion
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    {μ κ:ℝ} (mp:0<μ) {z:ℂ} (zr:0<z.re) (zi:z.im≠0) {w:ℝ→Cell}
    (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z w)
    (ir:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0))
    (MT:∃h j:ℂ,MetricTrace z w 0 h j)
    (BF:∃α:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α ((κ:ℂ)*α)):
    ∀r>R,w r=0:=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let A:=fun r=>compactReference (q r) r
  let K:=fun r=>compactWeight (q r) r
  let u:=actualReducedPhase d s Z p b g l z w
  let v:=fun r:ℝ=>read r (s r) (p r) z (w r)
  obtain ⟨h,j,MT⟩:=MT
  obtain ⟨α,BF⟩:=BF
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zr;exact (lt_irrefl _ zr)
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  have off:(z^2).im≠0:=by simpa only [Complex.sub_im,Complex.one_im,sub_zero] using squared_growth_offaxis zr zi
  have Wp(r:ℝ)(hr:R<r):0<(K r).a∧0<(K r).b-(K r).c^2/(K r).a:=by
    obtain ⟨a,b⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    -- The actual chart q agrees pointwise with the compact coordinates.
    refine ⟨a,?_⟩
    change 0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    rw [b]
    have rho:0≤(q r).rho:=sq_nonneg _
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have l0:0<(q r).lam:=lp
    positivity
  have Kp(r:ℝ)(hr:R<r):0<(A r).k11∧0<(A r).k22-(A r).k12^2/(A r).k11:=by
    obtain ⟨a,b⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    change 0<(compactReference (q r) r).k22-(compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    rw [b]
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have rp:0<r:=H.radius.trans hr
    positivity
  have src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (v r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)):=by
    apply BF.response.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data,show rawBFValue (q r) r (v r)=fieldX dynBFWeight w r from
      (actual_robin_raw_trace_readout r z w (G.background.radius.trans hr).ne').1]
    rfl
  have normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (v r)-α)) atTop (𝓝 0):=by
    apply BF.normal.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data,show rawBFNormal (q r) r (v r)=fieldN dynBFWeight (realLift s) w r from
      (actual_robin_raw_trace_readout r z w (G.background.radius.trans hr).ne').2]
    rfl
  have area:Tendsto (fun r:ℝ=>(r:ℂ)*(v r).area) atTop (𝓝 (-h/2)):=by
    simpa [v,read] using MT.size
  have geom:Tendsto (fun r=>(v r).grav) atTop (𝓝 (-h/2-j/(2*z))):=uv_grav_coordinate U zn MT
  have rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2:=Eventually.of_forall (fun r=>rfl)
  have UV:=original_Robin_imaginary_uv_zero (a:=0) (z:=z) gp.ne' lp.ne' l2 mp H.uv rho bg src normal geom area
  have uv:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 0):=by
    apply UV.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data,actual_robin_original_canonical_eq r z w (G.background.radius.trans hr).ne']
  have xh:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0):=ir 0
  have yh:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0):=ir 1
  have ph:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0):=ir 2
  have qh:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0):=ir 3
  have ih:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0):=by
    have X:=((Complex.continuous_conj.continuousAt.tendsto.comp xh).mul ph)
    have Y:=((Complex.continuous_conj.continuousAt.tendsto.comp yh).mul qh)
    simpa only [imaginaryEnergy,Function.comp_def,mul_zero,zero_add,Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp (X.add Y)
  exact original_mode_zero_of_canonical_zero G gp lp dn zn W
    (pencil_offaxis_exclusion P off Wp Kp ih uv)

#print axioms actual_robin_offaxis_growth_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
