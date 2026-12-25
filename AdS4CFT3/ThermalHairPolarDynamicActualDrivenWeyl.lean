import AdS4CFT3.ThermalHairPolarDynamicOriginalDrivenImaginaryUV
import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth
import AdS4CFT3.ThermalHairPolarDynamicDrivenPencilReality

/-!
# Actual finite-hair scalar Weyl response at zero metric source

A driven genuine polar Einstein–KG mode with unit BF
logarithmic scalar source has signed imaginary response
opposite to Im z for Re z>0. At real z the scalar response
is real. The theorem uses the actual constrained five
fields and true physical BF normal, not an assumed scalar
probe resolvent or a prescribed analytic determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex ComplexConjugate
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}

theorem actual_driven_imaginary_UV
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    {μ:ℝ} (mp:0<μ) {z:ℂ} (zn:z≠0) {w:ℝ→Cell} {α β h j:ℂ}
    (MT:MetricTrace z w 0 h j) (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α β):
    Tendsto (fun r=>imaginaryEnergy (actualReducedPhase d s Z p b g l z w r))
      atTop (𝓝 (2*g*(conj β*α).im)):=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let v:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (v r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β):=by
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
  have UV:=original_driven_imaginary_uv_limit (z:=z) gp.ne' lp.ne' l2 mp H.uv rho bg src normal geom area
  apply UV.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  rw [physical_normalized_data,actual_robin_original_canonical_eq r z w (G.background.radius.trans hr).ne']

theorem actual_positive_spectral_blocks {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)):
    (∀r>R,let K:=compactWeight (physicalPath d s Z p b M g l r) r
      0<K.a∧0<K.b-K.c^2/K.a) ∧
    (∀r>R,let A:=compactReference (physicalPath d s Z p b M g l r) r
      0<A.k11∧0<A.k22-A.k12^2/A.k11):=by
  let q:=physicalPath d s Z p b M g l
  constructor
  · intro r hr
    change 0<(compactWeight (q r) r).a∧0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    obtain ⟨a,b⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    rw [b]
    have rho:0≤(q r).rho:=sq_nonneg _
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have l0:0<(q r).lam:=lp
    positivity
  · intro r hr
    change 0<(compactReference (q r) r).k11∧0<(compactReference (q r) r).k22-
      (compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    obtain ⟨a,b⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a,?_⟩
    rw [b]
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have rp:0<r:=H.radius.trans hr
    positivity

theorem actual_incoming_imaginary_zero {u:ℝ→Canonical}
    (x:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0))
    (y:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0))
    (p:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0))
    (q:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0)):
    Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0):=by
  have X:=((Complex.continuous_conj.continuousAt.tendsto.comp x).mul p)
  have Y:=((Complex.continuous_conj.continuousAt.tendsto.comp y).mul q)
  simpa only [imaginaryEnergy,Function.comp_def,map_zero,mul_zero,zero_add,Complex.zero_im] using
    Complex.continuous_im.continuousAt.tendsto.comp (X.add Y)

theorem nontrivial_unit_BF_mode
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (gp:0<g) (lp:0<l) (dn:∀r>R,d r≠0) {μ:ℝ} (mp:0<μ)
    {z:ℂ} (zn:z≠0) {w:ℝ→Cell} {β:ℂ}
    (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z w)
    (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 1 β):
    ∃r>R,let u:=actualReducedPhase d s Z p b g l z w r
      ¬(u.x=0∧u.y=0∧u.p=0∧u.q=0):=by
  by_contra! bad
  have Z:=original_mode_zero_of_canonical_zero G gp lp dn zn W bad
  have S:=BF_weighted_value_over_log mp BF.response
  have D:Tendsto (fun r=>fieldX dynBFWeight w r/(Real.log (r/μ):ℂ)) atTop (𝓝 (0:ℂ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    simp [fieldX,Z r hr]
  have E:Tendsto (fun r=>fieldX dynBFWeight w r/(Real.log (r/μ):ℂ)) atTop (𝓝 (1:ℂ)):=S
  exact one_ne_zero (tendsto_nhds_unique E D)

theorem actual_unit_BF_weyl_sign
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bg:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    {μ:ℝ} (mp:0<μ) {z β h j:ℂ} (zr:0<z.re) {w:ℝ→Cell}
    (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z w)
    (ir:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0))
    (MT:MetricTrace z w 0 h j) (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 1 β):
    (z.im=0→β.im=0) ∧ (z.im≠0→z.im*β.im<0):=by
  let u:=actualReducedPhase d s Z p b g l z w
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zr;exact lt_irrefl _ zr
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  obtain ⟨Wp,Kp⟩:=actual_positive_spectral_blocks gp lp H
  have I:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0):=
    actual_incoming_imaginary_zero (ir 0) (ir 1) (ir 2) (ir 3)
  have UV0:=actual_driven_imaginary_UV G gp lp H U bg mp zn MT BF
  have UV:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 (-2*g*β.im)):=by
    have e:2*g*(conj β*(1:ℂ)).im= -2*g*β.im:=by rw [mul_one,Complex.conj_im];ring
    simpa only [e] using UV0
  refine ⟨?_,?_⟩
  · intro zi
    have q0:(z^2).im=0:=by rw [pow_two,Complex.mul_im,zi];ring
    have e:=driven_real_pencil_boundary_zero P q0 I UV
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) gp.ne')
  · intro zi
    have qn:(z^2).im≠0:=by simpa only [Complex.sub_im,Complex.one_im,sub_zero] using squared_growth_offaxis zr zi
    have N:=nontrivial_unit_BF_mode G gp lp dn mp zn W BF
    exact driven_weyl_imaginary_sign gp zr (driven_pencil_boundary_sign P qn Wp Kp I UV N)

#print axioms actual_unit_BF_weyl_sign
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
