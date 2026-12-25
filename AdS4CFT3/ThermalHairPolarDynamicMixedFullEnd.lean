import AdS4CFT3.ThermalHairPolarDynamicMixedScalarEnd
import AdS4CFT3.ThermalHairPolarDynamicReducedEndEnergy

/-!
# Full coupled mixed BF Robin imaginary boundary value

The nonnormalizable BF logarithm is kept. The gravitational and mixed
frequency-shift terms vanish with the established logarithm-to-power
margin. The scalar term leaves exactly 2γ Im(conj β α); at real Robin
coupling this is zero. This supplies the same spectral-reality boundary
condition as Dirichlet, but for the physically important mixed family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

theorem mixed_grav_pair_zero {d s Z p b log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {γ lam z h j α β:ℂ} (ln:lam+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w α β)
    (sn:∀ᶠ r in atTop,s r≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*b r) atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>conj (read r (s r) (p r) z (w r)).grav*
      gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))) atTop (𝓝 0):=by
  have X:=uv_grav_coordinate G zn M
  have A:=mixed_BF_grav_momentum_zero (γ:=γ) G L ln M BF sn B
  have H: Tendsto (fun r:ℝ=>conj (read r (s r) (p r) z (w r)).grav) atTop (𝓝 (conj (-h/2-j/(2*z)))):=
    Complex.continuous_conj.continuousAt.tendsto.comp X
  simpa using H.mul A

theorem mixed_frequency_cross_products {d s Z p log weight:ℝ→ℂ} (G:MetricInfinity d s Z p)
    (L:LogBoundaryWeight log weight) {γ lam z h j α β:ℂ} (ln:lam+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight s w α β):
    let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
    Tendsto (fun r:ℝ=>conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)
      atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar)
      atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)
      atTop (𝓝 0):=by
  dsimp only
  let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have X:=uv_grav_coordinate G zn M
  have W:=mixed_BF_coordinate_decay G L M BF
  obtain ⟨C,D⟩:=uv_frequency_shift_limits (γ:=γ) G ln
  have Xc:Tendsto (fun r:ℝ=>conj (u r).grav) atTop (𝓝 (conj (-h/2-j/(2*z)))):=
    Complex.continuous_conj.continuousAt.tendsto.comp X
  have Wc:Tendsto (fun r:ℝ=>(r:ℂ)*conj (u r).scalar) atTop (𝓝 0):=by
    simpa [Function.comp_def,u] using Complex.continuous_conj.continuousAt.tendsto.comp W
  refine ⟨?_,?_,?_⟩
  · simpa using (Xc.mul D).mul X
  · apply (show Tendsto (fun r:ℝ=>conj (u r).grav*
        (freqCross r (d r) (s r) (Z r) (p r) γ lam/(r:ℂ))*((r:ℂ)*(u r).scalar))
        atTop (𝓝 0) by simpa [u] using (Xc.mul C).mul W).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn];dsimp only [u];ring
  · apply (show Tendsto (fun r:ℝ=>((r:ℂ)*conj (u r).scalar)*
        (freqCross r (d r) (s r) (Z r) (p r) γ lam/(r:ℂ))*(u r).grav)
        atTop (𝓝 0) by simpa [u] using (Wc.mul C).mul X).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn];dsimp only [u];ring

theorem mixed_full_UV_imaginary_value {d s Z p b:ℝ→ℝ} {γ lam:ℝ} {z h j α β:ℂ}
    {log weight:ℝ→ℂ} (G:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (L:LogBoundaryWeight log weight) (ln:(lam:ℂ)+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w α β)
    (sn:∀ᶠ r in atTop,(s r:ℂ)≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    (Tn:∀ᶠ r:ℝ in atTop,total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (En:∀ᶠ r:ℝ in atTop,ell r (d r) (s r) (Z r) lam≠0):
    Tendsto (fun r:ℝ=>imaginaryEnergy (canonicalRead
      (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r)))
      atTop (𝓝 (2*γ*(conj β*α).im)):=by
  let u:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have A:=mixed_grav_pair_zero (γ:=(γ:ℂ)) G L ln zn M BF sn B
  have S:=mixed_scalar_physical_imaginary_end (γ:=γ) G L ln M BF sn B
  obtain ⟨D,C,E⟩:=mixed_frequency_cross_products (γ:=(γ:ℂ)) G L ln zn M BF
  have J:=((D.sub C).sub E).const_mul (z^2)
  have Q:Tendsto (fun r:ℝ=>(z^2*(conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav-
      conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar-
      conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)).im)
      atTop (𝓝 0):=by
    have h:Tendsto (fun r:ℝ=>z^2*(conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav-
      conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar-
      conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav))
      atTop (𝓝 0):=by simpa [u,realLift] using J
    simpa only [Function.comp_def,Complex.zero_im] using (Complex.continuous_im.tendsto (0:ℂ)).comp h
  have G0:Tendsto (fun r:ℝ=>(conj (u r).grav*gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)).im)
      atTop (𝓝 0):=by
    have h:Tendsto (fun r:ℝ=>conj (u r).grav*gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r))
      atTop (𝓝 0):=A
    simpa only [Function.comp_def,Complex.zero_im] using (Complex.continuous_im.tendsto (0:ℂ)).comp h
  apply (show Tendsto (fun r:ℝ=>(conj (u r).grav*gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)).im+
    (conj (u r).scalar*scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)).im+
    (z^2*(conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav-
      conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar-
      conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)).im)
      atTop (𝓝 (2*γ*(conj β*α).im)) by simpa [u] using (G0.add S).add Q).congr'
  filter_upwards [Tn,En] with r tn en
  have j:=reduced_curve_is_shifted_phase (d:=realLift d) (s:=realLift s) (Z:=realLift Z) (p:=realLift p)
    (b:=realLift b) (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=z) (w:=w) tn en
  have e':imaginaryEnergy (canonicalRead (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r))=
      imaginaryEnergy (canonicalRead (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
        (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)))):=
    congrArg (fun x=>imaginaryEnergy (canonicalRead x)) j
  rw [e']
  have e:conj (u r).grav*gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)+
    conj (u r).scalar*scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)+
    z^2*(conj (u r).grav*freqDiagonal r (d r) (s r) (Z r) (p r) γ lam*(u r).grav-
      conj (u r).grav*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).scalar-
      conj (u r).scalar*freqCross r (d r) (s r) (Z r) (p r) γ lam*(u r).grav)=
    (conj (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
      (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)) 0)*
      freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)) 2+
    conj (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
      (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)) 1)*
      freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (u r)) 3):=by
    simp only [freqAdjustedPhase,encode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
    ring
  have H:=congrArg Complex.im e
  rw [Complex.add_im,Complex.add_im] at H
  exact H

#print axioms mixed_full_UV_imaginary_value
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
