import AdS4CFT3.ThermalHairPolarDynamicIngoingEnergy
import AdS4CFT3.ThermalHairPolarDynamicFullUVEnd
import AdS4CFT3.ThermalHairPolarDynamicReducedPhysicalFlow
import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil

/-!
# Imaginary-energy ends of the actual frequency-adjusted physical wave

At the horizon the incoming phase vanishes and both entries of the
spectral momentum shift have finite limits. At infinity the full
renormalized complex energy vanishes for Dirichlet sources. The
two real BF completion terms have zero imaginary part, so this
implies the zero imaginary flux of the actual reduced phase at both
ends, as required for off-axis exclusion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem horizon_frequency_shift_limits {R:ℝ} {d s Z p:ℝ→ℂ} {D k p₀ γ lam:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (tn:total R D 0 k p₀ γ lam≠0) (en:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>freqCross r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (freqCross R D 0 k p₀ γ lam)) ∧
    Tendsto (fun r:ℝ=>freqDiagonal r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (freqDiagonal R D 0 k p₀ γ lam)):=by
  have h:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
    (Complex.continuous_ofReal.tendsto R).mono_left nhdsWithin_le_nhds
  have E:Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) (𝓝[>]R)
      (𝓝 (ell R D 0 k lam)):=by
    unfold ell;exact ((h.mul Zz).sub (sz.const_mul 2)).add (dz.const_mul lam)
  have T:Tendsto (fun r:ℝ=>total r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R)
      (𝓝 (total R D 0 k p₀ γ lam)):=by
    unfold total
    have j:=E.add ((((h.pow 2).mul (pz.pow 2)).mul sz).const_mul (2*γ))
    convert j using 1 <;> first | (funext r;ring) | ring
  constructor
  · unfold freqCross
    have J:=((pz.mul (h.pow 3)).const_mul (4*γ)).div T tn
    convert J using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · unfold freqDiagonal
    have J:=(((dz.mul (pz.pow 2)).mul (h.pow 3)).const_mul (-4*γ*lam)).div (T.mul E) (mul_ne_zero tn en)
    convert J using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring

theorem reduced_phase_horizon_zero {R:ℝ} {d s Z p b:ℝ→ℂ} {D k p₀ γ lam z:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (tn:total R D 0 k p₀ γ lam≠0) (en:ell R D 0 k lam≠0)
    {w:ℝ→Cell} (H:∀i,Tendsto (fun r=>phaseCurve d s Z p b γ lam z w r i) (𝓝[>]R) (𝓝 0))
    (Tn:∀ᶠ r : ℝ in 𝓝[>]R,total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (En:∀ᶠ r : ℝ in 𝓝[>]R,ell r (d r) (s r) (Z r) lam≠0):
    ∀i,Tendsto (fun r=>reducedCanonicalCurve d s Z p b γ lam z w r i) (𝓝[>]R) (𝓝 0):=by
  obtain ⟨C,D₀⟩:=horizon_frequency_shift_limits dz sz Zz pz tn en
  let U:=phaseCurve d s Z p b γ lam z w
  have J (i:Fin 4):Tendsto (fun r:ℝ=>freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z (U r) i)
      (𝓝[>]R) (𝓝 0):=by
    have casesi:i=0∨i=1∨i=2∨i=3:=by fin_cases i <;> simp
    rcases casesi with rfl|rfl|rfl|rfl
    · simpa only [freqAdjustedPhase,phasePack_zero] using H 0
    · simpa only [freqAdjustedPhase,phasePack_one] using H 1
    · simp only [freqAdjustedPhase,phasePack_two]
      simpa [U] using (H 2).add ((((D₀.mul (H 0)).sub (C.mul (H 1)))).const_mul (z^2))
    · simp only [freqAdjustedPhase,phasePack_three]
      have j:=(H 3).sub ((C.const_mul (z^2)).mul (H 0))
      simpa [U] using j
  intro i
  apply (J i).congr'
  filter_upwards [Tn,En] with r a b'
  rw [reduced_curve_is_shifted_phase a b']

theorem zero_components_imaginary_energy {a:Filter ℝ} {v:ℝ→PhaseCell}
    (H:∀i,Tendsto (fun r=>v r i) a (𝓝 0)):
    Tendsto (fun r=>imaginaryEnergy (canonicalRead (v r))) a (𝓝 0):=by
  have x:Tendsto (fun r=>conj (v r 0)) a (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp (H 0)
  have y:Tendsto (fun r=>conj (v r 1)) a (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp (H 1)
  have J:= (x.mul (H 2)).add (y.mul (H 3))
  simpa [imaginaryEnergy,canonicalRead,Function.comp_def] using
    Complex.continuous_im.continuousAt.tendsto.comp J

theorem BF_grav_shift_real (r d s Z lam:ℝ):
    conj (bfGravShift r d s Z lam)=bfGravShift r d s Z lam:=by
  simp only [bfGravShift,ell,map_mul,map_add,map_sub,map_neg,map_pow,map_div₀,map_ofNat,Complex.conj_ofReal]

theorem real_additive_pair_im_zero {a:ℂ} (A:conj a=a) (x:ℂ):
    (conj x*(a*x)).im=0:=by
  have b:((a.re:ℝ):ℂ)=a:=Complex.conj_eq_iff_re.mp A
  rw [←b]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem physical_UV_pair_imaginary_exact (r d s Z p b γ lam:ℝ) (z:ℂ) (u:Quad):
    (fullUVScalarPair r d s Z p b γ lam z u).im=
      imaginaryEnergy (canonicalRead (freqAdjustedPhase r d s Z p γ lam z
        (encode r d s Z p b γ lam z u))):=by
  unfold fullUVScalarPair imaginaryEnergy canonicalRead freqAdjustedPhase encode
  simp only [phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
  have a:=real_additive_pair_im_zero (BF_grav_shift_real r d s Z lam) u.grav
  have b':conj (3*(γ:ℂ)*(r:ℂ)*(s:ℂ))=3*(γ:ℂ)*(r:ℂ)*(s:ℂ):=by
    simp only [map_mul,map_ofNat,Complex.conj_ofReal]
  have c:=real_additive_pair_im_zero b' u.scalar
  simp only [mul_add,mul_sub,Complex.add_im,Complex.sub_im] at *
  linear_combination a+c

theorem reduced_dirichlet_uv_imaginary_zero {d s Z p b:ℝ→ℝ} {γ lam:ℝ} {z h j β:ℂ}
    {log weight:ℝ→ℂ} (G:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (L:BoundaryWeight log weight) (ln:(lam:ℂ)+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w 0 β)
    (sn:∀ᶠ r in atTop,(s r:ℂ)≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    (Tn:∀ᶠ r : ℝ in atTop,total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (En:∀ᶠ r : ℝ in atTop,ell r (d r) (s r) (Z r) lam≠0):
    Tendsto (fun r:ℝ=>imaginaryEnergy (canonicalRead
      (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r)))
      atTop (𝓝 0):=by
  let Q:=fun r:ℝ=>fullUVScalarPair r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))
  have H:Tendsto Q atTop (𝓝 0):=actual_full_uv_pair_zero (γ:=(γ:ℂ)) G L ln zn M BF sn B
  have HI:Tendsto (fun r=> (Q r).im) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.zero_im] using (Complex.continuous_im.tendsto (0:ℂ)).comp H
  apply HI.congr'
  filter_upwards [Tn,En] with r tn en
  have e:=physical_UV_pair_imaginary_exact r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))
  have j:=reduced_curve_is_shifted_phase (d:=realLift d) (s:=realLift s) (Z:=realLift Z) (p:=realLift p)
    (b:=realLift b) (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=z) (w:=w) tn en
  have j':imaginaryEnergy (canonicalRead (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r))=
      imaginaryEnergy (canonicalRead (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
        (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))))) :=
    congrArg (fun x=>imaginaryEnergy (canonicalRead x)) j
  exact e.trans j'.symm

#print axioms reduced_phase_horizon_zero
#print axioms reduced_dirichlet_uv_imaginary_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
