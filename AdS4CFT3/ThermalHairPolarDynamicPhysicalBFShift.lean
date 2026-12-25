import AdS4CFT3.ThermalHairPolarDynamicReducedEndEnergy
import AdS4CFT3.ThermalHairPolarDynamicSymmetricEnergyShift

/-!
# The actual BF S-deformation in the frequency-reduced chart

The frequency-removing mixed shift is already incorporated in the
reduced phase. The remaining diagonal shift is the vacuum-normalized
gravitational term and scalar BF density counterterm. It is a real
differentiable physical path and its exact UV energy coincides with
the previously derived full boundary pairing. These are the data
for real-growth spectral energy estimates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

def physicalBFShift (d s Z:ℝ→ℝ) (γ lam:ℝ) (r:ℝ):SymShift:=
  ⟨-lam^2*(lam+2)/(r*(ellR r (d r) (s r) (Z r) lam)^2),0,3*γ*r*s r⟩

theorem BF_shift_grav_cast (d s Z:ℝ→ℝ) (γ lam r:ℝ):
    ((physicalBFShift d s Z γ lam r).a:ℂ)=bfGravShift r (d r) (s r) (Z r) lam:=by
  dsimp [physicalBFShift,bfGravShift,ell,ellR];push_cast;rfl

theorem physical_BF_shift_pair_exact (d s Z p b:ℝ→ℝ) (γ lam r:ℝ) (z:ℂ) (u:Quad):
    pairEnergy (fullShift (physicalBFShift d s Z γ lam r)
      (canonicalRead (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
        (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z u))))=
      (fullUVScalarPair r (d r) (s r) (Z r) (p r) (b r) γ lam z u).re:=by
  unfold pairEnergy fullShift canonicalRead freqAdjustedPhase encode fullUVScalarPair
  simp only [phasePack_zero,phasePack_one,phasePack_two,phasePack_three,BF_shift_grav_cast]
  simp only [physicalBFShift,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero,zero_mul,add_zero]
  apply congrArg Complex.re
  ring

theorem physical_BF_shift_smooth {R:ℝ} {d s Z p b:ℝ→ℝ} {γ lam:ℝ}
    (rp:0<R)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (ep:∀r>R,ellR r (d r) (s r) (Z r) lam≠0):
    ShiftSmooth R (physicalBFShift d s Z γ lam):=by
  have d' (r:ℝ) (hr:R<r):DifferentiableAt ℝ d r:=by
    simpa [realLift,Function.comp_def] using Complex.reCLM.differentiableAt.comp r (S.lapse r hr)
  have s' (r:ℝ) (hr:R<r):DifferentiableAt ℝ s r:=by
    simpa [realLift,Function.comp_def] using Complex.reCLM.differentiableAt.comp r (S.speed r hr)
  have Z' (r:ℝ) (hr:R<r):DifferentiableAt ℝ Z r:=by
    simpa [realLift,Function.comp_def] using Complex.reCLM.differentiableAt.comp r (S.redshift r hr)
  constructor
  · intro r hr
    have rd:=d' r hr;have rs:=s' r hr;have rz:=Z' r hr
    have L:DifferentiableAt ℝ (fun t:ℝ=>ellR t (d t) (s t) (Z t) lam) r:=by
      unfold ellR;fun_prop
    change DifferentiableAt ℝ (fun t:ℝ=> -lam^2*(lam+2)/(t*(ellR t (d t) (s t) (Z t) lam)^2)) r
    have X:DifferentiableAt ℝ (fun t:ℝ=>t) r:=differentiableAt_id
    have Y:DifferentiableAt ℝ (fun t:ℝ=>t*(ellR t (d t) (s t) (Z t) lam)^2) r:=X.mul (L.pow 2)
    exact (differentiableAt_const _).div Y (mul_ne_zero (rp.trans hr).ne' (pow_ne_zero 2 (ep r hr)))
  · intro r hr;exact differentiableAt_const _
  · intro r hr
    have rs:=s' r hr
    dsimp [physicalBFShift];fun_prop

theorem physical_BF_real_UV_zero {R:ℝ} {d s Z p b:ℝ→ℝ} {γ lam:ℝ} {z h j β:ℂ}
    {log weight:ℝ→ℂ} (G:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (L:BoundaryWeight log weight) (ln:(lam:ℂ)+2≠0) (zn:z≠0)
    {w:ℝ→Cell} (M:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w 0 β)
    (sn:∀ᶠ r in atTop,(s r:ℂ)≠0) (B:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    (Tn:∀ᶠ r:ℝ in atTop,total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (En:∀ᶠ r:ℝ in atTop,ell r (d r) (s r) (Z r) lam≠0):
    Tendsto (fun r:ℝ=>pairEnergy (fullShift (physicalBFShift d s Z γ lam r)
      (canonicalRead (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r))))
      atTop (𝓝 0):=by
  let Q:=fun r:ℝ=>fullUVScalarPair r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r))
  have H:Tendsto Q atTop (𝓝 0):=actual_full_uv_pair_zero (γ:=(γ:ℂ)) G L ln zn M BF sn B
  have HI:Tendsto (fun r=>(Q r).re) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.zero_re] using (Complex.continuous_re.tendsto (0:ℂ)).comp H
  apply HI.congr'
  filter_upwards [Tn,En] with r tn en
  have e:=physical_BF_shift_pair_exact d s Z p b γ lam r z (read r (s r) (p r) z (w r))
  have j:=reduced_curve_is_shifted_phase (d:=realLift d) (s:=realLift s) (Z:=realLift Z) (p:=realLift p)
    (b:=realLift b) (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=z) (w:=w) tn en
  have j':pairEnergy (fullShift (physicalBFShift d s Z γ lam r) (canonicalRead
      (reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r)))=
      pairEnergy (fullShift (physicalBFShift d s Z γ lam r) (canonicalRead (freqAdjustedPhase r (d r) (s r) (Z r) (p r) γ lam z
        (encode r (d r) (s r) (Z r) (p r) (b r) γ lam z (read r (s r) (p r) z (w r)))))):=
    congrArg (fun x=>pairEnergy (fullShift (physicalBFShift d s Z γ lam r) (canonicalRead x))) j
  exact e.symm.trans j'.symm

#print axioms physical_BF_shift_pair_exact
#print axioms physical_BF_shift_smooth
#print axioms physical_BF_real_UV_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
