import AdS4CFT3.ThermalHairPolarDynamicActualFiniteHairGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicRobinGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicRobinOriginalEnergyLimit
import AdS4CFT3.ThermalHairPolarDynamicRobinOriginalCanonical
import AdS4CFT3.ThermalHairPolarDynamicRobinRawUVDecay

/-!
# Original OnShell real mixed-Robin growth upper cutoff

The genuine compact hyperbolic polar mode, including the
frequency-reduced metric/scalar normal chart, obeys a uniform
real Robin high-growth exclusion. The Robin condition is the
actual scalar source relation beta=kappa alpha in the physical
BF logarithmic scheme, with vanishing metric source. The
original incoming phase and original scalar/metric trace
conditions are used, not auxiliary independent boundary values.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Real
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}

theorem actual_robin_raw_trace_readout (r:ℝ) (z:ℂ) (w:ℝ→Cell) (rn:r≠0):
    let q:=physicalPath d s Z p b M g l r
    let v:=read r (s r) (p r) z (w r)
    rawBFValue q r v=fieldX dynBFWeight w r ∧
    rawBFNormal q r v=fieldN dynBFWeight (realLift s) w r:=by
  let q:=physicalPath d s Z p b M g l r
  let v:=read r (s r) (p r) z (w r)
  obtain ⟨s',_,p',_⟩:=physical_readout r (d r) (s r) (Z r) (p r) (b r) (M r) g l rn
  change originalS r q=(s r:ℂ) at s'
  change originalP r q=(p r:ℂ) at p'
  change rawBFValue q r v=fieldX dynBFWeight w r ∧ rawBFNormal q r v=fieldN dynBFWeight (realLift s) w r
  unfold rawBFValue rawBFNormal fieldX fieldN
  rw [s',p']
  dsimp [v,read,realBFWeight,dynBFWeight,realLift]
  simp only [sub_add_cancel,Complex.ofReal_mul]
  exact ⟨trivial,trivial⟩

theorem actual_robin_original_canonical_eq (r:ℝ) (z:ℂ) (w:ℝ→Cell) (rn:r≠0):
    originalRobinCanonical (physicalPath d s Z p b M g l r) r z
      (read r (s r) (p r) z (w r))=actualReducedPhase d s Z p b g l z w r:=by
  let q:=physicalPath d s Z p b M g l r
  obtain ⟨s',z',p',b'⟩:=physical_readout r (d r) (s r) (Z r) (p r) (b r) (M r) g l rn
  change originalS r q=(s r:ℂ) at s'
  change originalZ r q=(Z r:ℂ) at z'
  change originalP r q=(p r:ℂ) at p'
  change originalB r q=(b r:ℂ) at b'
  change originalRobinCanonical q r z (read r (s r) (p r) z (w r))=_
  unfold originalRobinCanonical rawFrequencyReduced
  rw [s',z',p',b']
  unfold actualReducedPhase canonicalRead reducedCanonicalCurve reducedCurve normalShiftCurve
  simp only [encode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three,realLift]
  rfl

theorem actual_real_robin_growth_finite_bound
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*
      (physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*
      (physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {μ κ:ℝ} (mp:0<μ):
    ∃ C:ℝ,0≤C ∧ ∀z:ℝ,0<z → C<z^2 → ∀w:ℝ→Cell,
      OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
        (realLift M) g l z w →
      (∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
        (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0)) →
      (∃h j:ℂ,MetricTrace z w 0 h j) →
      (∃α:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α ((κ:ℂ)*α)) →
      ∀r>R,w r=0:=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  have xeq:(fun t=>fromCoordinates g l (x t))=q:=by funext t;exact physical_normalized_data d s Z p b M g l t
  have J(r:ℝ)(hr:R<r):CompactJets (fun t=>fromCoordinates g l (x t)) r:=by
    rw [xeq]
    exact actual_compact_jets B hr (G.background.radius.trans hr).ne'
      (Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr))
  obtain ⟨a,C,ra,ap,hc,cut,F⟩:=real_robin_uniform_growth_bound (κ:=κ) gp lp H J mp
  refine ⟨C,hc,?_⟩
  intro z zp hz w W ir MT BF
  obtain ⟨h,j,MT⟩:=MT
  obtain ⟨α,BF⟩:=BF
  let u:=actualReducedPhase d s Z p b g l z w
  let v:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have l2c:(l:ℂ)+2≠0:=by exact_mod_cast l2
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  have P':PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
      (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u:=by
    have xr(t:ℝ):fromCoordinates g l (x t)=q t:=congrFun xeq t
    simpa only [xr,Complex.ofReal_pow,u,q] using P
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
  have GM:=original_robin_grav_momentum_from_physical_trace (z:=(z:ℂ)) gp.ne' lp.ne' l2 mp
    H.uv rho src normal area geom
  have UV0:=original_Robin_pair_uv_zero (a:=a) (z:=(z:ℂ)) gp.ne' lp.ne' l2 mp
    H.uv rho bgP bgQ src normal geom area GM
  have uv:Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift (fun t=>fromCoordinates g l (x t)) (robinTheta μ κ a) r) (u r))) atTop (𝓝 0):=by
    apply UV0.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [physical_normalized_data]
    have E:originalRobinCanonical (q r) r z (v r)=u r:=
      actual_robin_original_canonical_eq r z w (G.background.radius.trans hr).ne'
    have xr(t:ℝ):fromCoordinates g l (x t)=q t:=congrFun xeq t
    rw [←original_robin_pair_eq_shifted_energy,E]
    simp only [xr]
    rfl
  have Z0:=F z hz u P' (ir 0) (ir 1) (ir 2) (ir 3) uv
  intro r hr
  obtain ⟨x0,y0,p0,q0⟩:=Z0 r hr
  let phase:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p)
    (realLift b) g l z w r
  have e:phase=0:=by
    funext i;fin_cases i
    · exact x0
    · exact y0
    · exact p0
    · exact q0
  let v':=reducedCurve (realLift d) (realLift s) (realLift Z) (realLift p) l z w r
  have dt:=determinant_nonzero (b:=(b r:ℂ)) (Complex.ofReal_ne_zero.mpr (dn r hr))
    (Complex.ofReal_ne_zero.mpr gp.ne') (Complex.ofReal_ne_zero.mpr lp.ne') l2c (G.chartTotal r hr)
  have a':decode r (d r) (s r) (Z r) (p r) (b r) g l 0 phase=v':=decode_encode _ _ _ _ _ _ _ _ _ dt v'
  rw [e] at a'
  have zero:v'=⟨0,0,0,0⟩:=by rw [←a'];dsimp [decode];simp
  have restoreEq:=reduced_curve_restore G W zn hr
  change reducedPhysical r (d r) (s r) (Z r) (p r) (b r) g l z v'=w r at restoreEq
  rw [zero] at restoreEq
  rw [←restoreEq]
  funext i;fin_cases i <;> dsimp [reducedPhysical,liftQuadFrequency,restore,lapseRead,pack] <;> simp

#print axioms actual_real_robin_growth_finite_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
