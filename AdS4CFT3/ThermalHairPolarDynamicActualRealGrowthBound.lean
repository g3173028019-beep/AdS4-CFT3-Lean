import AdS4CFT3.ThermalHairPolarDynamicPhysicalBFShift
import AdS4CFT3.ThermalHairPolarDynamicBFShiftHorizon
import AdS4CFT3.ThermalHairPolarDynamicActualOffaxis
import AdS4CFT3.ThermalHairPolarDynamicRealPencilEnergy

/-!
# Conditional true finite-hair upper bound on real growth

The exact spectral pencil and physical BF S-deformation reduce the
remaining real-growth question to one frequency-independent potential
comparison against the computed positive weight. If the deformed
reference potential is at least −c times that weight, no physical
real mode with z²−1>c survives. Both end energies come from the
original physical traces. No claim of a universal c or a positive
potential for arbitrary scalar hair is made.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam z:ℝ}

theorem actual_real_growth_bound
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gp:0<γ) (lp:0<lam) (zp:0<z)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r) (ep:∀r>R,0<ellR r (d r) (s r) (Z r) lam)
    {D k:ℝ} (Dp:0<D) (kp:0<k)
    (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ)))
    (irPhase:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r i)
      (𝓝[>]R) (𝓝 0))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    {log weight:ℝ→ℂ} (L:BoundaryWeight log weight) {h j β:ℂ}
    (MT:MetricTrace z w 0 h j) (BF:BFPacket log weight (realLift s) w 0 β)
    (force:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    {c:ℝ} (g:c<z^2-1)
    (lower:∀r>R,∀X W,
      potentialEnergy (fullShiftBlocks (referenceBlocks d s Z p b M γ lam r)
       (physicalBFShift d s Z γ lam r) (shiftDerivative (physicalBFShift d s Z γ lam) r)) X W≥
        -c*weightEnergy (physicalSpectralWeight d s Z p γ lam r) X W):
    ∀r>R,w r=0:=by
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:0<lam+2:=by linarith
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2.ne'
  have en (r:ℝ) (hr:R<r):ell r (d r) (s r) (Z r) lam≠0:=by
    have e:ell r (d r) (s r) (Z r) lam=(ellR r (d r) (s r) (Z r) lam:ℂ):=by
      dsimp [ell,ellR];push_cast;rfl
    rw [e];exact Complex.ofReal_ne_zero.mpr (ep r hr).ne'
  have e0:ellR R D 0 k lam≠0:=by
    have E:ellR R D 0 k lam=R*k+lam*D:=by dsimp [ellR];ring
    rw [E];exact (add_pos (mul_pos G.background.radius kp) (mul_pos lp Dp)).ne'
  have P:=actual_reduced_pencil_path G B S W gp.ne' lp.ne' l2.ne' zn (fun r hr=>(dp r hr).ne') en
  have P':PencilPath R (referenceBlocks d s Z p b M γ lam) (physicalSpectralWeight d s Z p γ lam)
      ((z^2-1:ℝ):ℂ) (actualReducedPhase d s Z p b γ lam z w):=by
    push_cast;exact P
  have wt (r:ℝ) (hr:R<r):=physical_spectral_weight_schur (p:=p) (γ:=γ) (lam:=lam) r (G.background.radius.trans hr)
    (dp r hr) (sp r hr) gp lp (ep r hr)
  have K (r:ℝ) (hr:R<r):=reference_kinetic_positive (M:=M) (b:=b) r (G.background.radius.trans hr)
    (dp r hr) (sp r hr) gp lp (ep r hr) (G.chartTotal r hr)
  have Sf:=physical_BF_shift_smooth (γ:=γ) (lam:=lam) G.background.radius S (fun r hr=>(ep r hr).ne')
  have ir:Tendsto (fun r=>pairEnergy (fullShift (physicalBFShift d s Z γ lam r)
      (actualReducedPhase d s Z p b γ lam z w r))) (𝓝[>]R) (𝓝 0):=
    reduced_full_BF_energy_horizon_zero G.background.radius dz sz Zz e0 irPhase
  have snU:∀ᶠ r in atTop,(s r:ℂ)≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr using G.background.positiveSpeed r hr
  have tnU:∀ᶠ r:ℝ in atTop,total r (d r) (s r) (Z r) (p r) γ lam≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr using G.chartTotal r hr
  have enU:∀ᶠ r:ℝ in atTop,ell r (d r) (s r) (Z r) lam≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr using en r hr
  have uv:Tendsto (fun r=>pairEnergy (fullShift (physicalBFShift d s Z γ lam r)
      (actualReducedPhase d s Z p b γ lam z w r))) atTop (𝓝 0):=
    physical_BF_real_UV_zero (R:=R) U L l02 zn MT BF snU force tnU enU
  intro r hr
  obtain ⟨x,y,p',q'⟩:=high_growth_exclusion P' g Sf wt K lower ir uv r hr
  let U:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r
  have e:U=0:=by
    funext i;fin_cases i
    · exact x
    · exact y
    · exact p'
    · exact q'
  let u:=reducedCurve (realLift d) (realLift s) (realLift Z) (realLift p) lam z w r
  have dt:=determinant_nonzero (b:=(b r:ℂ)) (Complex.ofReal_ne_zero.mpr (dp r hr).ne')
    (Complex.ofReal_ne_zero.mpr gp.ne') (Complex.ofReal_ne_zero.mpr lp.ne') l02 (G.chartTotal r hr)
  have a:decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 U=u:=decode_encode _ _ _ _ _ _ _ _ _ dt u
  rw [e] at a
  have u0:u=⟨0,0,0,0⟩:=by rw [←a];dsimp [decode];simp
  have j:=reduced_curve_restore G W zn hr
  change reducedPhysical r (d r) (s r) (Z r) (p r) (b r) γ lam z u=w r at j
  rw [u0] at j
  rw [←j]
  funext i;fin_cases i <;> dsimp [reducedPhysical,liftQuadFrequency,restore,lapseRead,pack] <;> simp

#print axioms actual_real_growth_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
