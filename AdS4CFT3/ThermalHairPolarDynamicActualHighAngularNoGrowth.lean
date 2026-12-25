import AdS4CFT3.ThermalHairPolarDynamicHighAngularGlue

/-!
# Original five-field real Robin exclusion from a positive shifted potential

This extracts reusable original physical boundary and
faithfulness lemmas from the finite-growth bound. The
positive-potential specialization then removes the prior
nonzero growth threshold C altogether, while retaining
the same genuine strong BF and metric source conditions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
variable {R g l:ℝ} {d s Z p b M:ℝ→ℝ}

theorem actual_robin_UV_zero_original_phase
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {z:ℂ} (zn:z≠0) {μ κ a:ℝ} (mp:0<μ) {w:ℝ→Cell} {h j α:ℂ}
    (MT:MetricTrace z w 0 h j)
    (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α ((κ:ℂ)*α)):
    Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift (physicalPath d s Z p b M g l) (robinTheta μ κ a) r)
      (actualReducedPhase d s Z p b g l z w r))) atTop (𝓝 0):=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let v:=fun r:ℝ=>read r (s r) (p r) z (w r)
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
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
  have GM:=original_robin_grav_momentum_from_physical_trace (z:=z) gp.ne' lp.ne' l2 mp
    H.uv rho src normal area geom
  have UV:=original_Robin_pair_uv_zero (a:=a) (z:=z) gp.ne' lp.ne' l2 mp
    H.uv rho bgP bgQ src normal geom area GM
  apply UV.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  rw [physical_normalized_data,←original_robin_pair_eq_shifted_energy,
    actual_robin_original_canonical_eq r z w (G.background.radius.trans hr).ne']
  rfl

theorem original_mode_zero_of_canonical_zero
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (gp:0<g) (lp:0<l) (dn:∀r>R,d r≠0) {z:ℂ} (zn:z≠0) {w:ℝ→Cell}
    (H:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
      (realLift M) g l z w)
    (A:∀r>R,(actualReducedPhase d s Z p b g l z w r).x=0 ∧
      (actualReducedPhase d s Z p b g l z w r).y=0 ∧
      (actualReducedPhase d s Z p b g l z w r).p=0 ∧
      (actualReducedPhase d s Z p b g l z w r).q=0):
    ∀r>R,w r=0:=by
  intro r hr
  obtain ⟨x,y,p0,q0⟩:=A r hr
  let phase:=reducedCanonicalCurve (realLift d) (realLift s) (realLift Z) (realLift p)
    (realLift b) g l z w r
  have e:phase=0:=by
    funext i;fin_cases i
    · exact x
    · exact y
    · exact p0
    · exact q0
  let v:=reducedCurve (realLift d) (realLift s) (realLift Z) (realLift p) l z w r
  have l2:(l:ℂ)+2≠0:=by exact_mod_cast (show l+2≠0 by linarith)
  have dt:=determinant_nonzero (b:=(b r:ℂ)) (Complex.ofReal_ne_zero.mpr (dn r hr))
    (Complex.ofReal_ne_zero.mpr gp.ne') (Complex.ofReal_ne_zero.mpr lp.ne') l2 (G.chartTotal r hr)
  have a:decode r (d r) (s r) (Z r) (p r) (b r) g l 0 phase=v:=decode_encode _ _ _ _ _ _ _ _ _ dt v
  rw [e] at a
  have zero:v=⟨0,0,0,0⟩:=by rw [←a];dsimp [decode];simp
  have restoreEq:=reduced_curve_restore G H zn hr
  change reducedPhysical r (d r) (s r) (Z r) (p r) (b r) g l z v=w r at restoreEq
  rw [zero] at restoreEq
  rw [←restoreEq]
  funext i;fin_cases i <;> dsimp [reducedPhysical,liftQuadFrequency,restore,lapseRead,pack] <;> simp

theorem actual_real_robin_no_growth_of_positive_potential
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {μ κ a:ℝ} (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r)
    (V:∀r>R,let A:=robinReference (physicalPath d s Z p b M g l r) r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2)
    {z:ℝ} (zp:0<z) {w:ℝ→Cell}
    (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z w)
    (ir:∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) g l z w r i) (𝓝[>]R) (𝓝 0))
    (MT:∃h j:ℂ,MetricTrace z w 0 h j)
    (BF:∃α:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift s) w α ((κ:ℂ)*α)):
    ∀r>R,w r=0:=by
  let x:=physicalCoordinates d s Z p b M g l
  let q:=physicalPath d s Z p b M g l
  let u:=actualReducedPhase d s Z p b g l z w
  have xe:(fun t=>fromCoordinates g l (x t))=q:=by funext t;exact physical_normalized_data d s Z p b M g l t
  have xr(t:ℝ):fromCoordinates g l (x t)=q t:=congrFun xe t
  have J(r:ℝ)(hr:R<r):CompactJets (fun t=>fromCoordinates g l (x t)) r:=by
    rw [xe]
    exact actual_compact_jets B hr (G.background.radius.trans hr).ne'
      (Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr))
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:l+2≠0:=(show 0<l+2 by linarith).ne'
  have P:=actual_compact_pencil_path G B S W gp.ne' lp.ne' l2 zn dn en
  have P':PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
    (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u:=by
    simpa only [xr,Complex.ofReal_pow,q,u] using P
  obtain ⟨h,j,MT⟩:=MT
  obtain ⟨α,BF⟩:=BF
  have UV:=actual_robin_UV_zero_original_phase G gp lp H U bgP bgQ zn (a:=a) mp MT BF
  have Z:=Angular.real_robin_no_growth_of_positive_potential gp lp H J ra mp cut
    (fun r hr=>by simpa only [physical_normalized_data] using V r hr)
    zp P' (ir 0) (ir 1) (ir 2) (ir 3)
    (by simpa only [physical_normalized_data] using UV)
  exact original_mode_zero_of_canonical_zero G gp lp dn zn W Z

#print axioms actual_real_robin_no_growth_of_positive_potential
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
