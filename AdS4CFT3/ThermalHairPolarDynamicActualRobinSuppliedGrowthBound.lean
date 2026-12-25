import AdS4CFT3.ThermalHairPolarDynamicActualHighAngularNoGrowth

/-! # Actual original real growth upper bound from a supplied physical comparison

The previously verified fixed-background energy proof chose its
own C through compactness. For a family we must instead retain
the actual uniform C and a single physical cutoff. This theorem
uses the very same original canonical energy, actual running
Robin shift and original metric/BF boundary flux, but permits a
supplied exact lower comparison of that physical potential. It
therefore transfers a genuine family uniform lower constant to
the actual five-row mode exclusion without a hidden
background-dependent constant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem real_robin_growth_bound_from_supplied_comparison
    {R g l μ κ a C:ℝ} {x:ℝ→Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r)
    (ra:R<a) (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (lower:∀r>R,∀Y Z:ℂ,
      let q:=fromCoordinates g l (x r)
      -C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) Y Z≤
        quadratic (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v11
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v12
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v22 Y Z)
    {z:ℝ} (hz:C<z^2) {u:ℝ→Canonical}
    (P:PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
      (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u)
    (X:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0))
    (Y:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0))
    (N:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0))
    (Q:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0))
    (UV:Tendsto (fun r=>pairEnergy (fullShift
      (runningRobinShift (fun t=>fromCoordinates g l (x t)) (robinTheta μ κ a) r) (u r))) atTop (𝓝 0)):
    ∀r>R,(u r).x=0∧(u r).y=0∧(u r).p=0∧(u r).q=0:=by
  let q:=fun t=>fromCoordinates g l (x t)
  let A:=fun r=>compactReference (q r) r
  let K:=fun r=>compactWeight (q r) r
  let theta:=robinTheta μ κ a
  let tau:=robinTau μ κ a
  let S:=runningRobinShift q theta
  have fixed (r:ℝ):FixedCouplings q r:=by constructor <;> intro t <;> rfl
  have Wp (r:ℝ)(hr:R<r):0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a:=by
    obtain ⟨a',b'⟩:=compact_weight_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a',?_⟩
    change 0<(compactWeight (q r) r).b-(compactWeight (q r) r).c^2/(compactWeight (q r) r).a
    rw [b']
    have rho:0≤(q r).rho:=by rw [show (q r).rho=(r⁻¹)^2 from H.rho r hr];positivity
    have F0:0<(q r).F:=H.speed r hr
    have g0:0<(q r).gamma:=gp
    have l0:0<(q r).lam:=lp
    positivity
  have Kp (r:ℝ)(hr:R<r):0<(A r).k11∧0<(A r).k22-(A r).k12^2/(A r).k11:=by
    obtain ⟨a',b'⟩:=compact_kinetic_schur (q r) r (H.radius.trans hr).ne'
      (H.chart r hr).lapse (H.chart r hr).ell (H.speed r hr) gp lp (H.rho r hr)
    refine ⟨a',?_⟩
    change 0<(compactReference (q r) r).k22-(compactReference (q r) r).k12^2/(compactReference (q r) r).k11
    rw [b']
    have rg:0<(q r).gamma:=gp
    have rf:0<(q r).F:=H.speed r hr
    have rp:0<r:=H.radius.trans hr
    positivity
  have E(r:ℝ)(hr:R<r)(Y Z:ℂ):
      potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative S r)) Y Z≥ -C*weightEnergy (K r) Y Z:=by
    have T:=actual_cutoff_theta_derivative H.radius mp cut hr
    have j:=running_robin_shift_jet (J r hr) (fixed r) T (H.radius.trans hr).ne'
      (H.chart r hr).ell (H.chart r hr).total
    change potentialEnergy (fullShiftBlocks (A r) (S r) (shiftDerivative (runningRobinShift q theta) r)) Y Z≥_
    rw [j]
    exact lower r hr Y Z
  exact high_growth_exclusion P hz (running_robin_shift_smooth H mp cut J) Wp Kp E
    (real_robin_ingoing_energy_zero H ra X Y N Q) UV

theorem actual_real_robin_no_growth_above_supplied_comparison
    {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:PhysicalJets (lam:=(l:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) g)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gp:0<g) (lp:0<l)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (dn:∀r>R,d r≠0) (en:∀r>R,ell r (d r) (s r) (Z r) l≠0)
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    (bgP:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 3)) atTop (𝓝 0))
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p b M g l r 4)) atTop (𝓝 0))
    {μ κ a C:ℝ} (mp:0<μ) (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r)
    (lower:∀r>R,∀Y W:ℂ,
      let q:=physicalPath d s Z p b M g l r
      -C*quadratic (physicalWeight11 q r) (physicalWeight12 q r) (physicalWeight22 q) Y W≤
        quadratic (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v11
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v12
          (robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)).v22 Y W)
    {z:ℝ} (zp:0<z) (hz:C<z^2) {w:ℝ→Cell}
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
  have Z0:=real_robin_growth_bound_from_supplied_comparison gp lp H J ra mp cut
    (fun r hr Y Z=>by simpa only [xr,q] using lower r hr Y Z)
    hz P' (ir 0) (ir 1) (ir 2) (ir 3) (by simpa only [physical_normalized_data] using UV)
  exact original_mode_zero_of_canonical_zero G gp lp dn zn W Z0

#print axioms real_robin_growth_bound_from_supplied_comparison
#print axioms actual_real_robin_no_growth_above_supplied_comparison
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
