import AdS4CFT3.ThermalHairPolarDynamicActualOffaxis
import AdS4CFT3.ThermalHairPolarDynamicReducedEndEnergy
import AdS4CFT3.ThermalHairPolarDynamicOpticalPhase
import AdS4CFT3.ThermalHairPolarDynamicActualBFWeight

/-!
# Physical finite-hair Dirichlet non-oscillatory growth theorem

A regular ingoing coupled even polar wave with positive real growth
rate and both AdS metric and BF scalar sources zero cannot have
nonzero imaginary frequency, assuming the positive physical exterior
chart. All boundary-energy hypotheses are resolved by the explicit
original advanced-coordinate and strong BF data; no sign hypothesis
on the frequency-independent potential is needed. Pure real growth
remains an independent stability question.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ} {z:ℂ}

theorem physical_dirichlet_growth_is_real
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gp:0<γ) (lp:0<lam) (zr:0<z.re)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r) (ep:∀r>R,0<ellR r (d r) (s r) (Z r) lam)
    {D k p₀ b₀:ℝ} (Dp:0<D) (kp:0<k)
    (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ))) (pz:Tendsto (realLift p) (𝓝[>]R) (𝓝 (p₀:ℂ)))
    (bz:Tendsto (realLift b) (𝓝[>]R) (𝓝 (b₀:ℂ)))
    {τ:ℝ→ℝ} (clock:Tendsto τ (𝓝[>]R) atBot)
    {a:ℝ→Advanced} {A:Advanced} (J:IngoingDataLimits R a A)
    (I:∀ᶠ r in 𝓝[>]R,w r=stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    {μ:ℝ} (mp:0<μ) {h j β:ℂ} 
    (MT:MetricTrace z w 0 h j) (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 0 β)
    (force:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    (nontrivial:∃r>R,w r≠0):
    z.im=0:=by
  by_contra zi
  have zp:z≠0:=by intro n;rw [n,Complex.zero_re] at zr;exact lt_irrefl 0 zr
  have l2:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have er (r:ℝ) (hr:R<r):ell r (d r) (s r) (Z r) lam≠0:=by
    have e:ell r (d r) (s r) (Z r) lam=(ellR r (d r) (s r) (Z r) lam:ℂ):=by
      dsimp [ell,ellR];push_cast;rfl
    rw [e];exact Complex.ofReal_ne_zero.mpr (ep r hr).ne'
  have e0:ell R D 0 k lam≠0:=by
    have E:ell R D 0 k lam=(R*k+lam*D:ℝ):=by dsimp [ell];push_cast;ring
    rw [E];apply Complex.ofReal_ne_zero.mpr
    exact (add_pos (mul_pos G.background.radius kp) (mul_pos lp Dp)).ne'
  have t0:total R D 0 k p₀ γ lam≠0:=by simpa [total] using e0
  have sn:∀ᶠ r in 𝓝[>]R,(s r:ℂ)≠0:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact G.background.positiveSpeed r hr
  have Tn:∀ᶠ r : ℝ in 𝓝[>]R,total r (d r) (s r) (Z r) (p r) γ lam≠0:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact G.chartTotal r hr
  have En:∀ᶠ r : ℝ in 𝓝[>]R,ell r (d r) (s r) (Z r) lam≠0:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact er r hr
  have H:=actual_ingoing_optical_phase_zero (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) dz sz Zz pz bz t0 sn zr clock J I
  have Q:=reduced_phase_horizon_zero dz sz Zz pz t0 e0 H Tn En
  have ir:Tendsto (fun r=>imaginaryEnergy (actualReducedPhase d s Z p b γ lam z w r)) (𝓝[>]R) (𝓝 0):=
    zero_components_imaginary_energy Q
  have snU:∀ᶠ r in atTop,(s r:ℂ)≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr
    exact G.background.positiveSpeed r hr
  have tnU:∀ᶠ r : ℝ in atTop,total r (d r) (s r) (Z r) (p r) γ lam≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr using G.chartTotal r hr
  have enU:∀ᶠ r : ℝ in atTop,ell r (d r) (s r) (Z r) lam≠0:=by
    filter_upwards [eventually_gt_atTop R] with r hr using er r hr
  have uv:Tendsto (fun r=>imaginaryEnergy (actualReducedPhase d s Z p b γ lam z w r)) atTop (𝓝 0):=
    reduced_dirichlet_uv_imaginary_zero (γ:=γ) U (actual_BF_boundary_weight mp) l2 zp MT BF snU force tnU enU
  have zero:=actual_offaxis_nonzero_growth_exclusion G B S W gp lp zr zi dp sp ep ir uv
  obtain ⟨r,hr,h⟩:=nontrivial
  exact h (zero r hr)

#print axioms physical_dirichlet_growth_is_real
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
