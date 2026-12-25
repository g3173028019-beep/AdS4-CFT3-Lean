import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets
import AdS4CFT3.ThermalHairBaldPolarStability
import AdS4CFT3.ThermalHairBaldPolarStaticResponse

/-! # Actual reduced incoming chart at the bald unit hyperbolic saddle

The current finite-hair canonical incoming condition is
not the old advanced-field definition. On the massless
hyperbolic saddle its gravitational components reduce
exactly to the old vacuum master and λC. This supplies the
old master horizon decay directly from the current
canonical packet. The old source-free graviton work
identity then eliminates the entire metric sector for
positive growth. The genuinely static old chart remains
separate and has the positive angular work identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem bald_reduced_canonical_readout {γ lam z:ℂ} (ln:lam+2≠0)
    (w:ℝ→Cell) (r:ℝ):
    reducedCanonicalCurve (fun _=>1) Bald.speed (fun t=>2*(t:ℂ)) (fun _=>0) (fun _=>0)
      γ lam z w r=phasePack (Bald.wave z w r) (w r 3) (lam*w r 2) (2*γ*w r 4):=by
  have ell0:ell (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) lam=lam+2:=by
    unfold ell Bald.speed Bald.f
    ring
  have total0:total (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 γ lam=lam+2:=by
    simpa [total] using ell0
  have A:formA (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 0 γ lam=lam:=by
    unfold formA
    rw [total0]
    simp
    field_simp [ln] <;> ring
  have B:formB (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 0 γ lam 0=0:=by simp [formB]
  have C:formC (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 γ lam=0:=by simp [formC]
  have D:formD (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 0 γ lam=0:=by simp [formD]
  have K:formK (r:ℂ) 1 (Bald.speed r) (2*(r:ℂ)) 0 γ lam=2*γ:=by
    unfold formK
    rw [ell0,total0]
    field_simp [ln]
  unfold reducedCanonicalCurve encode gravMomentum scalarMomentum
  dsimp only
  rw [A,B,C,D,K]
  simp [reducedCurve,normalShiftCurve,normalFreqShift,read,Bald.wave,Bald.master,Bald.speed]

theorem bald_current_canonical_graviton_no_growth
    {γ z:ℂ} {lam:ℝ} {M:ℝ→ℂ} {w:ℝ→Cell}
    (lp:0<lam) (zp:0<z.re)
    (E:Bald.Einstein M γ lam z w)
    (I:∀i,Tendsto (fun r=>reducedCanonicalCurve (fun _=>1) Bald.speed (fun t=>2*(t:ℂ)) (fun _=>0) (fun _=>0)
      γ lam z w r i) (𝓝[>](1:ℝ)) (𝓝 0))
    {h j:ℂ} (B:MetricTrace z w 0 h j):
    ∀r>1,w r 0=0∧w r 1=0∧w r 2=0:=by
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have lne:(lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr lp.ne'
  have zn:z≠0:=by intro q;rw [q,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have iw:Tendsto (Bald.wave z w) (𝓝[>]1) (𝓝 0):=by
    apply (I 0).congr'
    exact Eventually.of_forall fun r=>congrArg (fun v:PhaseCell=>v 0) (bald_reduced_canonical_readout (γ:=γ) (z:=z) ln w r)
  have c0:Tendsto (fun r=>(lam:ℂ)*w r 2) (𝓝[>]1) (𝓝 0):=by
    apply (I 2).congr'
    exact Eventually.of_forall fun r=>congrArg (fun v:PhaseCell=>v 2) (bald_reduced_canonical_readout (γ:=γ) (z:=z) ln w r)
  have ct:Tendsto (fun r=>w r 2) (𝓝[>]1) (𝓝 0):=by
    apply (show Tendsto (fun r=>((lam:ℂ)*w r 2)/(lam:ℂ)) (𝓝[>]1) (𝓝 0) by simpa using c0.div_const (lam:ℂ)).congr'
    exact Eventually.of_forall fun r=>by field_simp [lne]
  have rt:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]1) (𝓝 (1:ℂ)):=by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have ip:Tendsto (Bald.push lam z w) (𝓝[>]1) (𝓝 0):=by
    unfold Bald.push Bald.impulse
    simpa [Bald.wave] using (ct.const_mul (1+(lam:ℂ)/2)).sub ((iw.const_mul (lam:ℂ)).div (rt.const_mul 2) (by norm_num:2*(1:ℂ)≠0))
  obtain ⟨bu,bp⟩:=Bald.boundary_inputs B zn (lam:ℂ)
  have ir:Tendsto (Bald.work z (Bald.wave z w) (Bald.push lam z w)) (𝓝[>]1) (𝓝 0):=by
    simpa using Bald.limits_of_work (z:=z) iw ip
  have uv:Tendsto (Bald.work z (Bald.wave z w) (Bald.push lam z w)) atTop (𝓝 0):=by
    simpa using Bald.limits_of_work (z:=z) bu bp
  have W:=Bald.no_growing_master (Bald.true_master E zn) lp.le zp ir uv
  intro r hr
  have n:1+(lam:ℂ)/2≠0:=by exact_mod_cast (show 1+lam/2≠0 by linarith)
  exact Bald.zero_metric_of_zero_master (Bald.nonzero_radius hr) (Bald.speed_nonzero hr) zn n γ (w r)
    (E.hamiltonian r hr) (W r hr).1 (W r hr).2

#print axioms bald_current_canonical_graviton_no_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

