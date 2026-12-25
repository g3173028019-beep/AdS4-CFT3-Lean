import AdS4CFT3.ThermalHairBaldPolarEquilibriumTrace
import AdS4CFT3.ThermalHairBaldPolarEulerHorizon
import AdS4CFT3.ThermalHairBaldPolarStaticResponse

/-!
# Hydrostatic stress, rigorously matched to the retarded z→0 limit

The zero-frequency Einstein system is solved before taking any
frequency limit. A spatially regular reference mode at exactly z=0
fixes the pressure of *every* regular solution by the polarization
Wronskian; the Wronskian vanishes at the regular horizon. This avoids
identifying the totalized 1/z stationary generator with the true
zeroth-frequency equation. The forward Euler solution additionally
exhibits a nonzero static source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Filter Complex Euler
open scoped Topology

theorem reference_horizon {lam : ℝ} (lp : 0<lam) :
    Regular (Euler.metric lam 0) (Euler.advanced lam 0) (Euler.advanced lam 0 1) :=by
  have zp:0≤(0:ℂ).re:=by norm_num
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  refine ⟨(Euler.regular_frame lp zp).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r er
  have rp:0<r:=zero_lt_one.trans er
  have pn:1+(r:ℂ)⁻¹≠0:=by exact_mod_cast (show 1+r⁻¹≠0 by positivity)
  have phase0:phase 0 r=1:=by simp [phase]
  unfold Euler.metric reconstruct ψ momentum amplitude
  rw [Euler.canonical_advanced_normal rp,phase0]
  exact (Overtone.optical_lift (nonzero_radius er) (speed_nonzero er) pn ln _ _ _ 1 (smooth 0 r)
    (Euler.horizontal_identity lp zp rp)).symm

def concomitant (u p v q : ℝ→ℂ) (r : ℝ):=p r*v r-u r*q r

theorem concomitant_jet {lam : ℂ} {u p v q : ℝ→ℂ} (X : Propagates lam 0 u p)
    (Y : Propagates lam 0 v q) {r : ℝ} (er : 1<r) : HasDerivAt (concomitant u p v q) 0 r :=by
  apply (((X.normal r er).fun_mul (Y.field r er)).fun_sub ((X.field r er).fun_mul (Y.normal r er))).congr_deriv
  ring

theorem hydrostatic_reciprocity {lam : ℝ} (lp : 0<lam) {γ m h j m' h' j' : ℂ} {M : ℝ→ℂ}
    {w v : ℝ→Cell} {a b : ℝ→Advanced} {t l : Advanced}
    (X : Equations lam γ M w) (XI : Regular w a t) (XB : MetricTrace 0 w m h j)
    (Y : Equations lam γ M v) (YI : Regular v b l) (YB : MetricTrace 0 v m' h' j') :
    m*h'=m'*h :=by
  have ln:(lam:ℂ)≠0:=ofReal_ne_zero.mpr lp.ne'
  have lb:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  let w₀:=field lam w;let p:=push lam w;let v₀:=field lam v;let q:=push lam v
  let W:=concomitant w₀ p v₀ q
  have d (r : ℝ) (er : 1<r):HasDerivAt W 0 r:=concomitant_jet (actual_static_master X ln) (actual_static_master Y ln) er
  have flat (r : ℝ) (er : 1<r):W r=W 2:=by
    exact (isOpen_Ioi (a:=(1:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi (fun t et=>(d t et).differentiableAt.differentiableWithinAt)
      (fun t et=>(d t et).deriv) er (by norm_num : (1:ℝ)<2)
  obtain ⟨a,b⟩:=geometric_horizon ln X XI
  obtain ⟨c,e⟩:=geometric_horizon ln Y YI
  have ir:Tendsto W (𝓝[>]1) (𝓝 0):=by
    change Tendsto (fun r=>push lam w r*field lam v r-field lam w r*push lam v r) (𝓝[>]1) (𝓝 0)
    simpa only [zero_mul,mul_zero,sub_zero] using (b.mul c).sub (a.mul e)
  have constIR:(fun _ : ℝ=>W 2)=ᶠ[𝓝[>](1:ℝ)]W:=by
    filter_upwards [self_mem_nhdsWithin] with r er using (flat r er).symm
  have iz:W 2=0:=tendsto_nhds_unique (tendsto_const_nhds.congr' constIR) ir
  obtain ⟨uA,pA⟩:=geometric_infinity (lam:=(lam:ℂ)) XB
  obtain ⟨uB,pB⟩:=geometric_infinity (lam:=(lam:ℂ)) YB
  have uv:=(pA.mul uB).sub (uA.mul pB)
  have F:W=ᶠ[atTop] fun _=>0:=(eventually_gt_atTop (1:ℝ)).mono (fun r er=>(flat r er).trans iz)
  have E:=tendsto_nhds_unique uv (tendsto_const_nhds.congr' F.symm)
  have d:1+(lam:ℂ)/2≠0:=by intro z;apply lb;linear_combination 2*z
  have c:((lam:ℂ)+2)/(2*(lam:ℂ))≠0:=div_ne_zero lb (mul_ne_zero (by norm_num) ln)
  apply mul_left_cancel₀ (mul_ne_zero d c)
  linear_combination (norm:=ring) E

theorem every_equilibrium_pressure {lam : ℝ} (lp : 0<lam) {γ m h j : ℂ} {M : ℝ→ℂ}
    {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced}
    (E : Equations lam γ M w) (I : Regular w a tip) (B : MetricTrace 0 w m h j) :
    j=0 ∧ h/2=(lam:ℂ)/4*Euler.ratio lam 0*m ∧
    metricPressure lam 0 h j=(lam:ℂ)*((lam:ℂ)+2)/8*Euler.ratio lam 0*m :=by
  let m₀:=metricDrive lam (-(Euler.BUV lam 0));let h₀:=staticShear lam (Euler.AUV lam 0)
  obtain ⟨X,T⟩:=actual_zero_metric lp γ M
  have R:m*h₀=m₀*h:=hydrostatic_reciprocity lp E I B X (reference_horizon lp) T
  obtain ⟨mn,sh,ps⟩:=equilibrium_coefficients lp
  have hz:h/2=(lam:ℂ)/4*Euler.ratio lam 0*m:=by
    apply mul_right_cancel₀ (show m₀≠0 from mn)
    have K:h₀/2=(lam:ℂ)/4*Euler.ratio lam 0*m₀:=(div_eq_iff mn).mp sh
    linear_combination (norm:=ring) -R/2+m*K
  have ln:(lam:ℂ)≠0:=ofReal_ne_zero.mpr lp.ne'
  have shift:∀ᶠ r : ℝ in atTop,w r 1=0:=(eventually_gt_atTop (1:ℝ)).mono (fun r er=>
    (mul_eq_zero.mp ((div_eq_zero_iff.mp (E.mixed r er)).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ (nonzero_radius er))))).resolve_left ln)
  have jz:j=0:=tendsto_nhds_unique B.current (tendsto_const_nhds.congr' (shift.mono (fun r eq=>by simp [eq])))
  refine ⟨jz,hz,?_⟩
  dsimp only [metricPressure];rw [hz];ring

#print axioms hydrostatic_reciprocity
#print axioms every_equilibrium_pressure
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
