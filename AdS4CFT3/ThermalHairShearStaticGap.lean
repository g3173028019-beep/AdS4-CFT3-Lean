import AdS4CFT3.ThermalHairShearAdvancedMetric
import AdS4CFT3.ThermalHairShearNoSourcePole

/-!
# No static source-free odd metric mode at compact hyperbolic mass

At zero frequency the usual ingoing optical power is identically zero.
Instead use Re(ψ̄ pψ′): its derivative includes the strictly positive
angular potential mD/r⁴. At the regular horizon this unweighted current
tends to zero. If the boundary drive vanished, it would tend to zero
there as well, forcing it constant even where the potential is positive
and the profile is nonzero. This uses m>0 and cannot be inferred from
the nonzero-frequency optical identity by setting ω=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology ComplexConjugate
variable {R q k D0 : ℝ} {D S τ : ℝ→ℝ} {ψ : ℝ→ℂ}

def zeroPower (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) := (star (ψ r)*flux S ψ r).re

lemma zeroPower_identity (u v : ℂ) (p a : ℝ) :
    (star v*((p:ℂ)*v)+star u*((a:ℂ)*u)).re=p*Complex.normSq v+a*Complex.normSq u := by
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem Master.zero_power_jet (H : Master R q 0 D S ψ) {r : ℝ} (e : R<r) :
    HasDerivAt (zeroPower S ψ)
      (shearP S r*Complex.normSq (deriv ψ r)+realLoad q D r*Complex.normSq (ψ r)) r := by
  have product:=((H.field r e).hasDerivAt.star).fun_mul (H.wave r e)
  have p:HasDerivAt (zeroPower S ψ) ((star (deriv ψ r)*flux S ψ r+
    star (ψ r)*(waveLoad D S q 0 r*ψ r)).re) r:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r product
  apply p.congr_deriv
  convert zeroPower_identity (ψ r) (deriv ψ r) (shearP S r) (realLoad q D r) using 2 <;>
    simp [flux,Jost.momentum,waveLoad,realLoad]

theorem Master.zero_power_monotone (H : Master R q 0 D S ψ) (p : 0<R)
    (d : ∀ r,R<r → 0≤D r) (s : ∀ r,R<r → 0<S r) : MonotoneOn (zeroPower S ψ) (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    (fun r e=>(H.zero_power_jet e).continuousAt.continuousWithinAt)
  · intro r e; rw [interior_Ioi] at e; exact (H.zero_power_jet e).differentiableAt.differentiableWithinAt
  · intro r e; rw [interior_Ioi] at e; rw [(H.zero_power_jet e).deriv]
    have load:0≤realLoad q D r:=by unfold realLoad; positivity [d r e,p.trans e]
    exact add_nonneg (mul_nonneg (shearP_pos p s e).le (Complex.normSq_nonneg _))
      (mul_nonneg load (Complex.normSq_nonneg _))

lemma static_tip_data (G : ArealData R k D0 D S τ) (q : ℝ) :
    Tendsto (staticShear G q 1 0) (𝓝[>]R) (𝓝 1) ∧
    Tendsto (flux S (staticShear G q 1 0)) (𝓝[>]R) (𝓝 0) := by
  constructor
  · have eq:staticShear G q 1 0=horizonField G q 1 0:=by funext r; simp [staticShear,Jost.staticField,Jost.clockFactor]
    rw [eq]; exact (horizon_field_tip G q 1 (z:=0) (by simp)).1
  · have eq:advancedV 0 τ (flux S (staticShear G q 1 0))=flux S (staticShear G q 1 0):=by
      funext r; simp [advancedV,Jost.clockFactor]
    have t:=(true_ingoing_metric_tip G q 1 (z:=0) (by simp)).1
    rw [eq] at t; simpa using t

theorem static_drive_nonzero (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) {q : ℝ} (q0 : q≠0)
    (Dpos : ∀ r,R<r → 0<D r) : boundarySource R S (staticShear G q 1 0)≠0 := by
  let ψ:=staticShear G q 1 0
  have H:Master R q 0 D S ψ:=incoming_master G q 1 (by simp)
  obtain ⟨h,p⟩:=static_tip_data G q
  have ir:Tendsto (zeroPower S ψ) (𝓝[>]R) (𝓝 0):=by
    have u:=h.star.mul p; rw [mul_zero] at u
    exact Complex.continuous_re.continuousAt.tendsto.comp u
  have mono:=H.zero_power_monotone G.optical.radius (fun r e=>(Dpos r e).le) G.optical.positive
  intro j
  have v:=H.source_free_finite U j
  have e:=(H.boundary_readout U).1; rw [j] at e
  have uv:Tendsto (zeroPower S ψ) atTop (𝓝 0):=by
    have u:=v.star.mul e;rw [mul_zero] at u
    exact Complex.continuous_re.continuousAt.tendsto.comp u
  have flat (x : ℝ) (rx : R<x) : zeroPower S ψ x=0:=by
    apply le_antisymm
    · exact ge_of_tendsto uv ((eventually_ge_atTop x).mono (fun t xt=>
        mono rx (show R<t from rx.trans_le xt) xt))
    · apply le_of_tendsto ir
      filter_upwards [Ioo_mem_nhdsGT rx] with t rt using mono rt.1 rx rt.2.le
  obtain ⟨r,rx,nz⟩:=((show ∀ᶠ t : ℝ in 𝓝[>]R,R<t from self_mem_nhdsWithin).and
    (h.eventually (isOpen_ne.mem_nhds (show (1:ℂ)≠0 from one_ne_zero)))).exists
  have slab:zeroPower S ψ =ᶠ[𝓝 r] fun _=>0:=by
    filter_upwards [Ioi_mem_nhds rx] with t rt using flat t rt
  have Z:deriv (zeroPower S ψ) r=0:=by rw [slab.deriv_eq,deriv_const]
  rw [(H.zero_power_jet rx).deriv] at Z
  have load:0<realLoad q D r:=div_pos (mul_pos (sq_pos_of_ne_zero q0) (Dpos r rx))
    (pow_pos (G.optical.radius.trans rx) 4)
  have term1:=mul_nonneg (shearP_pos G.optical.radius G.optical.positive rx).le (Complex.normSq_nonneg (deriv ψ r))
  have term2:=mul_pos load (Complex.normSq_pos.mpr nz)
  linarith

#print axioms static_drive_nonzero
end AdS4CFT3.Scalar.Thermal.Shear
