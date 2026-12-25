import AdS4CFT3.ThermalHairSchwarzFullDirichlet
import AdS4CFT3.ThermalHairPolarFluxGeometricInputs

/-!
# The optical BF scalar Weyl current at complex frequency

The imaginary canonical flux uses the original scalar and its genuine
four-dimensional conjugate normal. Its potential cancels for every
real angular eigenvalue, not just where the radial quadratic form is
nonnegative. The strong BF normal controls the logarithmic endpoint
even when the source is nonzero. This is the ordinary half-line
Weyl sign for the squared spectral parameter, with the sign fixed
by the actual holographic source/finite-part conventions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Weyl
open Set Filter Complex
open scoped Topology ComplexConjugate

def raw (w : ℝ→Cell) (r : ℝ):=(w r 4*conj (w r 3)).im
def weight (R r : ℝ):=r^2/f R r

theorem imaginary_multiplier (k a q : ℝ) (z u p : ℂ) :
    (-I*((((a:ℂ)*z^2+(q:ℂ))*u)*conj u+p*conj ((k:ℂ)*p))).re=(z^2).im*a*normSq u :=by
  rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply]
  ring

theorem raw_jet {R lam : ℝ} {w : ℝ→Cell} {z : ℂ}
    (E : ScalarRows R lam (f R) z w) {r : ℝ} (er : R<r) :
    HasDerivAt (raw w) ((z^2).im*weight R r*normSq (w r 3)) r :=by
  have j:=Power.multiplier_jet (E.field r er) (E.normal r er) (-I)
  have q:z^2*(r:ℂ)^2/(f R r:ℂ)+(lam:ℂ)-9*(r:ℂ)^2/4=
      ((weight R r:ℝ):ℂ)*z^2+((lam-9*r^2/4:ℝ):ℂ):=by dsimp [weight];push_cast;ring
  have k:w r 4/((r:ℂ)^2*(f R r:ℂ))=((1/(r^2*f R r):ℝ):ℂ)*w r 4:=by push_cast;ring
  rw [q,k,imaginary_multiplier] at j
  change HasDerivAt (fun t=>(w t 4*conj (w t 3)).im) _ r
  simpa only [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using j

theorem physical_scale {μ : ℝ} (mp : 0<μ) :
    Scale (reField (fun r : ℝ=>Real.log (r/μ))) (reField (fun r : ℝ=>r^(3/2:ℝ))) :=by
  apply scale_of_real (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp))
  intro r rp
  rw [←Real.rpow_natCast (r^(3/2:ℝ)) 2,←Real.rpow_mul rp.le]
  norm_num

theorem antisymmetric_part (u p : ℂ) : -((u*conj p-p*conj u).im)/2=(p*conj u).im :=by
  simp only [sub_im,mul_im,conj_re,conj_im];ring

theorem raw_uv {R μ : ℝ} (rp : 0<R) (temp : 1<3*R^2) (mp : 0<μ) {w : ℝ→Cell} {α β : ℂ}
    (V : BFPacket (reField (fun r : ℝ=>Real.log (r/μ))) (reField (fun r : ℝ=>r^(3/2:ℝ))) (reField (f R)) w α β) :
    Tendsto (raw w) atTop (𝓝 (α*conj β).im) :=by
  have n:∀ᶠ r in atTop,reField (f R) r≠0:=(eventually_gt_atTop R).mono (fun _ er=>ofReal_ne_zero.mpr (physical_speed rp temp er).ne')
  have b:=uv_canonical_scalar (physical_scale mp) n (speed_ratio R) V V.reflected
  have q:=((Complex.continuous_im.continuousAt.tendsto.comp b).neg).div_const 2
  rw [antisymmetric_part β α] at q
  apply q.congr'
  filter_upwards with r;exact antisymmetric_part (w r 3) (w r 4)

theorem raw_ir {R lam : ℝ} (rp : 0<R) {γ z : ℂ} {w : ℝ→Cell} {h : ℝ→ℂ} {a : ℝ→Advanced} {t : Advanced}
    (A : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w h a t)
    (h0 : Tendsto h (𝓝[>]R) (𝓝 0)) : Tendsto (raw w) (𝓝[>]R) (𝓝 0) :=by
  have r0:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have s0:Tendsto (fun r : ℝ=>(f R r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (horizon_geometry (lam:=lam) rp).1
  have v:Tendsto (fun r=>(a r).matter) (𝓝[>]R) (𝓝 t.matter):=tendsto_pi_nhds.mp A.regular 1
  have n:Tendsto (fun r=>(a r).normal) (𝓝[>]R) (𝓝 t.normal):=tendsto_pi_nhds.mp A.regular 3
  have u:Tendsto (fun r=>w r 3) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>h r*(a r).matter) _ _ by simpa only [zero_mul] using h0.mul v).congr'
    filter_upwards [A.state] with r e;rw [e];rfl
  have p:Tendsto (fun r=>w r 4) (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r : ℝ=>h r*(r:ℂ)^2*((f R r:ℂ)*(a r).normal+z*(a r).matter)) _ _ by
      simpa only [zero_mul] using (h0.mul (r0.pow 2)).mul ((s0.mul n).add (v.const_mul z))).congr'
    filter_upwards [A.state] with r e;rw [e];rfl
  change Tendsto (fun r=>(w r 4*conj (w r 3)).im) (𝓝[>]R) (𝓝 0)
  simpa only [Function.comp_def,map_zero,mul_zero,Complex.zero_im] using
    Complex.continuous_im.continuousAt.tendsto.comp (p.mul (Complex.continuous_conj.continuousAt.tendsto.comp u))

#print axioms raw_jet
#print axioms raw_uv
#print axioms raw_ir
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Weyl
