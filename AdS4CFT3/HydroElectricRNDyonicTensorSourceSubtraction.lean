import AdS4CFT3.HydroElectricRNDyonicTensorUVPhase
/-!
# Exact local subtraction of the nonnormalizable dyonic tensor mode

In ingoing EF gauge the vacuum Dirichlet carrier is S(1−z/r), not just
the constant S. Subtracting the carrier removes the large canonical
momentum before any asymptotic expansion is made. Its radial error is
proportional to U'−2r. For the actual dyonic brane this decays as r⁻²;
the coefficient is fixed by the black-brane mass and the applied strain.
The first-order equation below is an equality for genuine radial waves.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
open Flow

def carrier (z source:ℂ) (r:ℝ):ℂ:=source*(1-z*(r⁻¹:ℝ))
def subtracted (z source:ℂ) (H:ℝ→ℂ) (r:ℝ):ℂ:=H r-carrier z source r
def forcing (h n b:ℝ) (z source:ℂ) (r:ℝ):ℂ:=
  -(z*source)*weight h n b z r*((U1 h n b r:ℂ)-2*r)

theorem carrierD (z source:ℂ) {r:ℝ} (hr:r≠0):
    HasDerivAt (carrier z source) (z*source/(r:ℂ)^2) r:=by
  have inv:=(hasDerivAt_inv hr).ofReal_comp
  apply (((inv.const_mul z).const_sub 1).const_mul source).congr_deriv
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr hr] <;>ring

theorem carrierUV (z source:ℂ):Tendsto (carrier z source) atTop (𝓝 source):=by
  have inv:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 (0:ℂ)):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)))
  unfold carrier;simpa [Function.comp_def] using ((inv.const_mul z).const_sub 1).const_mul source

theorem subtractedUV {z source:ℂ} {H:ℝ→ℂ} (L:Tendsto H atTop (𝓝 source)):
    Tendsto (subtracted z source H) atTop (𝓝 0):=by
  unfold subtracted;simpa only [sub_self] using L.sub (carrierUV z source)

lemma subtractedD {h n b r:ℝ} {z:ℂ} (source:ℂ) {H:ℝ→ℂ} (hp:0<h)
    (S:shell h n b z H) (hr:h<r):
    HasDerivAt (subtracted z source H) (deriv H r-z*source/(r:ℂ)^2) r:=
  (S r hr).1.hasDerivAt.fun_sub (carrierD z source (hp.trans hr).ne')

theorem dressed_at {h n b r:ℝ} {z:ℂ} (source:ℂ) {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H) (hr:h<r):
    J h n b z (subtracted z source H) r=J h n b z H r-z*source*(weight h n b z r*(black h n b r:ℂ)):=by
  unfold J;rw [(subtractedD source hp S hr).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr (hp.trans hr).ne'] <;>ring

theorem dressed_subtraction {h n b:ℝ} {z:ℂ} (source:ℂ) {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H):
    J h n b z (subtracted z source H) =ᶠ[atTop] fun r:ℝ=>
      J h n b z H r-z*source*(weight h n b z r*(black h n b r:ℂ)):=by
  exact (eventually_gt_atTop h).mono (fun _ hr=>dressed_at source hp S hr)

theorem driven_at {h n b r:ℝ} {z:ℂ} (source:ℂ) {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H) (hr:h<r) (R:regularAt h n b r):
    HasDerivAt (J h n b z (subtracted z source H))
      (2*z*r*weight h n b z r*subtracted z source H r+forcing h n b z source r) r:=by
  have eq:=flux_system_at hp S hr R
  have w:=weightD_at z R
  have U:=(metric_jets R.1 h n b).1.ofReal_comp
  have de:=eq.1.fun_sub ((w.fun_mul U).const_mul (z*source))
  have near:J h n b z (subtracted z source H)=ᶠ[𝓝 r] fun u:ℝ=>
      J h n b z H u-z*source*(weight h n b z u*(black h n b u:ℂ)) :=
    by filter_upwards [Ioi_mem_nhds hr] with u hu using dressed_at source hp S hu
  apply (de.congr_of_eventuallyEq near).congr_deriv
  have bn:0<black h n b r:=lt_trans (div_pos (sq_pos_of_pos R.1) (by norm_num)) R.2.2
  unfold subtracted carrier forcing;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr bn.ne',Complex.ofReal_ne_zero.mpr R.1.ne'] <;>ring

theorem driven_system {h n b:ℝ} {z:ℂ} (source:ℂ) {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H):
    ∀ᶠr:ℝ in atTop,HasDerivAt (J h n b z (subtracted z source H))
      (2*z*r*weight h n b z r*subtracted z source H r+forcing h n b z source r) r:=by
  filter_upwards [eventually_gt_atTop h,eventually_regular h n b] with r hr R using driven_at source hp S hr R

theorem metricRemainder {r:ℝ} (hr:r≠0) (h n b:ℝ):
    r^2*(U1 h n b r-2*r)=mass h n b-(n^2+b^2)/2*r⁻¹:=by
  unfold U1;field_simp [hr] <;>ring

theorem scaled_forcing (h n b:ℝ) (z source:ℂ):
    Tendsto (fun r:ℝ=>(r:ℂ)^2*forcing h n b z source r) atTop
      (𝓝 (-(z*source)*(mass h n b:ℂ))):=by
  have inv:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have limit:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((inv.const_mul ((n^2+b^2)/2)).const_sub (mass h n b))
  have A:=((weight_one h n b z).const_mul (-(z*source))).mul limit
  simp only [mul_zero,sub_zero,mul_one] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change -(z*source)*weight h n b z r*((mass h n b-(n^2+b^2)/2*r⁻¹:ℝ):ℂ)=_
  rw [←metricRemainder hr.ne'];unfold forcing;push_cast;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
