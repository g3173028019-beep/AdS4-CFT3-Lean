import AdS4CFT3.HydroElectricRNShearHydroJost
import AdS4CFT3.HydroElectricRNShearUVSpectralMeasure
/-!
# The full spectral tensor has the charged second-order Kubo germ

The Schwarzschild vacuum-subtracted correlator and the EF,
source-normalized Brown–York germ are not assumed interchangeable:
the same cutoff ratio of ingoing solutions gives their exact contact
difference. This fixes the curvature of the actual Euclidean response
and the O(ω²) behavior of the real dissipative weight at threshold.
-/
noncomputable section
set_option maxHeartbeats 385000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
open AdS4CFT3.Scalar.Thermal
open Relax Relax.Kernel Relax.Germ Relax.Radial Relax.Trace

theorem physical_log_derivative {a r:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (un:IsUnit (S hot s)) (hr:1<r):
    causalRatio hot r s=TensorModuli.momentum (speed a) (physical hot s) r/physical hot s r:=by
  have m:=matching_line an hot p nz un;have rp:=zero_lt_one.trans hr
  have e:physical hot s=ᶠ[𝓝 r]fun t=>hAmp hot s*complexField hot s t:=by
    filter_upwards [Ioi_mem_nhds hr] with t ht using m.2 t ht
  have d:=((Darboux.tensor_system hot p hr).1.const_mul (hAmp hot s)).congr_of_eventuallyEq e
  have n:complexField hot s r≠0:=(no_retarded_source_zero hot p nz).2 r hr
  unfold causalRatio TensorModuli.momentum;rw [d.deriv,m.2 r hr]
  field_simp [m.1,n,Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'] <;>ring

theorem cutoff_matches {a r:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (un:IsUnit (S hot s)) (hr:1<r):
    causalRatio hot r s-s^2*(r:ℂ)=canonical a (slope hot s) s (1/r):=by
  let V:=slope hot s;let u:=1/r
  have rp:=zero_lt_one.trans hr
  have f:EF hot s r=field V s u:=ef_formula hot s r
  have w:physical hot s r≠0:=by rw [(matching_line an hot p nz un).2 r hr];exact mul_ne_zero (matching_line an hot p nz un).1 ((no_retarded_source_zero hot p nz).2 r hr)
  have e:field V s u≠0:=by intro n;apply w;unfold physical Jost.staticField;rw [f,n,mul_zero]
  rw [physical_log_derivative an hot p nz un hr,TensorModuli.equal_momentum]
  unfold physical;rw [Jost.staticField_momentum (rnSeed hot) (ef_master hot un) hr]
  unfold Jost.staticField Jost.momentum Jost.principal canonical
  rw [(ef_jet hot s rp.ne').deriv,(speed_geometry rp a).1,ef_formula]
  push_cast
  dsimp [u,V] at e;field_simp [e,Complex.ofReal_ne_zero.mpr rp.ne',show Jost.clockFactor s (time a) r≠0 from Complex.exp_ne_zero _] <;>ring

theorem equals_hydro_germ {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (un:IsUnit (S hot s)):
    vacuumSubtracted hot s=response hot s+s^3:=by
  have I:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>]0):=by simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have H:flatStress hot s=response hot s:=tendsto_nhds_unique (flat_cutoff_limit an hot p nz)
    (((true_shear_limit hot s).comp I).congr' (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr using (cutoff_matches an hot p nz un hr).symm))
  unfold vacuumSubtracted;rw [H]

def cubicConstant {a:ℝ} (hot:a<3):ℝ:=2+2*‖seed hot‖*(cost hot)^2

theorem full_kubo_bound {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0) (small:‖s‖*cost hot≤1/2):
    ‖vacuumSubtracted hot s-(s-(ChargeCoefficient.value a:ℂ)*s^2)‖≤cubicConstant hot*‖s‖^3:=by
  have E:=true_relaxation_error hot small
  have c:relaxation hot=(ChargeCoefficient.value a:ℂ):=ChargeCoefficient.charge_formula hot
  rw [equals_hydro_germ an hot p nz (good hot (by linarith only [small]))]
  calc ‖response hot s+s^3-(s-(ChargeCoefficient.value a:ℂ)*s^2)‖=
       ‖(response hot s-(s-s^2*relaxation hot))+s^3‖:=by rw [c];congr 1;ring
       _≤‖response hot s-(s-s^2*relaxation hot)‖+‖s^3‖:=norm_add_le .. 
       _≤(1+2*‖seed hot‖*(cost hot)^2)*‖s‖^3+‖s‖^3:=by rw [norm_pow];gcongr
       _=_:=by unfold cubicConstant;ring

theorem spectral_origin_quadratic {a ω:ℝ} (an:0≤a) (hot:a<3) (wp:0<ω) (small:ω*cost hot≤1/2):
    |spectralWeight hot ω-1|≤cubicConstant hot*ω^2:=by
  have n:edge ω≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr wp.ne') Complex.I_ne_zero
  have e:‖edge ω‖=ω:=by simp [edge,abs_of_pos wp]
  have b:=full_kubo_bound an hot (s:=edge ω) (by simp [edge]) n (by rwa [e])
  rw [e] at b
  have m:(edge ω-(ChargeCoefficient.value a:ℂ)*(edge ω)^2).im=ω:=by
    simp [edge,Complex.mul_im,pow_two]
  have h:=(Complex.abs_im_le_norm _).trans b;rw [Complex.sub_im,m] at h
  rw [physical_spectral_weight hot wp]
  calc |(vacuumSubtracted hot (edge ω)).im/ω-1|=|(vacuumSubtracted hot (edge ω)).im-ω|/ω:=by
        rw [←abs_of_pos wp,←abs_div];congr 1;rw [abs_of_pos wp];field_simp [wp.ne']
       _≤(cubicConstant hot*ω^3)/ω:=div_le_div_of_nonneg_right h wp.le
       _=_:=by field_simp [wp.ne']

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.HydroGerm
