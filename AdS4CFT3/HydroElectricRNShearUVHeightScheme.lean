import AdS4CFT3.HydroElectricRNShearUVCausalResponse
/-!
# Matching the retarded height subtraction to the flat RN boundary scheme

The transfer height has derivative 1/f(1/r), not exactly one. The two
subtractions therefore differ by a finite real quadratic contact,
determined here from the actual RN metric. A cubically decaying tail
makes the finite constant convergent; it is not an adjustable
assumption in the positive-frequency comparison.
-/
noncomputable section
set_option maxHeartbeats 305000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def heightDefect (a r:ℝ):ℝ:=(Shear.shearP (speed a) r)⁻¹-1
def heightOffset (a:ℝ):ℝ:=(∫r in Ioi (2:ℝ),heightDefect a r)-1

theorem normalized_speed {r:ℝ} (rp:0<r) (a:ℝ):Shear.shearP (speed a) r=Tensor.black a (1/r):=by
  unfold Shear.shearP;rw [(speed_geometry rp a).1];field_simp [rp.ne']

theorem height_decay {a r:ℝ} (an:0≤a) (hot:a<3) (hr:2≤r):
    0≤heightDefect a r ∧ heightDefect a r≤8/r^3:=by
  have rp:0<r:=by linarith
  have z:0<1/r:=one_div_pos.mpr rp
  have h:1/r≤(1:ℝ)/2:=(div_le_div_iff₀ rp two_pos).mpr (by linarith)
  have B:=half_outside an hot z.le h
  let f:=Tensor.black a (1/r)
  have fp:0<f:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) B.1
  have F:heightDefect a r=(1-f)/f:=by
    unfold heightDefect;rw [normalized_speed rp];change f⁻¹-1=(1-f)/f
    field_simp [fp.ne'] <;>ring
  rw [F];refine ⟨div_nonneg B.2.1 fp.le,?_⟩
  apply (div_le_iff₀ fp).mpr
  have E:4*(1/r)^3=(8/r^3)*(1/2):=by ring
  calc 1-f ≤4*(1/r)^3:=B.2.2
       _=(8/r^3)*(1/2):=E
       _≤(8/r^3)*f:=mul_le_mul_of_nonneg_left B.1 (by positivity)

theorem height_integrable {a:ℝ} (an:0≤a) (hot:a<3):IntegrableOn (heightDefect a) (Ioi (2:ℝ)):=by
  have K:IntegrableOn (fun r:ℝ=>8*r^(-3:ℝ)) (Ioi (2:ℝ)):=
    (integrableOn_Ioi_rpow_of_lt (show (-3:ℝ)< -1 by norm_num) (show (0:ℝ)<2 by norm_num)).const_mul 8
  have M:Measurable (heightDefect a):=by unfold heightDefect Shear.shearP speed poly;fun_prop
  apply K.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
  have rr:2<r:=hr;have rp:0<r:=by linarith
  obtain ⟨A,B⟩:=height_decay an hot rr.le
  rw [Real.norm_eq_abs,abs_of_nonneg A,Real.rpow_neg rp.le]
  norm_cast

theorem measured_height_offset {a:ℝ} (an:0≤a) (hot:a<3):
    Tendsto (fun r:ℝ=>Shear.height 1 (speed a) r-r) atTop (𝓝 (heightOffset a)):=by
  have I:=height_integrable an hot
  have L:=(intervalIntegral_tendsto_integral_Ioi (2:ℝ) I tendsto_id).sub_const 1
  apply L.congr';filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have D:IntervalIntegrable (heightDefect a) volume 2 r:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr;exact I.mono_set Ioc_subset_Ioi_self
  change (∫x in (2:ℝ)..r,heightDefect a x)-1=Shear.height 1 (speed a) r-r
  unfold Shear.height;rw [show (1:ℝ)+1=2 by norm_num]
  have id:(fun x=>(Shear.shearP (speed a) x)⁻¹)=fun x=>heightDefect a x+1:=by funext x;unfold heightDefect;ring
  rw [id,intervalIntegral.integral_add D intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
