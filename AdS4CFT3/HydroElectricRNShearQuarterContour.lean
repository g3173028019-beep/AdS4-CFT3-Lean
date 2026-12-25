import AdS4CFT3.HydroSpectralRectangleCauchy
/-!
# A positive-frequency retarded contour using Euclidean reality

Tensor response is holomorphic inside the retarded half-plane and only
continuous on the oscillatory boundary. Closing in its *first quadrant*
uses reality on the positive Euclidean axis and needs neither an analytic
extension across the cut nor a separately postulated reflection identity.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Quarter
open AdS4CFT3.Planar.Hydro.Spectral.Rectangle

def half:Set ℂ:={z|0≤z.re}
def inside:Set ℂ:={z|0<z.re}

theorem top_edge_bound {F:ℂ→ℂ} {C B R:ℝ} (cn:0≤C) (tail:QuadraticTail F C B)
    (br:B≤R) (rp:0<R) {z:ℂ} (p:0≤z.re) (nr:R≤‖z‖):‖F z‖≤C/R^2:=
  (tail z p (br.trans nr)).trans (div_le_div_of_nonneg_left cn (sq_pos_of_pos rp) ((sq_le_sq₀ rp.le (norm_nonneg _)).mpr nr))

theorem quarter_bound {F:ℂ→ℂ} {C B R:ℝ} (cn:0≤C) (tail:QuadraticTail F C B)
    (co:ContinuousOn F half) (di:DifferentiableOn ℂ F inside)
    (real:∀x:ℝ,0≤x→(F (x:ℂ)).im=0) (br:B≤R) (rp:0<R):
    |(∫y in (0:ℝ)..R,F (point 0 y)).re|≤2*C/R:=by
  let top:=∫x in (0:ℝ)..R,F (point x R)
  let right:=∫y in (0:ℝ)..R,F (point R y)
  let bottom:=∫x in (0:ℝ)..R,F (point x 0)
  let axis:=∫y in (0:ℝ)..R,F (point 0 y)
  have bound (f:ℝ→ℂ) (h:∀t∈Ioc (0:ℝ) R,‖f t‖≤C/R^2):‖∫t in (0:ℝ)..R,f t‖≤C/R:=by
    have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=R) (C:=C/R^2)
      (f:=f) (by simpa only [uIoc_of_le rp.le] using h)
    rw [sub_zero,abs_of_pos rp] at e;exact e.trans_eq (by field_simp [rp.ne'])
  have T:‖top‖≤C/R:=bound _ fun x hx=>top_edge_bound cn tail br rp (by simpa using hx.1.le)
    (by simpa only [abs_of_pos rp] using point_norm_y x R)
  have H:‖right‖≤C/R:=bound _ fun y _=>top_edge_bound cn tail br rp (by simpa using rp.le)
    (by simpa only [abs_of_pos rp] using point_norm_x R y)
  have Z:=Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F (point 0 0) (point R R)
    (co.mono (fun z hz=>by have p:=hz.1;simp only [point_re,uIcc_of_le rp.le] at p;exact p.1))
    (di.mono (fun z hz=>by have p:=hz.1;simp only [point_re,min_eq_left rp.le,max_eq_right rp.le] at p;exact p.1))
  simp only [point_re,point_im,smul_eq_mul] at Z
  change bottom-top+I*right-I*axis=0 at Z
  have imBottom:bottom.im=0:=by
    have I:IntegrableOn (fun x:ℝ=>F (point x 0)) (Ioc (0:ℝ) R):=
      ((co.comp (show ContinuousOn (fun x:ℝ=>point x 0) (Icc (0:ℝ) R) by unfold point;fun_prop)
        (fun x hx=>by change 0≤(point x 0).re;simpa using hx.1)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    unfold bottom;rw [intervalIntegral.integral_of_le rp.le,←show (∫x in Ioc (0:ℝ) R,(F (point x 0)).im)=(∫x in Ioc (0:ℝ) R,F (point x 0)).im from integral_im I]
    apply integral_eq_zero_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    change (F (point x 0)).im=0
    simpa only [point,Complex.ofReal_zero,zero_mul,add_zero] using real x hx.1.le
  have eq:=congrArg Complex.im Z
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,Complex.zero_im,imBottom] at eq
  have r:axis.re=right.re-top.im:=by linarith only [eq]
  change |axis.re|≤_;rw [r];calc
    |right.re-top.im|≤|right.re|+|top.im|:=abs_sub _ _
    _≤C/R+C/R:=add_le_add ((Complex.abs_re_le_norm _).trans H) ((Complex.abs_im_le_norm _).trans T)
    _=2*C/R:=by ring

theorem vanishing {F:ℂ→ℂ} {C B:ℝ} (cn:0≤C) (tail:QuadraticTail F C B)
    (co:ContinuousOn F half) (di:DifferentiableOn ℂ F inside)
    (real:∀x:ℝ,0≤x→(F (x:ℂ)).im=0):
    IntegrableOn (fun y:ℝ=>F (point 0 y)) (Ioi 0) ∧ (∫y in Ioi (0:ℝ),F (point 0 y)).re=0:=by
  have c:Continuous (fun y:ℝ=>F (point 0 y)):=co.comp_continuous (by unfold point;fun_prop)
    (fun y=>by change 0≤(point 0 y).re;simp)
  have i:IntegrableOn (fun y:ℝ=>F (point 0 y)) (Ioi 0):=(axis_integrable cn c tail).integrableOn
  have t:=Complex.continuous_re.continuousAt.tendsto.comp (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id)
  refine ⟨i,tendsto_nhds_unique t ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs,Function.comp_def]
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _
    (show Tendsto (fun R:ℝ=>2*C/R) atTop (𝓝 0) by simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (2*C))
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop (0:ℝ)] with R br rp using quarter_bound cn tail co di real br rp

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Quarter
