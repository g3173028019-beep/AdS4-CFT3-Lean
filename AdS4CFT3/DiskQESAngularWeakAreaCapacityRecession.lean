import AdS4CFT3.DiskQESAngularWeakAreaLinearCapacity

/-!
# Exact recession function of the physical nonlinear weak area
For each finite-capacity direction v, the actual
square-root area at large positive amplitude satisfies
A[cv]/c → ∫ sqrt(v_r²+v_φ²)/t.
This is a true weighted total-variation recession
function of the complete weak area. The proof uses
the pointwise exact induced-area formula and genuine
integrable capacity domination, not a large-amplitude
formal expansion or an assumed global gradient bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_area_capacity_recession_pointwise {t : ℝ} (T : 0<t) (r a : ℝ):
    Tendsto (fun c:ℝ=>damped 1 t (((c*r)^2+(c*a)^2)/2)/c) atTop
      (𝓝 (sqrt (r^2+a^2)/t)) := by
  let q:=r^2+a^2
  have Q:0≤q:=by unfold q;positivity
  have L: Tendsto (fun c:ℝ=>c⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have B:Tendsto (fun c:ℝ=>sqrt (c⁻¹^2+t^2*q)) atTop (𝓝 (sqrt (t^2*q))):=by
    have E: Tendsto (fun c:ℝ=>c⁻¹^2+t^2*q) atTop (𝓝 (t^2*q)):=by
      simpa using (L.pow 2).add_const (t^2*q)
    exact continuous_sqrt.continuousAt.tendsto.comp E
  have C:= (B.sub L).div_const (t^2)
  have E:sqrt (t^2*q)=t*sqrt q:=by
    rw [sqrt_mul (sq_nonneg t),sqrt_sq T.le]
  rw [E,sub_zero] at C
  have K:t*sqrt q/t^2=sqrt q/t:=by field_simp [T.ne']
  rw [K] at C
  apply C.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c C0
  have F:sqrt (c⁻¹^2+t^2*q)=sqrt (1+t^2*c^2*q)/c:=by
    rw [show c⁻¹^2+t^2*q=(1+t^2*c^2*q)/c^2 by field_simp [C0.ne'] <;> ring]
    rw [sqrt_div (by positivity),sqrt_sq C0.le]
  rw [F,physical_damped_one_rationalized T (by positivity)]
  have Z:1+2*t^2*(((c*r)^2+(c*a)^2)/2)=1+t^2*c^2*q:=by unfold q;ring
  rw [Z]
  field_simp [T.ne',C0.ne']

theorem actual_weak_area_capacity_recession (v : DiskEnergyHilbert)
    (I : Integrable (actualWeakTestCapacityDensity v) diskMeasure):
    Tendsto (fun c:ℝ=>weakPhysicalAreaDefect (c • v)/c) atTop (𝓝 (actualWeakTestCapacity v)) := by
  let f:=fun (c:ℝ) (x:ℝ×ℝ)=>damped 1 x.1 (((c*v 0 x)^2+(c*v 1 x)^2)/2)/c
  have J:Tendsto (fun c=>∫x,f c x ∂diskMeasure) atTop
      (𝓝 (∫x,actualWeakTestCapacityDensity v x ∂diskMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (actualWeakTestCapacityDensity v)
    · apply Eventually.of_forall
      intro c
      have R:AEMeasurable (fun x=>v 0 x) diskMeasure:=(Lp.memLp (v 0)).aestronglyMeasurable.aemeasurable
      have A:AEMeasurable (fun x=>v 1 x) diskMeasure:=(Lp.memLp (v 1)).aestronglyMeasurable.aemeasurable
      have D:=(((R.const_mul c).pow_const (2:ℕ)).add ((A.const_mul c).pow_const (2:ℕ))).div_const 2
      exact (((damped_cont 1).measurable.comp_aemeasurable (measurable_fst.aemeasurable.prodMk D)).div_const c).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c C
      filter_upwards [ae_actual_depth] with x X
      unfold f actualWeakTestCapacityDensity
      obtain ⟨N,_⟩:=damping_bounds (show 0≤((c*v 0 x)^2+(c*v 1 x)^2)/2 by positivity) 1 x.1
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg N C.le)]
      apply (div_le_iff₀ C).mpr
      have B:=actual_area_sqrt_linear_bound X.1 (v 0 x) (v 1 x) c
      rw [abs_of_pos C] at B
      simpa only [mul_comm c] using B
    · exact I
    · filter_upwards [ae_actual_depth] with x X
      exact actual_area_capacity_recession_pointwise X.1 (v 0 x) (v 1 x)
  apply J.congr
  intro c
  unfold f weakPhysicalAreaDefect
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (v 0),Lp.coeFn_smul c (v 1)] with x R A
  unfold weakPhysicalAreaDensity weakJacobiDensity
  change _=damped 1 x.1 ((((c • v 0:DiskGradientL2) x)^2+((c • v 1:DiskGradientL2) x)^2)/2)/c
  rw [R,A,Pi.smul_apply,Pi.smul_apply]
  rfl

#print axioms actual_weak_area_capacity_recession
end AdS4CFT3.DiskQES.Angular
