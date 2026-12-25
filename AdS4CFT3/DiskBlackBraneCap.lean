import AdS4CFT3.DiskBlackBraneDepth
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smooth-axis shooting law of the exact extremal disk

The general depth bound does not encode the actual slope at the tip.
The radial equation enforces a removable singularity: both angular
factor and radial flux vanish at the smooth axis, and the derivative
of the latter has limit zero. This fixes `u'(1)=-m exp(3u(1))`.
In Poincaré cylindrical coordinates this becomes the invariant radial
bowing law `(zTip-z)/ρ² → (1-M zTip³)/(2 zTip)` from the interior.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

private theorem left_value {f : ℝ → ℝ} (h : ContinuousOn f (Ioc 0 1)) :
    Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) :=
  (h 1 ⟨zero_lt_one,le_rfl⟩).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLT zero_lt_one)

theorem force_path_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t => force t (load m t (u t)) (p t)) (Ioc 0 1) := by
  have k := path_load_cont s
  have d : ContinuousOn (fun t => 1-load m t (u t)) (Ioc 0 1) := continuousOn_const.sub k
  have n : ContinuousOn (fun t => 3*load m t (u t)*ang t*(1+t*p t)^2) (Ioc 0 1) :=
    (((continuousOn_const.mul k).mul path_ang_cont.continuousOn).mul
       ((continuousOn_const.add (continuousOn_id.mul s.regular)).pow 2))
  apply n.div
  · exact (((continuousOn_const.mul (continuousOn_id.pow 2)).mul (d.pow 2)).mul
      (continuous_sqrt.comp_continuousOn (path_gram_cont s)))
  · intro t ht
    exact (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1))
      (sq_pos_of_pos (sub_pos.mpr (s.exterior t ht))))
      (sqrt_pos.mpr (path_gram_pos s ht))).ne'

theorem radialFlux_left_deriv {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    HasDerivWithinAt (radialFlux m u p) 0 (Iic 1) 1 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo 0 1)
  · intro t ht
    exact (s.equation t ht).differentiableAt.differentiableWithinAt
  · exact ((flux_continuous s) 1 ⟨zero_lt_one,le_rfl⟩).mono Ioo_subset_Ioc_self
  · exact Ioo_mem_nhdsLT zero_lt_one
  · have h := left_value (force_path_cont s)
    have eq : force 1 (load m 1 (u 1)) (p 1)=0 := by simp [force,ang]
    rw [eq] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    exact (s.equation t ht).deriv.symm

/-- Bounded prefactor left after removing `1-t²` from the tip flux. -/
def smoothFlux (t k p : ℝ) : ℝ :=
  (taper t k*p+t*k)/((1-k)*t^2*sqrt (gram t k p))

theorem momentum_factor (t k p : ℝ) :
    momentum t k p = ang t * smoothFlux t k p := by
  unfold momentum smoothFlux coeffA coeffB
  by_cases hf : 1-k=0
  · simp [hf]
  by_cases hd : t^2*sqrt (gram t k p)=0
  · rw [mul_assoc (1-k),hd]; simp
  field_simp [hf] <;> ring

theorem smoothFlux_path_cont {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    ContinuousOn (fun t=>smoothFlux t (load m t (u t)) (p t)) (Ioc 0 1) := by
  have k := path_load_cont s
  have d : ContinuousOn (fun t => 1-load m t (u t)) (Ioc 0 1) := continuousOn_const.sub k
  apply (((path_taper_cont s).mul s.regular).add (continuousOn_id.mul k)).div
  · exact ((d.mul (continuousOn_id.pow 2)).mul
      (continuous_sqrt.comp_continuousOn (path_gram_cont s)))
  · intro t ht
    exact (mul_pos (mul_pos (sub_pos.mpr (s.exterior t ht)) (sq_pos_of_pos ht.1))
      (sqrt_pos.mpr (path_gram_pos s ht))).ne'

theorem slopeFlux_factor {m : ℝ} (u p : ℝ → ℝ) {t : ℝ} (h : t ≠ 1) :
    slope (radialFlux m u p) 1 t =
      -(t+1)*smoothFlux t (load m t (u t)) (p t) := by
  rw [slope_def_field,radialFlux,radialFlux,axis_momentum,sub_zero,momentum_factor]
  unfold ang
  field_simp [sub_ne_zero.mpr h] <;> ring

theorem axis_slope {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    p 1 = -load m 1 (u 1) := by
  have S := hasDerivWithinAt_iff_tendsto_slope.mp (radialFlux_left_deriv s)
  rw [Iic_sdiff_right] at S
  have h := left_value (smoothFlux_path_cont s)
  have T : Tendsto (fun t:ℝ => -(t+1)) (𝓝[<] 1) (𝓝 (-(1+1))) :=
    ((continuous_id.add continuous_const).neg.continuousAt.continuousWithinAt)
  have equal : Tendsto (slope (radialFlux m u p) 1) (𝓝[<] (1:ℝ))
      (𝓝 (-(1+1)*smoothFlux 1 (load m 1 (u 1)) (p 1))) := by
    apply (T.mul h).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (slopeFlux_factor u p (show t≠1 from ne_of_lt ht)).symm
  have E := tendsto_nhds_unique equal S
  have hK := s.exterior 1 ⟨zero_lt_one,le_rfl⟩
  simp only [smoothFlux,taper,ang,one_pow,sub_self,zero_mul,sub_zero,one_mul,
    axis_gram,sqrt_one,mul_one] at E
  field_simp [(sub_pos.mpr hK).ne'] at E
  linarith

theorem axis_tangent {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    HasDerivWithinAt u (p 1) (Iic 1) 1 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s:=Ioo 0 1)
  · intro t ht
    exact (s.tangent t ht).differentiableAt.differentiableWithinAt
  · exact (s.continuous 1 ⟨zero_le_one,le_rfl⟩).mono Ioo_subset_Icc_self
  · exact Ioo_mem_nhdsLT zero_lt_one
  · apply (left_value s.regular).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    exact (s.tangent t ht).deriv.symm

/-- Dimensionful graph coordinates; the square transverse coordinate is
smooth at the axis, unlike the radial coordinate itself. -/
def height (R : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := R*exp (u t)*t
def axisRadiusSq (R : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := (R*exp (u t))^2*ang t

theorem height_left_deriv {M R : ℝ} {u p : ℝ → ℝ} (s : Extremal (M*R^3) u p) :
    HasDerivWithinAt (height R u) (height R u 1*(1-M*(height R u 1)^3)) (Iic 1) 1 := by
  apply ((((axis_tangent s).exp).const_mul R).mul (hasDerivWithinAt_id 1 (Iic 1))).congr_deriv
  rw [axis_slope s]
  unfold height load
  have e : exp (3*u 1) = exp (u 1)^3 := by rw [←Real.exp_natCast_mul]; norm_num
  rw [e]; simp only [id_eq]
  ring

theorem radiusSq_left_deriv {m R : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    HasDerivWithinAt (axisRadiusSq R u) (-2*(height R u 1)^2) (Iic 1) 1 := by
  have A : HasDerivWithinAt ang (-2) (Iic (1:ℝ)) 1 := by
    apply (((hasDerivWithinAt_id 1 (Iic 1)).pow 2).const_sub 1).congr_deriv
    norm_num
  apply (((((axis_tangent s).exp).const_mul R).pow 2).mul A).congr_deriv
  simp [height,ang] <;> ring

/-- Actual cap bowing in a fixed exterior black brane, rather than a
power series in mass. In vacuum it reduces to `1/(2 zTip)`. -/
theorem cap_bowing {M R : ℝ} {u p : ℝ → ℝ} (s : Extremal (M*R^3) u p) (hR : 0<R) :
    Tendsto (fun t => (height R u 1-height R u t)/axisRadiusSq R u t)
      (𝓝[<] (1:ℝ)) (𝓝 ((1-M*(height R u 1)^3)/(2*height R u 1))) := by
  have a := hasDerivWithinAt_iff_tendsto_slope.mp (height_left_deriv s)
  have b := hasDerivWithinAt_iff_tendsto_slope.mp (radiusSq_left_deriv (R:=R) s)
  rw [Iic_sdiff_right] at a b
  have hp : 0 < height R u 1 := by simpa [height] using (mul_pos hR (exp_pos (u 1)))
  have nd : -2*(height R u 1)^2 ≠ 0 := by positivity
  have H := (a.neg).div b nd
  have eq : -(height R u 1*(1-M*(height R u 1)^3))/(-2*(height R u 1)^2) =
      (1-M*(height R u 1)^3)/(2*height R u 1) := by field_simp [hp.ne']
  rw [eq] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  change -(slope (height R u) 1 t) / slope (axisRadiusSq R u) 1 t = _
  rw [slope_def_field,slope_def_field]
  have z : axisRadiusSq R u 1=0 := by simp [axisRadiusSq,ang]
  rw [z,sub_zero]
  have r : 0 < axisRadiusSq R u t := mul_pos (sq_pos_of_pos (mul_pos hR (exp_pos _))) (ang_pos ht)
  field_simp [r.ne',sub_ne_zero.mpr ht.2.ne] <;> ring

#print axioms axis_slope
#print axioms height_left_deriv
#print axioms cap_bowing
end AdS4CFT3.DiskThermal.BlackBrane
