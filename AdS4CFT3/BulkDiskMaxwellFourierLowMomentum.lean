import AdS4CFT3.BulkDiskMaxwellFourierExactMoment

/-!
# Exact long-wavelength response, without expanding a singular quotient

Use cosh(2kz)−1=2 sinh²(kz). The removable sinh(x)/x factor
extends continuously to one at zero; its joint continuity controls
the entire wedge integral. The resulting first gradient correction
agrees with the independently integrated affine field, but applies
to a pair of complete finite-momentum solutions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier

def sinhc (x : ℝ) := if x=0 then 1 else sinh x/x
def regularCorrection (R k z : ℝ) := polynomial R z*2*z^2*sinhc (k*z)^2

theorem sinhc_cont : Continuous sinhc := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases X:x=0
  · subst x; have H:=hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sinh (0:ℝ))
    rw [cosh_zero] at H
    have J : Tendsto sinhc (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      apply H.congr'; filter_upwards [self_mem_nhdsWithin] with y Y
      have yn : y≠0:=Y
      rw [slope_def_field,sinh_zero,sub_zero,sub_zero,sinhc,if_neg yn]
    have E : sinhc 0=1 := by simp [sinhc]
    rw [continuousAt_iff_punctured_nhds,E]; exact J
  · have J : sinhc =ᶠ[𝓝 x] (fun y=>sinh y/y) := by
      filter_upwards [eventually_ne_nhds X] with y Y; simp [sinhc,Y]
    exact (continuous_sinh.continuousAt.div continuousAt_id X).congr J.symm

theorem square_factor (k z : ℝ) : (k*z)*sinhc (k*z)=sinh (k*z) := by
  by_cases K:k*z=0
  · simp [K]
  · unfold sinhc; rw [if_neg K]
    calc _=sinh (k*z)*((k*z)/(k*z)) := by ring
         _=_ := by rw [div_self K,mul_one]

theorem regular_difference {k : ℝ} (K : k≠0) (R z : ℝ) :
    (polynomial R z*cosh (2*k*z)-polynomial R z)/k^2=regularCorrection R k z := by
  have H:=cosh_sq_sub_sinh_sq (k*z)
  have C : cosh (2*k*z)-1=2*sinh (k*z)^2 := by
    rw [show 2*k*z=2*(k*z) by ring,cosh_two_mul]; linarith only [H]
  have T : sinh (k*z)^2=(k*z)^2*sinhc (k*z)^2 := by rw [←square_factor]; ring
  unfold regularCorrection; rw [←mul_sub_one,C,T]; field_simp [K] <;> ring

theorem moment_second_order {R : ℝ} (rp : 0<R) :
    Tendsto (fun k:ℝ=>(moment R (2*k)-moment R 0)/k^2) (𝓝[≠] (0:ℝ)) (𝓝 (16*R^7/105)) := by
  have B : Continuous (fun p:ℝ×ℝ=>regularCorrection R p.1 p.2) := by
    unfold regularCorrection polynomial; exact ((((continuous_const.sub (continuous_snd.pow 2)).pow 2).mul_const 2).mul
      (continuous_snd.pow 2)).mul ((sinhc_cont.comp (continuous_fst.mul continuous_snd)).pow 2)
  have C:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=regularCorrection R) (μ:=volume) B 0 R
  have V : (∫z in (0:ℝ)..R,regularCorrection R 0 z)=16*R^7/105 := by
    have W:=AdS4CFT3.BulkDiskModular.eval_moment (p:=(2:ℝ)) rp (by norm_num)
    norm_num [wedgeMoment,Real.rpow_ofNat] at W
    calc _=2*(∫z in (0:ℝ)..R,z^2*(R^2-z^2)^2) := by
           rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro z _; simp [regularCorrection,polynomial,sinhc]; ring
         _=_ := by rw [W]; ring
  rw [←V]; apply (C.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with k N
  have K : k≠0:=N
  unfold moment
  have P (a : ℝ) : IntervalIntegrable (fun z=>polynomial R z*cosh (a*z)) volume 0 R := by
    apply Continuous.intervalIntegrable; unfold polynomial; fun_prop
  rw [←intervalIntegral.integral_sub (P _) (P _),←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro z _
  simp only [zero_mul,cosh_zero,mul_one]; exact (regular_difference K R z).symm

theorem normalized_low_k {R : ℝ} (rp : 0<R) :
    Tendsto (fun k:ℝ=>(moment R (2*k)/moment R 0-1)/k^2) (𝓝[≠] (0:ℝ)) (𝓝 (2*R^2/7)) := by
  have P : moment R 0≠0 := by rw [zero_value rp]; positivity
  have H:=(moment_second_order rp).div_const (moment R 0)
  have E : (16*R^7/105)/moment R 0=2*R^2/7 := by rw [zero_value rp]; field_simp [rp.ne']; ring
  rw [E] at H; apply H.congr; intro k
  field_simp [P] <;> ring

#print axioms sinhc_cont
#print axioms moment_second_order
#print axioms normalized_low_k
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
