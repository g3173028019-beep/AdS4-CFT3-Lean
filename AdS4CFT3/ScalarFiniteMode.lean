import AdS4CFT3.ScalarSymbol

/-! Finite-depth Fourier modes from the position-space bulk kernel: a convergent
Schwinger representation of the regular Bessel-K radial profile (without
postulating Bessel asymptotics or the positive-frequency Fourier kernel). -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT CFT.Riesz MeasureTheory Filter Set Real
open scoped RealInnerProductSpace Topology
noncomputable section

def modeProfile (s u : ℝ) : ℝ := (∫ t : ℝ in Ioi 0, t^(s-1)*exp (-t-u/t))/Gamma s

def physicalFrequencySq (ξ : E3) : ℝ := π^2*‖ξ‖^2 -- w = |k|²/4

private def schwinger (d z t : ℝ) (v : E3) := (t^(d-1)*exp (-(π*z^2*t)))*heat t v

private theorem time_value {d z : ℝ} (hd : 0<d) (hz : 0<z) (v : E3) :
    (∫ t in Ioi 0, schwinger d z t v) = mellinFactor d*(‖v‖^2+z^2)^(-d) := by
  have hden : 0<‖v‖^2+z^2 := by positivity
  calc
    _ = ∫ t : ℝ in Ioi 0, t^(d-1)*exp (-((π*(‖v‖^2+z^2))*t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
      unfold schwinger heat; dsimp only; rw [mul_assoc,←exp_add]; congr 2; ring
    _ = _ := by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hd (mul_pos pi_pos hden),one_div,
      ←rpow_neg_eq_inv_rpow,Real.mul_rpow pi_pos.le hden.le]; unfold mellinFactor; ring

private theorem space_value {d z t : ℝ} (ht : 0<t) :
    (∫ v : E3, schwinger d z t v) = t^(d-1-3/2)*exp (-(π*z^2*t)) := by
  unfold schwinger; rw [integral_const_mul,mass_heat ht,Real.rpow_sub ht (d-1) (3/2),Real.rpow_neg ht.le]; ring

private theorem joint_mode {s z : ℝ} (hs : 0<s) (hz : 0<z) (ξ : E3) :
    Integrable (fun p : ℝ×E3 => schwinger (3/2+s) z p.1 p.2*cosineSource ξ p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  let d := 3/2+s
  have hden : 0<π*z^2 := by positivity
  have hmeas : Measurable (Function.uncurry (schwinger d z)) := by
    change Measurable (fun p : ℝ×E3 => (p.1^(d-1)*exp (-(π*z^2*p.1)))*exp (-(π*‖p.2‖^2*p.1)))
    fun_prop
  have hpos (t : ℝ) (ht : 0<t) (v : E3) : 0≤schwinger d z t v :=
    mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (heat_nonneg _ _)
  have hj : Integrable (Function.uncurry (schwinger d z)) ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      change Integrable (schwinger d z t)
      apply Integrable.of_integral_ne_zero
      rw [space_value ht]; exact (mul_pos (rpow_pos_of_pos ht _) (exp_pos _)).ne'
    · have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hden
      have htI : IntegrableOn (fun t : ℝ => t^(s-1)*exp (-((π*z^2)*t))) (Ioi 0) :=
        Integrable.of_integral_ne_zero (hval ▸ (mul_pos (rpow_pos_of_pos (one_div_pos.mpr hden) s) (Gamma_pos_of_pos hs)).ne')
      apply htI.congr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      change t^(s-1)*exp (-(π*z^2*t))=∫ v, ‖schwinger d z t v‖
      simp_rw [Real.norm_of_nonneg (hpos t ht _),space_value ht,show d-1-3/2=s-1 by dsimp[d];ring]
  apply hj.mul_bdd (c:=1) (show Measurable (fun p : ℝ×E3 => cosineSource ξ p.2) by unfold cosineSource; fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun p => (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩ : |cosineSource ξ p.2|≤1))

private theorem rescale_time {s z : ℝ} (hz : 0<z) (ξ : E3) :
    (∫ t : ℝ in Ioi 0, t^(s-1)*exp (-(π*z^2*t)-(π*‖ξ‖^2)/t)) =
      (π*z^2)^(-s)*(∫ r : ℝ in Ioi 0, r^(s-1)*exp (-r-(physicalFrequencySq ξ*z^2)/r)) := by
  let A := π*z^2
  have hA : 0<A := mul_pos pi_pos (sq_pos_of_pos hz)
  let g (r : ℝ) := r^(s-1)*exp (-r-(physicalFrequencySq ξ*z^2)/r)
  have he (t : ℝ) (ht : 0<t) : t^(s-1)*exp (-(π*z^2*t)-(π*‖ξ‖^2)/t) = A^(1-s)*g (A*t) := by
    unfold g; rw [Real.mul_rpow hA.le ht.le]
    have hab : physicalFrequencySq ξ*z^2/(A*t)=(π*‖ξ‖^2)/t := by dsimp [physicalFrequencySq,A]; field_simp [hz.ne',pi_pos.ne']
    rw [hab,←mul_assoc,←mul_assoc,←rpow_add hA,show (1-s)+(s-1)=0 by ring,rpow_zero,one_mul]
  calc
    _ = ∫ t : ℝ in Ioi 0, A^(1-s)*g (A*t) := setIntegral_congr_fun measurableSet_Ioi he
    _ = A^(1-s)*(A⁻¹*(∫ r in Ioi 0, g r)) := by rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hA,mul_zero,smul_eq_mul]
    _ = _ := by rw [←mul_assoc,←rpow_neg_one,←rpow_add hA,show 1-s+-1= -s by ring]

/-- The origin value of the *actual convolution* for each Fourier mode at
strictly positive depth. Δ=3/2+s is on the standard branch and s has no
upper bound here. R(0)=1 is a boundary condition, not an input to the proof. -/
theorem finite_mode_profile {s z : ℝ} (hs : 0<s) (hz : 0<z) (ξ : E3) :
    z^(3/2+s-3)*sourcedField (3/2+s) (cosineSource ξ) 0 z = modeProfile s (physicalFrequencySq ξ*z^2) := by
  let d := 3/2+s
  have hd : 3/2<d := by dsimp[d]; linarith
  have hd0 : 0<d := by linarith
  let amp := fun v : E3 => (‖v‖^2+z^2)^(-d)*cosineSource ξ v
  have hN : 0<mellinFactor d := mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos hd0)
  have hM := kernelMass_pos hd
  have hI : mellinFactor d*(∫ v,amp v) =
      (π*z^2)^(-s)*(∫ r : ℝ in Ioi 0, r^(s-1)*exp (-r-(physicalFrequencySq ξ*z^2)/r)) := by
    calc
      _ = ∫ v : E3, ∫ t in Ioi 0, schwinger d z t v*cosineSource ξ v := by
        rw [←integral_const_mul]; apply integral_congr_ae
        refine Eventually.of_forall (fun v => ?_); dsimp only; rw [integral_mul_const,time_value hd0 hz]; dsimp [amp]; ring
      _ = ∫ t in Ioi 0, ∫ v : E3, schwinger d z t v*cosineSource ξ v := (integral_integral_swap (joint_mode hs hz ξ)).symm
      _ = ∫ t : ℝ in Ioi 0, t^(s-1)*exp (-(π*z^2*t)-(π*‖ξ‖^2)/t) := by
        apply setIntegral_congr_fun measurableSet_Ioi; intro t ht
        simp_rw [schwinger,mul_assoc]; rw [integral_const_mul,integral_const_mul,heat_cos ht]
        unfold heat; rw [show -(π*‖ξ‖^2*t⁻¹)= -((π*‖ξ‖^2)/t) by ring, sub_eq_add_neg (-(π*(z^2*t))) ((π*‖ξ‖^2)/t),exp_add]
        have he : t^(d-1)*t^(-(3/2:ℝ))=t^(s-1) := by rw [←rpow_add ht];congr 1;dsimp[d];ring
        rw [←he];ring
      _ = _ := rescale_time hz ξ
  have hraw : z^(d-3)*sourcedField d (cosineSource ξ) 0 z = z^(2*s)*(∫ v,amp v)/kernelMass d := by
    unfold sourcedField
    have hker (v : E3) : scalarBulkKernel d z 0 v*cosineSource ξ v=z^d*amp v := by
      rw [scalarBulkKernel_formula d hz,dist_zero_left,Real.div_rpow hz.le (by positivity),div_eq_mul_inv,
        ←Real.rpow_neg (by positivity : 0≤‖v‖^2+z^2)];dsimp[amp];ring
    simp_rw [hker];rw [integral_const_mul,←mul_div_assoc,←mul_assoc,←rpow_add hz,show d-3+d=2*s by dsimp[d];ring]
  have hNM : mellinFactor d*kernelMass d=π^(-s)*Gamma s := by
    unfold mellinFactor; rw [kernelMass_gamma hd,show d-3/2=s by dsimp[d];ring]
    have hp : π^(-d)*π^(3/2:ℝ)=π^(-s) := by rw [←rpow_add pi_pos];congr 1;dsimp[d];ring
    rw [←hp]; field_simp [(Gamma_pos_of_pos hd0).ne']
  have hfact : z^(2*s)*(π*z^2)^(-s) = π^(-s) := by
    rw [Real.mul_rpow pi_pos.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];push_cast
    calc
      _ = π^(-s)*(z^(2*s)*z^(2*(-s))) := by ring
      _ = _ := by rw [←rpow_add hz,show 2*s+2*(-s)=0 by ring];simp
  change z^(d-3)*sourcedField d (cosineSource ξ) 0 z=_
  rw [hraw]; unfold modeProfile
  calc
    _ = z^(2*s)*(mellinFactor d*(∫ v,amp v))/(mellinFactor d*kernelMass d) := by field_simp [hN.ne',hM.ne']
    _ = _ := by rw [hI,hNM,←mul_assoc,hfact];field_simp [(rpow_pos_of_pos pi_pos (-s)).ne']

#print axioms finite_mode_profile
end
end AdS4CFT3.Scalar
