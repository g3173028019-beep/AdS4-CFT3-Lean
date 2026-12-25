import AdS4CFT3.ThermalHairZeroCycleFlux

/-!
# Observable horizon-field variation controlled by initial null energy

Absorption measures the square of the horizon velocity. A finite
time-domain solution with homogeneous boundary source consequently
has a quantitative bound on its total change of scalar horizon value.
The horizon trace must genuinely differentiate to the absorbed
velocity; no derivative of a merely pointwise limit is assumed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qChar_horizon_variation {t0 t1 : ℝ} {b d : ℝ→ℝ} (T : t0<t1) (C : Continuous d)
    (J : ∀ t,HasDerivAt b (d t) t) :
    (b t1-b t0)^2≤(t1-t0)*(∫t in t0..t1,(d t)^2) := by
  let a:=(b t1-b t0)/(t1-t0)
  have v:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>J t) (C.intervalIntegrable (μ:=volume) t0 t1)
  have zero:=intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t=>(d t-a)^2) T.le (fun _ _=>sq_nonneg _)
  have E:(fun t=>(d t-a)^2)=(fun t=>((d t)^2-(2*a)*d t)+a^2):=by funext t; ring
  have c:Continuous (fun t=>(d t)^2-2*a*d t):=(C.pow 2).sub (C.const_mul _)
  have w:Continuous (fun t=>(d t)^2):=C.pow 2
  rw [E,intervalIntegral.integral_add (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (w.intervalIntegrable _ _) ((C.const_mul (2*a)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,v,intervalIntegral.integral_const,smul_eq_mul] at zero
  have p:=sub_pos.mpr T
  have A:a*(t1-t0)=b t1-b t0:=div_mul_cancel₀ _ p.ne'
  have bd:=mul_nonneg zero p.le
  nlinarith only [bd,congrArg (fun z : ℝ=>z^2) A,congrArg (fun z : ℝ=>2*(b t1-b t0)*z) A]

theorem qChar_sourceless_horizon_change {R μ κ t0 t1 E0 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
    {α β dα dβ d p b : ℝ→ℝ} (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p) (T : t0<t1) (C : Continuous d)
    (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))
    (F1 : QBFQuadraticTrial R μ (H t1) (α t1) (β t1)) (K : z.response/z.source≤κ)
    (off : ∀ t∈Icc t0 t1,β t=κ*α t) (J : ∀ t,HasDerivAt b (d t) t) :
    R^2*(b t1-b t0)^2≤(t1-t0)*E0 := by
  have inner:=qChar_horizon_velocity_estimate A N Y T.le E F1 K off
  have H:=qChar_horizon_variation T C J
  have lim:=H.trans (mul_le_mul_of_nonneg_left inner (sub_nonneg.mpr T.le))
  rw [←mul_div_assoc] at lim
  have l:=(le_div_iff₀ (sq_pos_of_pos N.radius)).mp lim
  linarith only [l]

#print axioms qChar_sourceless_horizon_change
end
end AdS4CFT3.Scalar.Thermal
