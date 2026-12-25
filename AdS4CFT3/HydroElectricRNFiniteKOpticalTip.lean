import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# The actual compact RN tortoise phase and its divergent tip

The tortoise depth is the integral of 1/f, with zero at the AdS
boundary. This is the same depth as Planar.DC.depth in the charged
master reduction. We need more than its local derivative here:
the lower logarithmic bound proves genuine attenuation when Re s>0,
whereas at real frequency the same phase has modulus exactly one.
-/
noncomputable section
open Real Set Filter Complex MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def depth (a u:ℝ):ℝ:=∫v in (0:ℝ)..u,(f a v)⁻¹

lemma depthD {a u:ℝ} (ha:0≤a) (hot:a<3) (hu:u∈Ico (0:ℝ) 1):
    HasDerivAt (depth a) (1/f a u) u:=by
  have m:Measurable (fun v:ℝ=>(f a v)⁻¹):=(show Continuous (f a) by unfold f;fun_prop).measurable.inv
  rw [one_div];apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hu.1];intro v V
    exact ((fp_is_deriv a v).continuousAt.inv₀ (exterior_positive ha hot ⟨V.1,V.2.trans_lt hu.2⟩).ne').continuousWithinAt
  · exact m.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (fp_is_deriv a u).continuousAt.inv₀ (exterior_positive ha hot hu).ne'

lemma f_upper {a u:ℝ} (ha:0≤a) (hu:u∈Ico (0:ℝ) 1):f a u≤3*(1-u):=by
  rw [exterior_factor]
  have m:0≤a*u^3:=mul_nonneg ha (pow_nonneg hu.1 3)
  have u2:u^2≤u:=by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2.le)]
  have b:1+u+u^2-a*u^3≤3:=by linarith [hu.2]
  nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu.2.le)]

theorem logarithmic_depth_bound {a u:ℝ} (ha:0≤a) (hot:a<3) (hu:u∈Ico (0:ℝ) 1):
    -Real.log (1-u)/3≤depth a u:=by
  let F:=fun t:ℝ=>depth a t+Real.log (1-t)/3
  have D:∀t∈Ico (0:ℝ) 1,HasDerivAt F (1/f a t-1/(3*(1-t))) t:=by
    intro t T
    have q:=(((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).log
      (sub_ne_zero.mpr T.2.ne')).div_const 3
    apply ((depthD ha hot T).fun_add q).congr_deriv
    field_simp [sub_ne_zero.mpr T.2.ne'] <;>ring
  have M:MonotoneOn F (Ico 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t T;exact (D t T).continuousAt.continuousWithinAt
    · intro t T;exact (D t (interior_subset T)).differentiableAt.differentiableWithinAt
    · intro t T;have W:=interior_subset T
      rw [(D t W).deriv]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (exterior_positive ha hot W) (f_upper ha W))
  have h:=M (show (0:ℝ)∈Ico 0 1 by norm_num) hu hu.1
  have F0:F 0=0:=by simp [F,depth]
  rw [F0] at h
  unfold F at h;linarith

lemma distance_tip:
    Tendsto (fun u:ℝ=>1-u) (𝓝[<](1:ℝ)) (𝓝[>](0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have t:Tendsto (fun u:ℝ=>u) (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using t.const_sub (1:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with u (U:u<1)
    exact sub_pos.mpr U

theorem depth_tip {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (depth a) (𝓝[<](1:ℝ)) atTop:=by
  have l:=Real.tendsto_log_nhdsGT_zero.comp distance_tip
  have N:=tendsto_neg_atBot_atTop.comp l
  have B:Tendsto (fun u:ℝ=>-Real.log (1-u)/3) (𝓝[<](1:ℝ)) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using N.atTop_mul_const (by norm_num:0<(3:ℝ)⁻¹)
  apply tendsto_atTop_mono' _ _ B
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
  exact logarithmic_depth_bound ha hot ⟨U.1.le,U.2⟩

def phase (a:ℝ) (s:ℂ) (u:ℝ):ℂ:=Complex.exp (-s*(depth a u:ℂ))

lemma phaseD {a u:ℝ} (ha:0≤a) (hot:a<3) (hu:u∈Ico (0:ℝ) 1) (s:ℂ):
    HasDerivAt (phase a s) (-s*((f a u)⁻¹:ℝ)*phase a s u) u:=by
  apply ((((depthD ha hot hu).ofReal_comp).const_mul (-s)).cexp).congr_deriv
  simp only [one_div,phase];ring

lemma phase_norm (a:ℝ) (s:ℂ) (u:ℝ):
    ‖phase a s u‖=Real.exp (-s.re*depth a u):=by
  unfold phase;rw [Complex.norm_exp];simp [Complex.mul_re]

theorem phase_decay {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (hs:0<s.re):
    Tendsto (phase a s) (𝓝[<](1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have E:=Real.tendsto_exp_atBot.comp ((depth_tip ha hot).const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  simpa only [phase_norm,Function.comp_def] using E

theorem phase_real_axis (a:ℝ) {s:ℂ} (hs:s.re=0) (u:ℝ):
    normSq (phase a s u)=1:=by
  rw [normSq_eq_norm_sq,phase_norm,hs];simp

theorem phase_boundary {a:ℝ} (ha:0≤a) (hot:a<3) (s:ℂ):
    Tendsto (phase a s) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have B:ContinuousAt (phase a s) (0:ℝ):=(phaseD ha hot (by norm_num) s).continuousAt
  have q:phase a s 0=1:=by simp [phase,depth]
  rw [←q];exact B.tendsto.mono_left nhdsWithin_le_nhds

end AdS4CFT3.Planar.Hydro.FiniteKStability
