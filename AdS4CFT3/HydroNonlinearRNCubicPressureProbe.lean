import AdS4CFT3.HydroNonlinearRNCubicWaveMatch
import AdS4CFT3.HydroNonlinearRNLightconeBalance

/-!
# A one-sided cubic pressure signature measurable on asymptotic spectra

Start with isobaric counterstreams of signed rapidities ±u (v>0
means collision, v<0 separation). On separation the log central-
pressure gain is exactly linear. On collision its first nonlinear
term is negative and cubic, with coefficient −1/(16√2). The observable
below is formed from two actual UV-renormalized response spectra at
nonzero physical momenta, not an acoustic fit to a transient front.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def logGain (u : ℝ) := if 0<u then Real.log (collisionContrast u) else u/waveSlope

theorem inverse_gain (u : ℝ) : waveCurve (logGain u)=u := by
  by_cases p:0<u
  · obtain ⟨c,h⟩:=measured_contrast p
    rw [logGain,if_pos p,compression_side (Real.log_pos c).le,←compression_matches_front,
      Real.exp_log (zero_lt_one.trans c),h]
  · rw [logGain,if_neg p,expansion_side (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt p) waveSlope_pos.le)]
    field_simp [waveSlope_pos.ne']

theorem isobaric_midpoint {Q r X s u P R Y S w : ℝ} (rp : 0<r) (sp : 0<s)
    (p : RN.pressure Q r=RN.pressure X s) (Pp : RN.pressure P R=RN.pressure Y S)
    (L : WaveLink Q r u P R w) (K : WaveLink X s u Y S (-w)) :
    w=0 ∧ Real.log (RN.pressure P R/RN.pressure Q r)=logGain u := by
  have a:=wave_implies_law rp L; have b:=wave_implies_law sp K
  rw [←p,←Pp] at b
  have e:w=0 := by linarith only [a,b]
  refine ⟨e,wave_curve_strict.injective ?_⟩; rw [inverse_gain,←a,e,sub_zero]

theorem contrast_seed : collisionContrast 0=1 := by norm_num [collisionContrast,collisionRoot]
theorem contrast_continuous : Continuous collisionContrast := by unfold collisionContrast collisionRoot; fun_prop

theorem gain_small_positive :
    Tendsto (fun u:ℝ=>Real.log (collisionContrast u)) (𝓝[>] 0) (𝓝[≠] 0) := by
  have C:=contrast_continuous.continuousAt (x:=0)
  have l:=C.log (by rw [contrast_seed]; norm_num)
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · simpa [contrast_seed] using l.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Real.log_pos (measured_contrast hx).1).ne'

theorem inverse_linear_response :
    Tendsto (fun u:ℝ=>Real.log (collisionContrast u)/u) (𝓝[>] 0) (𝓝 (1/waveSlope)) := by
  have A:HasDerivAt compressCurve waveSlope 0 := by simpa using shock_slope 0
  have D:Tendsto (fun l:ℝ=>compressCurve l/l) (𝓝[≠] 0) (𝓝 waveSlope) := by
    apply (hasDerivAt_iff_tendsto_slope.mp A).congr; intro x; simp [slope_def_field]
  have t:=(D.comp gain_small_positive).inv₀ waveSlope_pos.ne'
  rw [←one_div] at t; apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨p,e⟩:=measured_contrast hu
  change (compressCurve (Real.log (collisionContrast u))/Real.log (collisionContrast u))⁻¹=_
  rw [←compression_matches_front,Real.exp_log (zero_lt_one.trans p),e,inv_div]

theorem pressure_cubic_coefficient :
    -(waveSlope/216)*(1/waveSlope)^3/waveSlope= -1/(16*Real.sqrt 2) := by
  unfold waveSlope; have n:Real.sqrt 2≠0 := by positivity
  field_simp [n]
  have h:Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  nlinarith only [h,show Real.sqrt 2^3=2*Real.sqrt 2 by rw [pow_succ,h]]

theorem inverse_cubic_response :
    Tendsto (fun u:ℝ=>(logGain u-u/waveSlope)/u^3) (𝓝[>] 0) (𝓝 (-1/(16*Real.sqrt 2))) := by
  have X:=(compressive_cubic.comp gain_small_positive).neg
  have T:=(X.mul (inverse_linear_response.pow 3)).div_const waveSlope
  rw [pressure_cubic_coefficient] at T; apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have H:0<u := hu
  obtain ⟨p,e⟩:=measured_contrast H
  let l:=Real.log (collisionContrast u)
  have pos:0<l := Real.log_pos p
  change (-((compressCurve l-waveSlope*l)/l^3)*(l/u)^3)/waveSlope=_
  rw [logGain,if_pos H]
  change _=(l-u/waveSlope)/u^3
  have E:compressCurve l=u := by unfold l; rw [←compression_matches_front,Real.exp_log (zero_lt_one.trans p),e]
  rw [E]; field_simp [pos.ne',H.ne',waveSlope_pos.ne']; ring

theorem expansion_linear_exact {u : ℝ} (neg : u≤0) : logGain u-u/waveSlope=0 := by
  rw [logGain,if_neg (not_lt.mpr neg),sub_self]

/-- A nonsymmetric charge assignment is allowed: the universal log
pressure coefficient does not depend on either charge label. -/
theorem measured_inverse_cubic {Q r X s K H : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    (k : K≠0) (h : H≠0) {u P R Y S : ℕ → ℝ} (up : ∀n,0<u n) (ut : Tendsto u atTop (𝓝 0))
    (C : ∀n,Collision Q r X s (u n) (P n) (R n) (Y n) (S n)) :
    Tendsto (fun n=>(Real.log (pressureReading H (dimensionalAxis (C n).left_rest.subextremal (R n) H)/
      pressureReading K (dimensionalAxis hot r K))-u n/waveSlope)/u n^3) atTop (𝓝 (-1/(16*Real.sqrt 2))) := by
  have U:Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ut,Eventually.of_forall up⟩
  apply (inverse_cubic_response.comp U).congr; intro n
  obtain ⟨pp,_⟩:=one_point_readback qp rp hot k
  obtain ⟨p,_⟩:=one_point_readback (C n).left_rest.positive_charge (C n).left_rest.positive_radius (C n).left_rest.subextremal h
  rw [p,pp,(C n).left_rest.pressure_ratio,mul_div_cancel_right₀ _ (by unfold RN.pressure; positivity)]
  simp [Function.comp_apply,logGain,up n]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
