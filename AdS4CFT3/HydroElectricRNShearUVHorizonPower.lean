import AdS4CFT3.HydroElectricRNShearUVRNClock
/-!
# Vanishing of the *selected* Euclidean mode at the RN horizon

The finite EF field tends to one; it is not the vanishing Euclidean
field itself. The actual static field carries (r−1)^[k/(3−a)].
For k>3−a its first derivative, the selected momentum, and its
derivative all vanish. Thus in precisely the high-frequency regime
of the UV theorem the physical mode belongs to the C¹ energy class.
-/
noncomputable section
set_option maxHeartbeats 340000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def dampingFactor (a k r:ℝ):ℝ:=Real.exp (k*time a r)
def indexH (a k:ℝ):ℝ:=k/(3-a)
def regularAmplitude (a k r:ℝ):ℝ:=Real.exp (k*regularTime a r)
def realEF {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=(actualEF hot k r).re
def realEFD {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=(deriv (actualEF hot k) r).re
def wave {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=(actualStatic hot k r).re
def waveP {a:ℝ} (hot:a<3) (k r:ℝ):ℝ:=(Jost.momentum (Jost.principal (speed a)) (actualStatic hot k) r).re

theorem exact_factor {a k r:ℝ} (hr:1<r):
    dampingFactor a k r=(r-1)^(indexH a k)*regularAmplitude a k r:=by
  unfold dampingFactor indexH regularAmplitude time
  rw [Real.rpow_def_of_pos (sub_pos.mpr hr),←Real.exp_add]
  congr 1;ring

theorem regular_amplitude_limit {a:ℝ} (hot:a<3) (k:ℝ):
    Tendsto (regularAmplitude a k) (𝓝[>](1:ℝ)) (𝓝 1):=by
  have H: Tendsto (regularTime a) (𝓝[>](1:ℝ)) (𝓝 0):=by
    simpa only [regularTime,intervalIntegral.integral_same] using (regularity_clock hot).2.1.tendsto
  change Tendsto (fun r=>Real.exp (k*regularTime a r)) _ _
  simpa only [mul_zero,Real.exp_zero] using (H.const_mul k).rexp

theorem tip_power {p:ℝ} (hp:0<p):
    Tendsto (fun r:ℝ=>(r-1)^p) (𝓝[>]1) (𝓝 0):=by
  have x:Tendsto (fun r:ℝ=>r-1) (𝓝[>]1) (𝓝 0):=by
    have R:Tendsto (fun r:ℝ=>r) (𝓝[>]1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using R.sub_const 1
  have e:=(Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp x
  simpa only [Real.zero_rpow hp.ne',Function.comp_def] using e

theorem factor_limit {a k:ℝ} (hot:a<3) (kp:0<k):
    Tendsto (dampingFactor a k) (𝓝[>](1:ℝ)) (𝓝 0):=by
  have J:0 < indexH a k:=div_pos kp (sub_pos.mpr hot)
  have H:=(tip_power J).mul (regular_amplitude_limit hot k)
  rw [zero_mul] at H;apply H.congr';filter_upwards [self_mem_nhdsWithin] with r h using (exact_factor (a:=a) (k:=k) h).symm

theorem factor_over_speed {a k:ℝ} (hot:a<3) (high:3-a<k):
    Tendsto (fun r=>dampingFactor a k r/speed a r) (𝓝[>](1:ℝ)) (𝓝 0):=by
  have I:1 < indexH a k:=(lt_div_iff₀ (sub_pos.mpr hot)).mpr (by simpa only [one_mul] using high)
  have R:=((tip_power (sub_pos.mpr I)).mul (regular_amplitude_limit hot k)).div (normal_slope hot) (sub_ne_zero.mpr hot.ne')
  simp only [zero_mul,zero_div] at R
  apply R.congr';filter_upwards [self_mem_nhdsWithin] with r h
  have hr:1<r:=h;have s:=sub_pos.mpr hr;have p:=speed_positive hot hr
  change (r-1)^(indexH a k-1)*regularAmplitude a k r/(speed a r/(r-1))=_
  rw [exact_factor hr,Real.rpow_sub s,Real.rpow_one];field_simp [s.ne',p.ne']

theorem actual_amplitude {a k r:ℝ} (hot:a<3):
    wave hot k r=dampingFactor a k r*realEF hot k r:=by
  unfold wave actualStatic Jost.staticField Jost.clockFactor realEF dampingFactor
  rw [←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.re_ofReal_mul]

theorem actual_canonical {a k r:ℝ} (hot:a<3) (kp:0<k) (hr:1<r):
    waveP hot k r=dampingFactor a k r*(r^2*speed a r*realEFD hot k r+k*r^2*realEF hot k r):=by
  let B:=rnSeed hot;have E:=(Jost.selected_spec B 1 (z:=(k:ℂ)) kp.le).2
  unfold waveP actualStatic actualEF
  rw [Jost.staticField_momentum (rnSeed hot) E hr]
  unfold Jost.clockFactor Jost.momentum Jost.principal realEFD realEF dampingFactor
  rw [←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.re_ofReal_mul,Complex.add_re]
  simp only [Complex.re_ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_mul]
  rfl

theorem momentum_ratio_limit {a k:ℝ} (hot:a<3) (kp:0<k):
    Tendsto (fun r=>waveP hot k r/dampingFactor a k r) (𝓝[>](1:ℝ)) (𝓝 k):=by
  let L:=𝓝[>](1:ℝ)
  have X:Tendsto (fun r:ℝ=>r) L (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have S:Tendsto (speed a) L (𝓝 0):=by
    have C:=(speed_jet zero_lt_one a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    simpa [speed] using C
  have w:=normalized_ingoing hot kp
  have A: Tendsto (realEF hot k) L (𝓝 1):=by
    change Tendsto (fun r=>(actualEF hot k r).re) (𝓝[>](1:ℝ)) _
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp w.1
  have D:=Complex.continuous_re.continuousAt.tendsto.comp w.2
  have h:=(((X.pow 2).mul S).mul D).add (((X.pow 2).const_mul k).mul A)
  simp only [one_pow,mul_zero,zero_mul,mul_one,zero_add] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin] with r hr
  have d:dampingFactor a k r≠0:=(Real.exp_pos _).ne'
  rw [actual_canonical hot kp hr,mul_div_cancel_left₀ _ d];rfl

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
