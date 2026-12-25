import AdS4CFT3.ThermalHairSchwarzBFRealPhysicalEndpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact optical coordinate on the general nonextremal bald BF branch

The actual Schwarzschild-hyperbolic blackening function in the real
canonical Weyl system has a simple horizon zero. Subtract its pole
analytically, giving a globally continuous remainder via the constant
extension below R; the future clock is then a genuine primitive on
the whole exterior with its correct prescribed logarithmic limit.
This independently checked concrete RealWeyl background does not
require the historical large geometric import closure.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real MeasureTheory
open scoped Topology Interval

def tipSlope (R : ℝ):=(3*R^2-1)/R
def horizonQuad (R r : ℝ):=r^2+r*R+R^2-1
def clockRemainder (R r : ℝ):=
  (-(R*max R r)+R^2-1)/((3*R^2-1)*horizonQuad R (max R r))
def regularClock (R r : ℝ):=∫ t in R..r,clockRemainder R t
def optical (R r : ℝ):=(tipSlope R)⁻¹*log (r-R)+regularClock R r

theorem slope_positive {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):0<tipSlope R:=
  div_pos (sub_pos.mpr hot) rp

theorem quad_positive {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R≤r):
    0<horizonQuad R r:=by
  unfold horizonQuad
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤r+2*R by linarith)]

theorem exact_blackening_factor {R r : ℝ} (rn : r≠0):
    RealWeyl.f R r=(r-R)*horizonQuad R r/r:=by
  dsimp [RealWeyl.f,horizonQuad];field_simp [rn] <;> ring

theorem exact_speed_normal {R : ℝ} (rp : 0<R):
    Tendsto (fun r=>RealWeyl.f R r/(r-R)) (𝓝[>]R) (𝓝 (tipSlope R)):=by
  have C:ContinuousAt (fun r=>horizonQuad R r/r) R:=by unfold horizonQuad;fun_prop (disch:=exact rp.ne')
  have v:horizonQuad R R/R=tipSlope R:=by unfold horizonQuad tipSlope;ring
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi R))
  rw [v] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
  change R<r at h
  have e:=rp.trans h
  rw [exact_blackening_factor e.ne'];field_simp [(sub_pos.mpr h).ne',e.ne']

theorem remainder_continuous {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    Continuous (clockRemainder R):=by
  have X:Continuous (fun r : ℝ=>max R r):=continuous_const.max continuous_id
  apply Continuous.div (((continuous_const.mul X).neg.add continuous_const).sub continuous_const)
    (continuous_const.mul ((((X.pow 2).add (X.mul continuous_const)).add continuous_const).sub continuous_const))
  intro r
  exact (mul_pos (sub_pos.mpr hot) (quad_positive rp hot (le_max_left R r))).ne'

theorem pole_split {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R<r):
    (tipSlope R)⁻¹*(r-R)⁻¹+clockRemainder R r=(RealWeyl.f R r)⁻¹:=by
  rw [exact_blackening_factor (rp.trans h).ne']
  unfold clockRemainder tipSlope
  rw [max_eq_right h.le]
  have B: horizonQuad R r≠0:=(quad_positive rp hot h.le).ne'
  unfold horizonQuad at B ⊢
  set Q:=r^2+r*R+R^2-1 with eQ
  have b:3*R^2-1≠0:=(sub_pos.mpr hot).ne'
  set k:=3*R^2-1 with ek
  have d:r-R≠0:=(sub_pos.mpr h).ne'
  set t:=r-R with et
  rw [inv_div,inv_div]
  field_simp [B,b,d];rw [eQ,ek,et];ring

theorem regular_clock_jet {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) (r : ℝ):
    HasDerivAt (regularClock R) (clockRemainder R r) r:=by
  have C:=remainder_continuous rp hot
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem regular_clock_horizon {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    Tendsto (regularClock R) (𝓝[>]R) (𝓝 0):=by
  simpa only [regularClock,intervalIntegral.integral_same] using
    ((regular_clock_jet rp hot R).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi R)))

theorem optical_jet {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R<r):
    HasDerivAt (optical R) (RealWeyl.f R r)⁻¹ r:=by
  have L:HasDerivAt (fun t : ℝ=>log (t-R)) (r-R)⁻¹ r:=by
    simpa [one_div] using (((hasDerivAt_id' r).sub_const R).log (sub_pos.mpr h).ne')
  exact ((L.const_mul _).add (regular_clock_jet rp hot r)).congr_deriv (pole_split rp hot h)

theorem optical_horizon {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    Tendsto (optical R) (𝓝[>]R) atBot:=by
  have I:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have T:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝 (R-R)):=
        (continuousAt_id.sub (continuousAt_const (y:=R))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using T
    · filter_upwards [self_mem_nhdsWithin] with r h using sub_pos.mpr (show R<r from h)
  exact ((Real.tendsto_log_nhdsGT_zero.comp I).const_mul_atBot
    (inv_pos.mpr (slope_positive rp hot))).atBot_add (regular_clock_horizon rp hot)

def phase (R z r : ℝ):=exp (z*optical R r)

theorem phase_positive (R z r : ℝ):0<phase R z r:=Real.exp_pos _

theorem phase_jet {R z r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R<r):
    HasDerivAt (phase R z) (phase R z r*(z/RealWeyl.f R r)) r:=by
  apply (((optical_jet rp hot h).const_mul z).exp).congr_deriv
  unfold phase;ring

theorem phase_growth_tip {R z : ℝ} (rp : 0<R) (hot : 1<3*R^2) (zp : 0<z):
    Tendsto (phase R z) (𝓝[>]R) (𝓝 0):=
  Real.tendsto_exp_atBot.comp ((optical_horizon rp hot).const_mul_atBot zp)

theorem phase_static (R r : ℝ):phase R 0 r=1:=by simp [phase]

#print axioms exact_speed_normal
#print axioms optical_jet
#print axioms phase_growth_tip
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
