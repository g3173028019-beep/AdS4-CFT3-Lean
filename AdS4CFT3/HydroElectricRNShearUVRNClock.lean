import AdS4CFT3.HydroElectricRNShearUVUnitSource
import AdS4CFT3.ThermalHairTensorModuliThresholdSeed
/-!
# The actual subextremal RN shear horizon clock

The general horizon-normalized tensor Jost theorem takes a geometric
background, not a presumed wave. Here its speed, slope and optical
time are constructed from the explicit RN metric. Splitting off
log(r−1)/(3−a) isolates a smooth remainder *at* the horizon and
will control both the Euclidean field and its derivative.
-/
noncomputable section
set_option maxHeartbeats 365000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def poly (a r:ℝ):ℝ:=r^3+r^2+r-a
def speed (a r:ℝ):ℝ:=(r-1)*poly a r/r^2
def speedD (a r:ℝ):ℝ:=2*r+(1+a)/r^2-2*a/r^3
def drift (a r:ℝ):ℝ:=(-r^2+(1-a)*r-a)/((3-a)*poly a r)
def regularTime (a r:ℝ):ℝ:=∫u in (1:ℝ)..r,drift a u
def time (a r:ℝ):ℝ:=Real.log (r-1)/(3-a)+regularTime a r

theorem poly_positive {a r:ℝ} (hot:a<3) (h:1≤r):0<poly a r:=by
  have A:=pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) h 2
  have B:=pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) h 3
  unfold poly;norm_num only [one_pow] at A B;linarith
theorem speed_positive {a r:ℝ} (hot:a<3) (h:1<r):0<speed a r:=by
  unfold speed;exact div_pos (mul_pos (sub_pos.mpr h) (poly_positive hot h.le)) (sq_pos_of_pos (zero_lt_one.trans h))

theorem speed_geometry {r:ℝ} (rp:0<r) (a:ℝ):
    speed a r=r^2*Tensor.black a (1/r) ∧ speed a r=r^2-(1+a)/r+a/r^2:=by
  unfold speed poly Tensor.black;constructor <;>field_simp [rp.ne'] <;>ring

theorem speed_jet {r:ℝ} (rp:0<r) (a:ℝ):HasDerivAt (speed a) (speedD a r) r:=by
  have X:=hasDerivAt_id' r
  have D:=((X.fun_pow 2).fun_sub ((hasDerivAt_const r (1+a)).fun_div X rp.ne')).fun_add
    ((hasDerivAt_const r a).fun_div (X.fun_pow 2) (pow_ne_zero 2 rp.ne'))
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold speedD;field_simp [rp.ne'] <;>ring
  · filter_upwards [Ioi_mem_nhds rp] with x hx using (speed_geometry hx a).2

theorem regularity_clock {a:ℝ} (hot:a<3):
    ContinuousOn (drift a) (Ici 1) ∧ ContinuousWithinAt (regularTime a) (Ioi 1) 1 ∧
    ∀r,1<r→HasDerivAt (time a) (speed a r)⁻¹ r:=by
  have num:Continuous (fun r:ℝ=> -r^2+(1-a)*r-a):=by fun_prop
  have den:Continuous (fun r:ℝ=>(3-a)*poly a r):=by unfold poly;fun_prop
  have cont:ContinuousOn (drift a) (Ici 1):=num.continuousOn.div den.continuousOn
    (fun _ h=>mul_ne_zero (sub_ne_zero.mpr hot.ne') (poly_positive hot h).ne')
  have int {r:ℝ} (hr:1≤r):IntervalIntegrable (drift a) volume 1 r:=
    (cont.mono (show Icc 1 r⊆Ici (1:ℝ) from fun _ h=>h.1)).intervalIntegrable_of_Icc hr
  have cr:=intervalIntegral.continuousOn_primitive_interval' (int (show (1:ℝ)≤2 by norm_num)) left_mem_uIcc
  have g:=cr 1 left_mem_uIcc
  have z:ContinuousWithinAt (regularTime a) (Ioi 1) 1:=by
    apply g.mono_left;apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with x h
    rw [uIcc_of_le (by norm_num:(1:ℝ)≤2)];exact ⟨h.1.le,h.2.le⟩
  refine ⟨cont,z,?_⟩;intro r hr
  have h:ContinuousAt (drift a) r:=cont.continuousAt (Ici_mem_nhds hr)
  have B:HasDerivAt (regularTime a) (drift a r) r:=
    intervalIntegral.integral_hasDerivAt_right (int hr.le)
      ((num.measurable.div den.measurable).stronglyMeasurable.stronglyMeasurableAtFilter) h
  apply (((((hasDerivAt_id' r).sub_const 1).log (sub_ne_zero.mpr hr.ne')).div_const (3-a)).fun_add B).congr_deriv
  unfold speed drift;have P:poly a r≠0:=(poly_positive hot hr.le).ne'
  field_simp [P,(sub_ne_zero.mpr hot.ne'),(sub_ne_zero.mpr hr.ne'),(zero_lt_one.trans hr).ne']
  unfold poly;ring

theorem normal_slope {a:ℝ} (hot:a<3):
    Tendsto (fun r=>speed a r/(r-1)) (𝓝[>](1:ℝ)) (𝓝 (3-a)):=by
  have G:ContinuousAt (fun r:ℝ=>poly a r/r^2) 1:=by unfold poly;fun_prop (disch:=norm_num)
  have H:=G.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
  have id:poly a 1/1^2=3-a:=by unfold poly;ring
  rw [id] at H;apply H.congr';filter_upwards [self_mem_nhdsWithin] with r hr
  have rp:0<r:=zero_lt_one.trans hr
  unfold speed;field_simp [rp.ne',(sub_ne_zero.mpr (show 1<r from hr).ne')]

def rnSeed {a:ℝ} (hot:a<3):Jost.Background 1 (3-a) 0 (speed a) (fun _=>0) (time a) where
  radius:=zero_lt_one
  nonextreme:=sub_pos.mpr hot
  speed:=fun _ h=>(speed_jet (zero_lt_one.trans h) a).continuousAt.continuousWithinAt
  positive:=fun _ h=>speed_positive hot h
  normal:=normal_slope hot
  potential:=continuousOn_const
  tip:=tendsto_const_nhds
  clock:=(regularity_clock hot).2.2

def actualEF {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℂ:=Jost.selected (rnSeed hot) 1 (k:ℂ)
def actualStatic {a:ℝ} (hot:a<3) (k:ℝ):ℝ→ℂ:=Jost.staticField (k:ℂ) (time a) (actualEF hot k)

theorem complex_wave {a k:ℝ} (hot:a<3) (kp:0<k):
    Jost.StaticWave 1 ((k:ℂ)^2) (speed a) (fun _=>0) (actualStatic hot k):=
  (Jost.selected_spec (rnSeed hot) 1 (show 0≤(k:ℂ).re from kp.le)).2.static (rnSeed hot)

theorem normalized_ingoing {a k:ℝ} (hot:a<3) (kp:0<k):
    Tendsto (actualEF hot k) (𝓝[>](1:ℝ)) (𝓝 1) ∧
    Tendsto (deriv (actualEF hot k)) (𝓝[>](1:ℝ)) (𝓝 (Jost.indicial 1 (3-a) 0 (k:ℂ) 1)):=by
  let B:=rnSeed hot;have K:0≤(k:ℂ).re:=kp.le
  have E:=(Jost.selected_spec B 1 K).1
  exact ⟨E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,E.regular_derivative B K⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
