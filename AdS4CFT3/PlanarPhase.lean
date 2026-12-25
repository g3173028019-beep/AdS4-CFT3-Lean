import AdS4CFT3.PlanarStatic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # The real-frequency ingoing phase and its endpoint-safe integral domain
The tortoise coordinate is used only on the exterior. Its logarithmic divergence
does not obstruct measurability or the unit bound on the retarded phase at real ω.
No continuation through a singular radius is involved. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set MeasureTheory
open scoped Topology
abbrev Dom:=Icc (0:ℝ) 1
abbrev Space:=C(Dom,ℂ)
def clip(t:ℝ):Dom:=projIcc 0 1 zero_le_one t
def lift(Y:Space)(t:ℝ):ℂ:=Y (clip t)
lemma clipC:Continuous clip:=continuous_projIcc (h:=zero_le_one)
lemma liftC(Y:Space):Continuous (lift Y):=Y.continuous.comp clipC
lemma lift_bound(Y:Space)(t:ℝ):‖lift Y t‖≤‖Y‖:=Y.norm_coe_le_norm _
lemma clip_val {t:ℝ}(h:t∈Icc (0:ℝ) 1):(clip t:ℝ)=t:=by simp [clip,projIcc_of_mem zero_le_one h]
def depth(a u:ℝ):=∫v in 0..u,(f a v)⁻¹
lemma depthD {a u:ℝ}(ha:a<3)(hp:0≤u)(h1:u<1):HasDerivAt (depth a) (1/f a u) u:=by
  have m:Measurable (fun t:ℝ=>(f a t)⁻¹):=(show Continuous (f a) by unfold f;fun_prop).measurable.inv
  rw [one_div];apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable;intro v hv
    rw [uIcc_of_le hp] at hv;exact ((fD a v).continuousAt.inv₀ (positive ha hv.1 (hv.2.trans_lt h1)).ne').continuousWithinAt
  · exact m.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (fD a u).continuousAt.inv₀ (positive ha hp h1).ne'
def phase(a ω u:ℝ):ℂ:=if u∈Ico (0:ℝ) 1 then Complex.exp ((2*ω*depth a u:ℝ)*I) else 1
lemma phase_norm(a ω u:ℝ):‖phase a ω u‖=1:=by
  unfold phase;split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp
@[simp] lemma phase_zero(a ω:ℝ):phase a ω 0=1:=by norm_num [phase,depth]
@[simp] lemma phase_freqzero(a u:ℝ):phase a 0 u=1:=by unfold phase;split_ifs <;> simp
lemma phase_meas {a:ℝ}(ha:a<3)(ω:ℝ):Measurable (phase a ω):=by
  let p:=fun u:ℝ=>Complex.exp ((2*ω*depth a u:ℝ)*I)
  have cp:ContinuousOn p (Ico 0 1):=by
    intro u hu
    have cc:ContinuousAt (fun v:ℝ=>2*ω*depth a v) u:=continuousAt_const.mul (depthD ha hu.1 hu.2).continuousAt
    exact ((cc.ofReal.mul continuousAt_const).cexp).continuousWithinAt
  exact cp.measurable_piecewise continuousOn_const measurableSet_Ico
lemma phase_freq(a u:ℝ):Continuous (fun ω:ℝ=>phase a ω u):=by unfold phase;split_ifs <;> fun_prop
lemma phaseD {a u:ℝ}(ha:a<3)(h:u∈Ioo (0:ℝ) 1)(ω:ℝ):
    HasDerivAt (phase a ω) (2*I*ω/(f a u:ℂ)*phase a ω u) u:=by
  let p:=fun t:ℝ=>Complex.exp ((2*ω*depth a t:ℝ)*I)
  have d:=((((depthD ha h.1.le h.2).const_mul (2*ω)).ofReal_comp.mul_const I).cexp)
  apply (d.congr_of_eventuallyEq ?_).congr_deriv
  · rw [phase,if_pos ⟨h.1.le,h.2⟩];push_cast;ring
  · filter_upwards [isOpen_Ioo.mem_nhds h] with t ht;unfold phase;rw [if_pos ⟨ht.1.le,ht.2⟩]
lemma bounded_int{g:ℝ→ℂ}{C:ℝ}(m:Measurable g)(h:∀t,‖g t‖≤C)(x z:ℝ):IntervalIntegrable g volume x z:=by
  rw [intervalIntegrable_iff];exact Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) m.aestronglyMeasurable (ae_of_all _ h)
lemma tailC{g:ℝ→ℂ}(hh:∀x z,IntervalIntegrable g volume x z)(c:ℝ):
    Continuous (fun s:ℝ=>∫t in s..c,g t):=by
  have h:=intervalIntegral.continuous_primitive hh c
  convert h.neg using 1;funext t;rw [intervalIntegral.integral_symm];rfl
end AdS4CFT3.Planar.DC
