import AdS4CFT3.ThermalHairPolarMellinCap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mellin averaging solves the genuine first-order indicial equation

A change of variable, not differentiation of the arbitrary continuous
forcing, gives the weighted primitive derivative. Uniqueness uses the
vanishing weight x^a at the tip; no unproved regularity of a possible
second solution is smuggled into the indicial equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex MeasureTheory
open scoped Interval Topology

variable {R b : ℝ}

def weightedIntegrand (rb : R≤b) (a : ℂ) (f : SlabPath R b) (t : ℝ) :=
  (t:ℂ)^(a-1)*extendPath rb f (R+t)
def indicialWeight (R : ℝ) (a : ℂ) (r : ℝ) := ((r-R:ℝ):ℂ)^(a-1)
def eulerRow (rb : R<b) (a : ℂ) : NormalData R b where
  interval:=rb
  principal:=fun r=>((r-R:ℝ):ℂ)
  drift:=fun _=>a
  weight:=0
  indicial:=a

theorem power_cancel {v : ℝ} (h : 0<v) (a : ℂ) :
    (v:ℂ)^(a-1)*(v:ℂ)=(v:ℂ)^a := by
  have q:=(Complex.cpow_add (x:=(v:ℂ)) (a-1) 1 (Complex.ofReal_ne_zero.mpr h.ne'))
  simpa using q.symm

theorem mellin_primitive_identity {rb : R≤b} (f : SlabPath R b) (a : ℂ) {r : ℝ} (rv : R<r) :
    ((r-R:ℝ):ℂ)^a*mellinRaw rb a f r=∫t in (0:ℝ)..r-R,weightedIntegrand rb a f t := by
  let d:=r-R
  have ep:0<d:=sub_pos.mpr rv
  have e (t : ℝ) : weightedIntegrand rb a f (d*t)=
      (d:ℂ)^(a-1)*((t:ℂ)^(a-1)*ray rb f r t):=by
    change ((d*t:ℝ):ℂ)^(a-1)*extendPath rb f (R+d*t)=(d:ℂ)^(a-1)*((t:ℂ)^(a-1)*extendPath rb f (R+d*t))
    rw [Complex.ofReal_mul,Complex.ofReal_mul_cpow ep.le,mul_assoc]
  have sub:=intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1)
    (weightedIntegrand rb a f) d 0
  simp only [Complex.real_smul,mul_zero,zero_add,mul_one,add_zero] at sub
  simp_rw [e] at sub
  rw [intervalIntegral.integral_const_mul] at sub
  change (d:ℂ)^a*(∫t in (0:ℝ)..1,(t:ℂ)^(a-1)*ray rb f r t)=∫t in (0:ℝ)..d,weightedIntegrand rb a f t
  rw [←power_cancel ep a];linear_combination (norm:=ring) sub

theorem primitive_jet_mellin {rb : R≤b} {a : ℂ} (pa : 0<a.re) (f : SlabPath R b) {r : ℝ} (h : R<r) :
    HasDerivAt (fun y=>∫t in (0:ℝ)..y-R,weightedIntegrand rb a f t)
      (indicialWeight R a r*extendPath rb f r) r := by
  let g:=weightedIntegrand rb a f
  have c : Continuous (fun t=>extendPath rb f (R+t)):=(extend_continuous f).comp (continuous_const.add continuous_id)
  have it:IntervalIntegrable g volume 0 (r-R):=
    (intervalIntegral.intervalIntegrable_cpow' (by simp only [sub_re,one_re];linarith : -1<(a-1).re)).mul_continuousOn c.continuousOn
  have pc : ContinuousOn g (Ioi (0:ℝ)):=fun x ex=>
    ((Complex.continuousAt_ofReal_cpow_const x (a-1) (Or.inr ex.ne')).mul c.continuousAt).continuousWithinAt
  have dh:0<r-R:=sub_pos.mpr h
  have hc:ContinuousAt g (r-R):=isOpen_Ioi.continuousOn_iff.mp pc dh
  have d:=intervalIntegral.integral_hasDerivAt_right it (pc.stronglyMeasurableAtFilter isOpen_Ioi _ dh) hc
  have jr:=d.scomp r ((hasDerivAt_id' r).sub_const R)
  apply jr.congr_deriv
  simp [g,weightedIntegrand,indicialWeight]

theorem euler_integrating_factor {rb : R<b} {a : ℂ} (pa : 0<a.re) :
    IntegratingFactor (eulerRow rb a) 0 (indicialWeight R a) := by
  constructor
  · intro r er
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (sub_pos.mpr er.1).ne')))
      (Complex.ofReal_ne_zero.mpr (sub_pos.mpr er.1).ne')
  · have ir:Tendsto (fun r : ℝ=>r-R) (𝓝[>]R) (𝓝 0):=by
      simpa using (show Tendsto (fun y : ℝ=>y) (𝓝 R) (𝓝 R) from tendsto_id).sub_const R |>.mono_left nhdsWithin_le_nhds
    have v:=((Complex.continuous_ofReal_cpow_const pa).tendsto 0).comp ir
    have an:a≠0:=by intro h;simpa [h] using pa
    rw [Complex.ofReal_zero,Complex.zero_cpow an] at v
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with r h
    exact (power_cancel (sub_pos.mpr (show R<r from h)) a).symm
  · intro r er
    have eq : (fun y=>indicialWeight R a y*(eulerRow rb a).principal y)=ᶠ[𝓝 r] fun y=>((y-R:ℝ):ℂ)^a:=by
      filter_upwards [Ioi_mem_nhds er.1] with y h using power_cancel (sub_pos.mpr h) a
    have an:a≠0:=by intro h;simpa [h] using pa
    have ed : HasDerivAt (fun y : ℝ=>(y:ℂ)^a) (a*((r-R:ℝ):ℂ)^(a-1)) (r-R):=hasDerivAt_ofReal_cpow_const (sub_pos.mpr er.1).ne' an
    have ic : HasDerivAt (fun t : ℝ=>t-R) 1 r:=(hasDerivAt_id' r).sub_const R
    have d0:=ed.scomp r ic
    have d : HasDerivAt (fun t : ℝ=>((t-R:ℝ):ℂ)^a) (a*((r-R:ℝ):ℂ)^(a-1)) r:=by
      simpa only [Function.comp_def,one_smul] using d0
    apply (d.congr_of_eventuallyEq eq).congr_deriv
    simp [eulerRow,indicialWeight,mul_comm]

theorem euler_inverse_represents (rb : R<b) (a : ℂ) (pa : 0<a.re) :
    Represents (eulerRow rb a) 0 (mellinInverse rb.le a pa) := by
  have K:=euler_integrating_factor (rb:=rb) pa
  have eq (f : SlabPath R b) : RegularRow (eulerRow rb a) 0 f (mellinInverse rb.le a pa f):=by
    apply row_from_weighted K
    · have an:a≠0:=by intro h;simpa [h] using pa
      change (a+0*_)*mellinPath rb.le a pa f _=_
      rw [zero_mul,add_zero,mellinPath_tip];field_simp [an]
    · intro r er
      have loc : (fun t=>indicialWeight R a t*(eulerRow rb a).principal t*extendPath rb.le (mellinInverse rb.le a pa f) t)=ᶠ[𝓝 r]
          fun y=>∫t in (0:ℝ)..y-R,weightedIntegrand rb.le a f t:=by
        filter_upwards [isOpen_Ioo.mem_nhds er] with y h
        rw [extend_at _ (Ioo_subset_Icc_self h)]
        change (((y-R:ℝ):ℂ)^(a-1)*((y-R:ℝ):ℂ))*mellinRaw rb.le a f y=_
        rw [power_cancel (sub_pos.mpr h.1)];exact mellin_primitive_identity f a h.1
      simpa only [extend_at f (Ioo_subset_Icc_self er)] using (primitive_jet_mellin pa f er.1).congr_of_eventuallyEq loc
  intro f u;constructor
  · intro j;exact K.unique j (eq f)
  · intro j;rw [j];exact eq f

#print axioms euler_inverse_represents
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
