import AdS4CFT3.ScalarDirichletPrinciple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Weighted finite-energy traces in the open BF window. A boundary value
is constructed from the interior equivalence class; an arbitrary value the
function was assigned at z=0 is never used. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def RadialLocallyAC (u:ℝ→ℝ):=∀a b:ℝ,0<a→0<b→AbsolutelyContinuousOnInterval u a b
def radialUVTrace (u:ℝ→ℝ):=u 1-∫t in (0:ℝ)..1,deriv u t
def traceRepresentative (u:ℝ→ℝ)(z:ℝ):=radialUVTrace u+∫t in (0:ℝ)..z,deriv u t

private theorem weighted_test {s w z:ℝ}(hw:0≤w)(hz:0<z)(u:ℝ→ℝ)(c:ℝ):
    2*c*deriv u z ≤ 2*weightedDirichletDensity s w u z+c^2*z^(2*s-1) := by
  let a:=z^(1-2*s);let b:=z^(2*s-1);have ha:0≤a:=rpow_nonneg hz.le _
  have hab:a*b=1:=by dsimp[a,b];rw[←rpow_add hz,show 1-2*s+(2*s-1)=0 by ring,rpow_zero]
  have he:2*weightedDirichletDensity s w u z+c^2*b-2*c*deriv u z=
      a*(deriv u z-c*b)^2+4*w*a*(u z)^2 := by
    unfold weightedDirichletDensity
    change 2*(a*((deriv u z)^2+4*w*(u z)^2)/2)+c^2*b-2*c*deriv u z=_
    linear_combination (2*c*deriv u z-c^2*b)*hab
  apply sub_nonneg.mp;rw[he];positivity

/-- The singular weighted square-integrability of the gradient actually
implies its ordinary L¹ integrability down to z=0. -/
theorem finiteEnergy_derivative_integrable {s w b:ℝ}(hs:0<s)(hw:0≤w)(hb:0<b){u:ℝ→ℝ}(hi:radialEnergyFinite s w u):
    IntervalIntegrable (deriv u) volume 0 b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
  have hE:IntegrableOn (weightedDirichletDensity s w u) (Ioc (0:ℝ) b):=hi.mono_set Ioc_subset_Ioi_self
  have hB:IntegrableOn (fun t:ℝ=>t^(2*s-1)) (Ioc (0:ℝ) b):=(intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  apply (hE.add (hB.div_const 2)).mono' (measurable_deriv _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (α:=ℝ) (a:=0) (b:=b))] with z hz
  change |deriv u z|≤weightedDirichletDensity s w u z+z^(2*s-1)/2
  rw[abs_le];constructor <;> linarith[weighted_test (s:=s) hw hz.1 u 1,weighted_test (s:=s) hw hz.1 u (-1)]

theorem traceRepresentative_eq {s w z:ℝ}(hs:0<s)(hw:0≤w)(hz:0<z){u:ℝ→ℝ}(hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    traceRepresentative u z=u z := by
  have h:=intervalIntegral.integral_add_adjacent_intervals (finiteEnergy_derivative_integrable hs hw zero_lt_one hi)
    (hu 1 z zero_lt_one hz).intervalIntegrable_deriv
  rw[(hu 1 z zero_lt_one hz).integral_deriv_eq_sub] at h
  unfold traceRepresentative radialUVTrace;linarith

theorem traceRepresentative_ac {s w b:ℝ}(hs:0<s)(hw:0≤w)(hb:0<b){u:ℝ→ℝ}(hi:radialEnergyFinite s w u):
    AbsolutelyContinuousOnInterval (traceRepresentative u) 0 b :=
  ((LipschitzWith.const (radialUVTrace u)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    ((finiteEnergy_derivative_integrable hs hw hb hi).absolutelyContinuousOnInterval_intervalIntegral (by simp))

@[simp] theorem traceRepresentative_zero (u:ℝ→ℝ):traceRepresentative u 0=radialUVTrace u:=by simp[traceRepresentative]

/-- Existence of an endpoint trace is automatic, even when u(0) is wrong
or unspecified and the representative is only locally absolutely continuous. -/
theorem finiteEnergy_UV_trace {s w:ℝ}(hs:0<s)(hw:0≤w){u:ℝ→ℝ}(hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    Tendsto u (𝓝[>]0) (𝓝 (radialUVTrace u)) := by
  have H:ContinuousWithinAt (traceRepresentative u) (Icc (0:ℝ) 1) 0 := by
    simpa only[uIcc_of_le zero_le_one] using (traceRepresentative_ac hs hw zero_lt_one hi).continuousOn 0 (show (0:ℝ)∈uIcc 0 1 by simp)
  change Tendsto _ (𝓝[Icc (0:ℝ) 1]0) _ at H
  rw[nhdsWithin_Icc_eq_nhdsGE zero_lt_one,traceRepresentative_zero] at H
  apply (H.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using traceRepresentative_eq hs hw hz hu hi

private theorem square_of_tests {A D W:ℝ}(hW:0<W)(h:∀c:ℝ,2*c*A≤2*D+c^2*W):A^2≤2*D*W := by
  have H:=h (A/W)
  have he:2*(A/W)*A-(A/W)^2*W=A^2/W:=by field_simp[hW.ne'];ring
  apply (div_le_iff₀ hW).mp;linarith

/-- Quantitative UV trace on the same class. No smoothness at the endpoint
is imposed: |u(z)−J| ≤ sqrt(E/s) z^s follows from the energy itself. -/
theorem radial_trace_modulus {s w z:ℝ}(hs:0<s)(hw:0≤w)(hz:0<z){u:ℝ→ℝ}(hu:RadialLocallyAC u)(hi:radialEnergyFinite s w u):
    s*(u z-radialUVTrace u)^2≤radialEnergy s w u*z^(2*s) := by
  let A:=u z-radialUVTrace u;let W:=z^(2*s)/(2*s);let D:=radialEnergy s w u
  let E:=weightedDirichletDensity s w u;let V:=fun t:ℝ=>t^(2*s-1)
  have hW:0<W:=div_pos (rpow_pos_of_pos hz _) (by positivity)
  have hzint:IntervalIntegrable (deriv u) volume 0 z:=finiteEnergy_derivative_integrable hs hw hz hi
  have hE:IntegrableOn E (Ioc (0:ℝ) z):=hi.mono_set Ioc_subset_Ioi_self
  have hV:IntervalIntegrable V volume 0 z:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hV':IntegrableOn V (Ioc (0:ℝ) z):=(intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp hV
  have hAv:(∫t in (0:ℝ)..z,deriv u t)=A := by have H:=traceRepresentative_eq hs hw hz hu hi;unfold traceRepresentative at H;dsimp[A];linarith
  have hWv:(∫t in (0:ℝ)..z,V t)=W := by
    unfold V W;rw[integral_rpow (Or.inl (by linarith)),show 2*s-1+1=2*s by ring,Real.zero_rpow (show 2*s≠0 by positivity),sub_zero]
  have hnn:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] E := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using radialEnergyDensity_nonneg hw ht u
  have hED:(∫t in Ioc (0:ℝ) z,E t)≤D:=setIntegral_mono_set hi hnn (Eventually.of_forall fun _ h=>h.1)
  have haux(c:ℝ):2*c*A≤2*D+c^2*W := by
    have hd:IntegrableOn (fun t:ℝ=>(2*c)*deriv u t) (Ioc (0:ℝ) z):=((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp hzint).const_mul (2*c)
    have h2:IntegrableOn (fun t:ℝ=>2*E t) (Ioc (0:ℝ) z):=hE.const_mul 2
    have h3:IntegrableOn (fun t:ℝ=>c^2*V t) (Ioc (0:ℝ) z):=hV'.const_mul (c^2)
    have hineq:=integral_mono_ae hd (h2.add h3) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (α:=ℝ) (a:=0) (b:=z))] with t ht using weighted_test hw ht.1 u c)
    change (∫t in Ioc (0:ℝ) z,(2*c)*deriv u t)≤∫t in Ioc (0:ℝ) z,2*E t+c^2*V t at hineq
    rw[integral_const_mul,integral_add h2 h3,integral_const_mul,integral_const_mul,
      ←intervalIntegral.integral_of_le hz.le,←intervalIntegral.integral_of_le hz.le,←intervalIntegral.integral_of_le hz.le,hAv,hWv] at hineq
    rw[←intervalIntegral.integral_of_le hz.le] at hED;linarith
  have he:=mul_le_mul_of_nonneg_left (square_of_tests hW haux) hs.le
  change s*A^2≤D*z^(2*s)
  calc
    _ ≤ s*(2*D*W) := he
    _ = _ := by dsimp[W];field_simp[hs.ne']

#print axioms finiteEnergy_UV_trace
#print axioms radial_trace_modulus
end
end AdS4CFT3.Scalar
