import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubicCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Exact local planar RN Fefferman–Graham chart at finite charge

The original electric perturbation components are in Schwarzschild
radial gauge x=1/r with blackening f=1−(1+a)x³+a x⁴.
The normalized Fefferman–Graham coordinate is obtained by integrating
z'/z = 1/(x √f), not by an assumed near-boundary series.
A harmless max extends the square root away from the physical
boundary neighborhood. The conformal metric factor z²/x² has a
true cubic limit (1+a)/3 at every nonnegative charge; the electric
quartic term does not contribute at cubic order.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.FG

def lapse (a x:ℝ):ℝ:=1-(1+a)*x^3+a*x^4
def root (a x:ℝ):ℝ:=Real.sqrt (max (lapse a x) (1/2))
def B (a x:ℝ):ℝ:=((1+a)-a*x)/(root a x*(1+root a x))
def primitive (a x:ℝ):ℝ:=∫u in (0:ℝ)..x,u^2*B a u
def factor (a x:ℝ):ℝ:=Real.exp (primitive a x)
def chart (a x:ℝ):ℝ:=x*factor a x
def conformal (a x:ℝ):ℝ:=Real.exp (2*primitive a x)

lemma root_pos (a x:ℝ):0<root a x:=Real.sqrt_pos.mpr
  (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (le_max_right _ _))
lemma root_cont (a:ℝ):Continuous (root a):=by unfold root lapse;fun_prop
lemma B_cont (a:ℝ):Continuous (B a):=by
  have n:Continuous (fun u:ℝ=>(1+a)-a*u):=by fun_prop
  exact n.div ((root_cont a).mul ((root_cont a).const_add 1))
    (fun u=>mul_ne_zero (root_pos a u).ne' (by linarith [root_pos a u]))
lemma primitiveD (a x:ℝ):HasDerivAt (primitive a) (x^2*B a x) x:=
  (((continuous_id.pow 2).mul (B_cont a)).integral_hasStrictDerivAt 0 x).hasDerivAt

@[simp] lemma root0 (a:ℝ):root a 0=1:=by norm_num [root,lapse]
@[simp] lemma B0 (a:ℝ):B a 0=(1+a)/2:=by norm_num [B] <;> ring
@[simp] lemma primitive0 (a:ℝ):primitive a 0=0:=by simp [primitive]
@[simp] lemma factor0 (a:ℝ):factor a 0=1:=by simp [factor]
@[simp] lemma chart0 (a:ℝ):chart a 0=0:=by simp [chart]
@[simp] lemma conformal0 (a:ℝ):conformal a 0=1:=by simp [conformal]

lemma factorD (a x:ℝ):HasDerivAt (factor a) (factor a x*(x^2*B a x)) x:=
  (primitiveD a x).exp

lemma conformalD (a x:ℝ):HasDerivAt (conformal a) (2*x^2*B a x*conformal a x) x:=by
  apply ((primitiveD a x).const_mul 2).exp.congr_deriv
  unfold conformal
  ring

lemma chartD (a x:ℝ):HasDerivAt (chart a) (factor a x*(1+x^3*B a x)) x:=by
  apply ((hasDerivAt_id' x).fun_mul (factorD a x)).congr_deriv
  ring

lemma chartD_physical {a x:ℝ} (H:1/2≤lapse a x):
    HasDerivAt (chart a) (factor a x/Real.sqrt (lapse a x)) x:=by
  have p:0<lapse a x:=by linarith
  have e:root a x=Real.sqrt (lapse a x):=by unfold root;rw [max_eq_left H]
  have h:root a x^2=lapse a x:=by rw [e,sq_sqrt p.le]
  have R:=root_pos a x
  have E:1+x^3*B a x=1/root a x:=by
    unfold B
    field_simp [R.ne',(show 1+root a x≠0 by linarith)]
    unfold lapse at h
    linear_combination h
  apply (chartD a x).congr_deriv
  rw [E,e]
  ring

theorem chart_metric {a x:ℝ} (X:0<x) (H:1/2≤lapse a x):
    0<deriv (chart a) x ∧ (deriv (chart a) x/chart a x)^2=1/(x^2*lapse a x):=by
  have h:0<lapse a x:=by linarith
  have p:0<factor a x:=Real.exp_pos _
  rw [(chartD_physical H).deriv]
  refine ⟨div_pos p (sqrt_pos.mpr h),?_⟩
  unfold chart
  field_simp [p.ne',X.ne',(sqrt_pos.mpr h).ne',h.ne']
  rw [sq_sqrt h.le]

theorem local_chart (a:ℝ):∃δ:ℝ,0<δ ∧ StrictMonoOn (chart a) (Ioo 0 δ) ∧
    ∀x∈Ioo 0 δ,(deriv (chart a) x/chart a x)^2=1/(x^2*lapse a x):=by
  have c:Continuous (lapse a):=by unfold lapse;fun_prop
  have h:∀ᶠ u in 𝓝 (0:ℝ),1/2<lapse a u:=
    c.continuousAt.eventually (Ioi_mem_nhds (by norm_num [lapse]:1/2<lapse a 0))
  obtain ⟨δ,D,E⟩:=Metric.eventually_nhds_iff.mp h
  have P:∀u∈Ioo (0:ℝ) δ,1/2≤lapse a u:=by
    intro u U
    apply (E (show dist u 0<δ from ?_)).le
    simpa [Real.dist_eq,abs_of_pos U.1] using U.2
  refine ⟨δ,D,strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun u _=>(chartD a u).continuousAt.continuousWithinAt) ?_,fun u U=>(chart_metric U.1 (P u U)).2⟩
  intro u U
  have U':u∈Ioo (0:ℝ) δ:=interior_subset U
  exact (chart_metric U'.1 (P u U')).1

theorem chart_normalized (a:ℝ):
    Tendsto (fun x=>chart a x/x) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have E:=(factorD a 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [factor0] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  unfold chart
  field_simp [X.ne']

lemma conformal_sq (a x:ℝ):factor a x^2=conformal a x:=by
  unfold factor conformal
  rw [←Real.exp_natCast_mul]
  push_cast
  rfl

def rate (a x:ℝ):ℝ:=2*x*B a x*conformal a x
lemma rateD0 (a:ℝ):HasDerivWithinAt (rate a) (1+a) (Ici 0) 0:=by
  have C:Continuous (fun u:ℝ=>2*B a u*conformal a u):=
    ((B_cont a).const_mul 2).mul (continuous_iff_continuousAt.mpr
      (fun u=>(conformalD a u).continuousAt))
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  have E:=(C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have f:2*B a 0*conformal a 0=1+a:=by norm_num <;> ring
  rw [f] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  unfold slope rate
  simp only [zero_mul,mul_zero,sub_zero,vsub_eq_sub,smul_eq_mul]
  field_simp [X.ne'] <;> ring

/-- True normalized spatial FG prefactor cubic limit. -/
theorem conformal_cubic (a:ℝ):
    Tendsto (fun x=>(conformal a x-1)/x^3) (𝓝[>](0:ℝ)) (𝓝 ((1+a)/3)):=by
  have C:Continuous (conformal a):=continuous_iff_continuousAt.mpr
    (fun u=>(conformalD a u).continuousAt)
  have J:HasDerivWithinAt (rate a) (3*((1+a)/3)) (Ici 0) 0:=
    (rateD0 a).congr_deriv (by ring)
  have H:=real_cubic_from_rate (G:=conformal a) (R:=rate a) (c2:=0) (c3:=(1+a)/3)
    C.continuousOn (fun x _=>(conformalD a x).congr_deriv (by unfold rate;ring))
    (by simp [rate]) J
  simpa only [conformal0,zero_mul,sub_zero] using H

/-- The temporal prefactor acquires −2m/3 instead of m/3
before multiplying the mixed-index perturbation. -/
theorem temporal_cubic (a:ℝ):
    Tendsto (fun x=>(conformal a x*lapse a x-1)/x^3)
      (𝓝[>](0:ℝ)) (𝓝 (-2*(1+a)/3)):=by
  have C:Continuous (conformal a):=continuous_iff_continuousAt.mpr
    (fun x=>(conformalD a x).continuousAt)
  have L:Tendsto (fun x=>conformal a x) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have M:Tendsto (fun x:ℝ=> -(1+a)+a*x) (𝓝[>](0:ℝ)) (𝓝 (-(1+a))) :=by
    have c:Continuous (fun x:ℝ=> -(1+a)+a*x):=by fun_prop
    simpa using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have h:= (conformal_cubic a).add (L.mul M)
  have J:Tendsto (fun x:ℝ=>(conformal a x-1)/x^3+conformal a x*(-(1+a)+a*x))
      (𝓝[>](0:ℝ)) (𝓝 (-2*(1+a)/3)):=by
    convert h using 1 <;> ring
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  unfold lapse
  field_simp [X.ne'] <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.FG
