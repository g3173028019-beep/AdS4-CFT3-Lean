import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# The regular DC metric primitive on the compact horizon-to-boundary interval

For f(u)=u ℓ(u) and source ℓ²N, the radial equation f k'−f'k=ℓ²N
has a possible logarithmic obstruction at u=0: precisely N'(0). When
the horizon constraint kills it, the twice-divided slope gives an
ordinary integral continuous at both ends. This construction imposes
k(L)=0 and determines the horizon value rather than imposing two free
boundary conditions on a first-order equation.
-/
noncomputable section
set_option maxHeartbeats 315000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.RegularDC

def clamp (L u:ℝ):ℝ:=max 0 (min L u)
theorem clamp_mem {L:ℝ} (H:0≤L) (u:ℝ):clamp L u∈Icc 0 L:=
  ⟨le_max_left ..,max_le H (min_le_left ..)⟩
theorem clamp_fixed {L u:ℝ} (H:u∈Icc 0 L):clamp L u=u:=by simp [clamp,min_eq_right H.2,max_eq_right H.1]
def extend (L:ℝ) (g:ℝ→ℂ) (u:ℝ):ℂ:=g (clamp L u)

theorem extend_continuous {L:ℝ} (H:0≤L) {g:ℝ→ℂ} (c:ContinuousOn g (Icc 0 L)):
    Continuous (extend L g):=by
  have p:Continuous (clamp L):=by unfold clamp;fun_prop
  exact c.comp_continuous p (clamp_mem H)
theorem extend_fixed {L u:ℝ} (H:u∈Icc 0 L) (g:ℝ→ℂ):extend L g u=g u:=by rw [extend,clamp_fixed H]

def remainder (N:ℝ→ℂ):ℝ→ℂ:=dslope (dslope N 0) 0
theorem no_log_expansion {N:ℝ→ℂ} (h:HasDerivAt N 0 0) (u:ℝ):
    N 0+(u:ℂ)^2*remainder N u=N u:=by
  by_cases hu:u=0
  · simp [hu]
  · simp only [remainder,dslope_of_ne _ hu,slope_def_module,sub_zero,dslope_same,h.deriv,Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hu] <;>ring
theorem continuous_remainder {L:ℝ} {N:ℝ→ℂ} (n:∀x∈Icc 0 L,AnalyticAt ℝ N x):
    ContinuousOn (remainder N) (Icc 0 L):=fun x hx=>(((n x hx).dslope 0).dslope 0).continuousAt.continuousWithinAt

/-- A primitive with zero upper endpoint. Clamping is immaterial on the
physical interval and yields a convenient genuine two-sided derivative
at the future horizon, not just a punctured limit. -/
def fromUV (L:ℝ) (g:ℝ→ℂ) (u:ℝ):ℂ:=∫ x in L..u,extend L g x

theorem fromUV_deriv {L:ℝ} (H:0≤L) {g:ℝ→ℂ} (c:ContinuousOn g (Icc 0 L)) {u:ℝ} (hx:u∈Icc 0 L):
    HasDerivAt (fromUV L g) (g u) u:=by
  have hg:=extend_continuous H c
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable L u)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).congr_deriv (extend_fixed hx g)
theorem fromUV_boundary (L:ℝ) (g:ℝ→ℂ):fromUV L g L=0:=by simp [fromUV]

def lapse (ell:ℝ→ℂ) (u:ℝ):ℂ:=(u:ℂ)*ell u
def finitePart (L:ℝ) (N:ℝ→ℂ) (u:ℝ):ℂ:=N 0/(L:ℂ)+fromUV L (remainder N) u
def metric (L:ℝ) (ell N:ℝ→ℂ) (u:ℝ):ℂ:=
  -ell u*N 0+lapse ell u*finitePart L N u

theorem metric_ends {L:ℝ} (hp:0<L) (ell N:ℝ→ℂ):
    metric L ell N 0= -ell 0*N 0 ∧ metric L ell N L=0:=by
  constructor
  · simp [metric,lapse]
  · simp only [metric,lapse,finitePart,fromUV_boundary,add_zero]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne'] <;>ring

theorem lapse_derivative {ell:ℝ→ℂ} {u:ℝ} {a:ℂ} (e:HasDerivAt ell a u):
    HasDerivAt (lapse ell) (ell u+(u:ℂ)*a) u:=by
  apply (((hasDerivAt_id' u).ofReal_comp).fun_mul e).congr_deriv;simp

theorem metric_deriv {L u:ℝ} (hp:0≤L) (hx:u∈Icc 0 L) {ell N:ℝ→ℂ} {a:ℂ}
    (e:HasDerivAt ell a u) (n:∀x∈Icc 0 L,AnalyticAt ℝ N x):
    HasDerivAt (metric L ell N)
      (-a*N 0+(ell u+(u:ℂ)*a)*finitePart L N u+lapse ell u*remainder N u) u:=by
  have d:=((fromUV_deriv hp (continuous_remainder n) hx).const_add (N 0/(L:ℂ)))
  apply ((e.neg.mul_const (N 0)).fun_add ((lapse_derivative e).fun_mul d)).congr_deriv;unfold finitePart;ring

theorem realized {L u:ℝ} (hp:0≤L) (hx:u∈Icc 0 L) {ell N:ℝ→ℂ} {a:ℂ}
    (e:HasDerivAt ell a u) (n:∀x∈Icc 0 L,AnalyticAt ℝ N x) (h:HasDerivAt N 0 0):
    lapse ell u*deriv (metric L ell N) u-deriv (lapse ell) u*metric L ell N u=(ell u)^2*N u:=by
  rw [(metric_deriv hp hx e n).deriv,(lapse_derivative e).deriv,←no_log_expansion h u]
  simp only [metric,lapse];ring

/-- The source vanishes at the horizon iff a ratio by the full lapse
has a removable limit. This is used for the ingoing Maxwell potential
after the metric primitive has already been fixed. -/
def photonSlope (ell W:ℝ→ℂ) (u:ℝ):ℂ:=dslope W 0 u/ell u

theorem photon_regular {L:ℝ} {ell W:ℝ→ℂ} (hW:∀u∈Icc 0 L,DifferentiableAt ℝ W u)
    (el:ContinuousOn ell (Icc 0 L)) (ne:∀u∈Icc 0 L,ell u≠0):
    ContinuousOn (photonSlope ell W) (Icc 0 L):=by
  apply ContinuousOn.div _ el ne
  intro u hu
  rcases eq_or_ne u 0 with rfl|hn
  · exact (continuousAt_dslope_same.mpr (hW 0 hu)).continuousWithinAt
  · exact (continuousAt_dslope_of_ne hn).mpr (hW u hu).continuousAt |>.continuousWithinAt

theorem photon_product {ell W:ℝ→ℂ} (w:W 0=0) (u:ℝ) (e:ell u≠0):
    lapse ell u*photonSlope ell W u=W u:=by
  by_cases h:u=0
  · simp [h,lapse,w]
  · unfold lapse photonSlope;rw [dslope_of_ne _ h];simp [slope_def_module,w,Complex.real_smul]
    <;>field_simp [Complex.ofReal_ne_zero.mpr h,e] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.RegularDC
