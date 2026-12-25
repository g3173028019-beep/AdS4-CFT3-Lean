import AdS4CFT3.HydroElectricRNFiniteKVolterraPatch
import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# True static extremal RN outer branch from a horizon power

At a=3 and ω=0 use x=1−u. The double-zero lapse is
f=x² Q(x), Q=6−8x+3x²>0. Extract the physical regular power
Y=x^l H, l=δ−1≥0. The residual indicial equation cancels the
constant potential, and the remaining equation is a genuine
Volterra slab with principal xQ and weight x^(2l+1). This directly
constructs a global outer solution up to the actual UV boundary,
without assuming Frobenius convergence or ODE continuation.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
open AdS4CFT3.Scalar.Thermal

def Q (x:ℝ):ℝ:=6-8*x+3*x^2
def Qp (x:ℝ):ℝ:= -8+6*x
def p (x:ℝ):ℝ:=x*Q x
def w (l x:ℝ):ℂ:=(x^(2*l+1):ℝ)
def L0 (c l:ℝ):ℝ:=c-24+8*l*(l+2)
def L1 (l:ℝ):ℝ:=12-3*l*(l+3)
def W (c l x:ℝ):ℂ:=(L0 c l+L1 l*x:ℝ)
def cap (c l:ℝ):ℝ:=|L0 c l|+|L1 l|
def momentum (l:ℝ) (Y D:ℝ→ℂ) (x:ℝ):ℂ:=
  (x^(l+1):ℝ)*(Q x:ℂ)*((l:ℂ)*Y x+(x:ℂ)*D x)
def field (l:ℝ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=(x^l:ℝ)*Y x

lemma exact_outer_lapse (x:ℝ):f 3 (1-x)=x^2*Q x:=by unfold f Q;ring
lemma Q_lower {x:ℝ} (X:x∈Icc 0 1):1≤Q x:=by
  unfold Q;nlinarith [sq_nonneg (1-x),X.2]
lemma QD (x:ℝ):HasDerivAt Q (Qp x) x:=by
  unfold Q Qp
  apply (((hasDerivAt_const x (6:ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 8)).fun_add
    ((hasDerivAt_id' x).fun_pow 2 |>.const_mul 3)).congr_deriv
  ring
lemma pD (x:ℝ):HasDerivAt p (Q x+x*Qp x) x:=by
  unfold p;simpa only [one_mul] using (hasDerivAt_id' x).fun_mul (QD x)

lemma residual_load {K c l:ℝ} (mass:V 3 K c 1=6*l*(l+1)) (x:ℝ):
    V 3 K c (1-x)-l*(l+1)*Q x-l*x*Qp x=x*(L0 c l+L1 l*x):=by
  unfold V at mass
  unfold V Q Qp L0 L1
  linear_combination (norm:=ring) mass

lemma outer_patch {c l:ℝ} (h:0≤l):
    Jost.Patch 0 1 1 (cap c l) (w l) (W c l) p:=by
  constructor
  · norm_num
  · norm_num
  · unfold cap;positivity
  · intro x X
    exact ((Real.hasDerivAt_rpow_const (p:=2*l+1) (Or.inl X.1.ne')).ofReal_comp.continuousAt).continuousWithinAt
  · exact (show Continuous (W c l) by unfold W;fun_prop).continuousOn
  · exact (show Continuous p by unfold p Q;fun_prop).continuousOn
  · intro x X
    exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos X.1 _).ne'
  · intro x X y Y e
    simp only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg X.1.le _),abs_of_nonneg (Real.rpow_nonneg Y.1.le _)]
    exact Real.rpow_le_rpow X.1.le e (by positivity)
  · intro x X
    unfold W cap
    rw [Complex.norm_real,Real.norm_eq_abs]
    calc |L0 c l+L1 l*x|≤|L0 c l|+|L1 l*x|:=abs_add_le _ _
      _≤_ := by rw [abs_mul,abs_of_nonneg X.1.le];exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) X.2) _
  · intro x X
    simp only [one_mul,sub_zero,p]
    exact le_mul_of_one_le_right X.1.le (Q_lower ⟨X.1.le,X.2⟩)

def outerH {c l:ℝ} (h:0≤l):ℝ→ℂ:=
  Classical.choose ((outer_patch (c:=c) h).exists_slab 1)

lemma solves_outer {c l:ℝ} (h:0≤l):
    Jost.Solves 0 1 (w l) (W c l) p 1 (outerH (c:=c) h):=
  Classical.choose_spec ((outer_patch (c:=c) h).exists_slab 1)

def outerD {c l:ℝ} (h:0≤l) (x:ℝ):ℂ:=
  Jost.inner 0 1 (w l) (W c l) (outerH (c:=c) h) x/(w l x*(p x:ℂ))

lemma slope_bound {l c:ℝ} (h:0≤l):
    ∃M≥0,∀x∈Ioc 0 1,‖outerD (c:=c) h x‖≤M:=by
  let H:=outerH (c:=c) h
  have C:Continuous H:=(solves_outer h).continuous
  obtain ⟨B,HB⟩:=isCompact_Icc.bddAbove_image C.norm.continuousOn (α:=ℝ) (β:=ℝ)
  let M:=max B 0
  have M0:0≤M:=le_max_right _ _
  refine ⟨cap c l*M,by unfold cap;positivity,?_⟩
  intro x X
  have F:∀y∈Ioc 0 x,‖H y‖≤M:=fun y Y=>
    (HB ⟨y,⟨Y.1.le,Y.2.trans X.2⟩,rfl⟩).trans (le_max_left _ _)
  have e:outerD (c:=c) h x=Jost.flux 0 1 (w l) (W c l) p H x:=by
    unfold outerD Jost.flux Jost.trim;rw [if_pos X]
  rw [e]
  simpa using (outer_patch (c:=c) h).flux_le_at X F

lemma outer_jets {l c x:ℝ} (h:0≤l) (X:x∈Ioo 0 1):
    HasDerivAt (outerH (c:=c) h) (outerD (c:=c) h x) x ∧
    HasDerivAt (outerD (c:=c) h)
      ((W c l x*outerH (c:=c) h x-((2*l+2)*Q x+x*Qp x:ℝ)*outerD (c:=c) h x)/(p x:ℂ)) x:=by
  have S:=solves_outer (c:=c) h
  have A:=outer_patch (c:=c) h
  have X':x∈Ioc 0 1:=⟨X.1,X.2.le⟩
  have p0:(p x:ℂ)≠0:=ofReal_ne_zero.mpr (A.positive X').ne'
  have w0:=A.nonzero x X'
  constructor
  · apply ((A.integral_jet S.continuous X).const_add 1).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds X.1 X.2] with r R
    exact S.equation r ⟨R.1.le,R.2.le⟩
  · have wD:HasDerivAt (w l) (w l x*((2*l+1)/x:ℝ)) x:=by
      apply ((Real.hasDerivAt_rpow_const (p:=2*l+1) (Or.inl X.1.ne')).ofReal_comp).congr_deriv
      unfold w
      have e:x^(2*l+1-1)=x^(2*l+1)/x:=by
        rw [Real.rpow_sub X.1,Real.rpow_one]
      rw [e];push_cast;ring
    have I:=A.inner_jet S.continuous X
    apply (I.fun_div (wD.fun_mul (pD x).ofReal_comp) (mul_ne_zero w0 p0)).congr_deriv
    unfold outerD
    have x0:(x:ℂ)≠0:=ofReal_ne_zero.mpr X.1.ne'
    push_cast
    have q:p x=x*Q x:=rfl
    have eq:(p x:ℂ)=(x:ℂ)*(Q x:ℂ):=by exact_mod_cast q
    field_simp [w0,p0,x0]
    rw [eq]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
