import AdS4CFT3.HydroElectricRNFiniteKRegularTip
import AdS4CFT3.HydroElectricRNFiniteKOpticalTip
import AdS4CFT3.ThermalHairJostSlabSolution
/-!
# Actual finite-momentum charged masters: one global compact Volterra slab

The coordinate x=1−u increases from future horizon to boundary.
The true compact lapse is p(x)=f(1−x), not an arbitrary positive
coefficient, and w=exp(−2s τ(1−x)) has nondecreasing modulus for
Re s≥0. Its signed load V(1−x) is uniformly bounded, independently
of a possibly negative master potential. The general optical fixed
point gives an actual continuous radial field for every horizon
amplitude, with no perturbative-in-momentum or frequency argument.
-/
noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

def p (a x:ℝ):ℝ:=f a (1-x)
def load (a K c x:ℝ):ℂ:=(V a K c (1-x):ℂ)
def w (a:ℝ) (s:ℂ) (x:ℝ):ℂ:=phase a (2*s) (1-x)
def horizonSlope (a K c:ℝ) (s H:ℂ):ℂ:=(V a K c 1:ℂ)*H/((3-a:ℝ)+2*s)

lemma reverse_chart {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):1-x∈Ico (0:ℝ) 1:=⟨sub_nonneg.mpr hx.2,sub_lt_self _ hx.1⟩
lemma reverse_chart_open {x:ℝ} (hx:x∈Ioo (0:ℝ) 1):1-x∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩

lemma p_factor (a x:ℝ):p a x=x*g a (1-x):=by
  unfold p;rw [(factored_deriv a (1-x)).1];ring

lemma pD (a x:ℝ):HasDerivAt (p a) (-fp a (1-x)) x:=by
  have r:HasDerivAt (fun v:ℝ=>1-v) (-1) x:=((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have B:HasDerivAt (fun v:ℝ=>f a (1-v)) (fp a (1-x)*(-1)) x:=(fp_is_deriv a (1-x)).comp x r
  exact B.congr_deriv (by ring)

lemma weightD {a x:ℝ} (ha:0≤a) (hot:a<3) (hx:x∈Ioc (0:ℝ) 1) (s:ℂ):
    HasDerivAt (w a s) (w a s x*(2*s*((p a x)⁻¹:ℝ))) x:=by
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have B:HasDerivAt (fun v:ℝ=>phase a (2*s) (1-v))
    ((-1:ℝ) • (-(2*s)*((f a (1-x))⁻¹:ℝ)*phase a (2*s) (1-x))) x:=(phaseD ha hot (reverse_chart hx) (2*s)).scomp x r
  apply B.congr_deriv
  unfold w p;simp only [Complex.real_smul];push_cast;ring

lemma w_nonzero (a:ℝ) (s:ℂ) (x:ℝ):w a s x≠0:=Complex.exp_ne_zero _
lemma weight_norm (a:ℝ) (s:ℂ) (x:ℝ):
    ‖w a s x‖=Real.exp (-(2*s.re)*depth a (1-x)):=by
  unfold w;rw [phase_norm];simp [Complex.mul_re]

lemma depth_reverse_anti {a:ℝ} (ha:0≤a) (hot:a<3):
    AntitoneOn (fun x:ℝ=>depth a (1-x)) (Ioc 0 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · intro x X;exact ((depthD ha hot (reverse_chart X)).continuousAt.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  · intro x X
    exact ((depthD ha hot (reverse_chart (interior_subset X))).comp x
      ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x))).differentiableAt.differentiableWithinAt
  · intro x X
    have h:=interior_subset X
    have B:=((depthD ha hot (reverse_chart h)).comp x ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x))).deriv
    change deriv (fun x:ℝ=>depth a (1-x)) x=_ at B
    rw [B]
    exact mul_nonpos_of_nonneg_of_nonpos
      (one_div_nonneg.mpr (exterior_positive ha hot (reverse_chart h)).le) (by norm_num)

theorem global_patch {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re):
    Jost.Patch 0 1 (gmin a) (vCap a K c) (w a s) (load a K c) (p a):=by
  constructor
  · norm_num
  · unfold gmin;positivity
  · unfold vCap;positivity
  · intro x X;exact (weightD ha hot X s).continuousAt.continuousWithinAt
  · exact (show Continuous (load a K c) by unfold load V;fun_prop).continuousOn
  · exact (show Continuous (p a) by unfold p f;fun_prop).continuousOn
  · intro x _;exact w_nonzero a s x
  · intro x X y Y xy;dsimp only;rw [weight_norm,weight_norm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (depth_reverse_anti ha hot X Y xy) (by linarith))
  · intro x X;unfold load;rw [Complex.norm_real,Real.norm_eq_abs]
    have h:=reverse_chart X;exact potential_bound ha ⟨h.1,h.2.le⟩
  · intro x X;rw [p_factor,sub_zero]
    have h:=reverse_chart X
    exact mul_le_mul_of_nonneg_right (g_lower ha hot ⟨h.1,h.2.le⟩).2 X.1.le |>.trans_eq (by ring)

def slabSolution {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (H:ℂ):ℝ→ℂ:=
  Classical.choose ((global_patch (K:=K) (c:=c) ha hot causal).exists_slab H)

theorem slab_solution {a K c:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re) (H:ℂ):
    Jost.Solves 0 1 (w a s) (load a K c) (p a) H (slabSolution (K:=K) (c:=c) ha hot causal H):=
  Classical.choose_spec ((global_patch ha hot causal).exists_slab H)

def lightSlope (a K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  Jost.inner 0 1 (w a s) (load a K c) Y x/(w a s x*(p a x:ℂ))

lemma p_nonzero {a x:ℝ} (ha:0≤a) (hot:a<3) (hx:x∈Ioc (0:ℝ) 1):
    (p a x:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot (reverse_chart hx)).ne'

theorem light_fieldD {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt Y (lightSlope a K c s Y x) x:=by
  have B:=(global_patch (K:=K) (c:=c) ha hot causal).integral_jet A.continuous X
  apply (B.const_add H).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
  exact A.equation u ⟨U.1.le,U.2.le⟩

theorem light_slopeD {a K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    (A:Jost.Solves 0 1 (w a s) (load a K c) (p a) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightSlope a K c s Y)
      ((load a K c x*Y x+((fp a (1-x):ℂ)-2*s)*lightSlope a K c s Y x)/(p a x:ℂ)) x:=by
  have X':x∈Ioc (0:ℝ) 1:=⟨X.1,X.2.le⟩
  have B:=(global_patch (K:=K) (c:=c) ha hot causal).inner_jet A.continuous X
  have p0:=p_nonzero ha hot X'
  have w0:=w_nonzero a s x
  apply (B.fun_div ((weightD ha hot X' s).fun_mul (pD a x).ofReal_comp) (mul_ne_zero w0 p0)).congr_deriv
  unfold lightSlope;push_cast;field_simp [p0,w0] <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
