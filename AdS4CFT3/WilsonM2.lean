import AdS4CFT3.LensCover
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Wrapped M2 on the circular Wilson disk in AdS₄ × S⁷/ℤₖ
The period is computed in the actual metric lens quotient. The three-dimensional
induced Gram determinant includes azimuthal and fiber-dependent height
derivatives. The standard M2 tension and classical flux normalization are
explicit. The renormalized saddle gives the Wilson exponential; a Wilson-loop
localization theorem is not built into this gravity calculation.
Reference: Giombi–Tseytlin, arXiv:2303.15207, eqs. (2.1)–(2.9). -/
noncomputable section
namespace AdS4CFT3.Wilson
open AdS4CFT3.Gravity AdS4CFT3.LensCover MeasureTheory Matrix Set Complex
open scoped Matrix Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def hopfLift (p:SevenSphere)(t:ℝ):SevenSphere:=Circle.exp t • p
def circleRadius (R:ℝ)(k:ℕ):ℝ:=R/k
/-- All (and only) return times of the actual Hopf fiber in the quotient,
obtained independently of the total quotient volume. -/
theorem hopf_returns {k:ℕ}(hk:0<k)(p:SevenSphere)(t:ℝ):
    projection k (hopfLift p t)=projection k p ↔ ∃j:ℤ,t=j*(2*Real.pi/k) := by
  rw [←ABJM.residual_angles hk]
  constructor
  · intro he
    have h:hopfLift p t∈MulAction.orbit (HopfGroup k) p:=Quotient.exact he
    obtain ⟨g,hg⟩:=MulAction.mem_orbit_iff.mp h
    obtain ⟨i,hi⟩:=sphere_has_nonzero_coord p
    have hcoord:=congrArg (fun q:SevenSphere=>q.val i) hg
    change (g.val:ℂ)*p.val i=((Circle.exp t):ℂ)*p.val i at hcoord
    have hh:g.val=Circle.exp t:=Subtype.ext (mul_right_cancel₀ hi hcoord)
    exact hh ▸ g.property
  · intro h
    exact Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨⟨Circle.exp t,h⟩,rfl⟩)
private theorem lift_deriv (p:SevenSphere)(t:ℝ):HasDerivAt (fun r:ℝ=>(hopfLift p r).val)
    (((Circle.exp t:ℂ)*Complex.I) • p.val) t:=by
  have hc:HasDerivAt (fun r:ℝ=>Complex.exp ((r:ℂ)*I)) (Complex.exp ((t:ℂ)*I)*I) t:=by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
  exact hc.smul_const p.val
theorem lift_speed (p:SevenSphere)(R:ℝ)(hR:0≤R)(t:ℝ):
    ‖deriv (fun r:ℝ=>R • (hopfLift p r).val) t‖=R := by
  have hd:HasDerivAt (fun r:ℝ=>R • (hopfLift p r).val) _ t:=(lift_deriv p t).const_smul R
  rw [hd.deriv,norm_smul,norm_smul,norm_mul,Circle.norm_coe,Complex.norm_I,
    mem_sphere_zero_iff_norm.mp p.property,Real.norm_of_nonneg hR]
  ring
def wrappedLength (p:SevenSphere)(R:ℝ)(k:ℕ):ℝ:=
  ∫t in 0..2*Real.pi/k, ‖deriv (fun s:ℝ=>R • (hopfLift p s).val) t‖
theorem wrapped_length (p:SevenSphere){R:ℝ}(hR:0≤R)(k:ℕ):
    wrappedLength p R k=2*Real.pi*circleRadius R k:=by
  simp [wrappedLength,lift_speed p R hR,circleRadius,intervalIntegral.integral_const];ring
/-- Radial, boundary angular and 2π-periodic internal angular coordinates.
a=L²/z² and b=(R/k)². No symmetry of the three height derivatives assumed. -/
def induced (a b r pr pθ pφ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![a*(1+pr^2), a*pr*pθ, a*pr*pφ;
     a*pr*pθ, a*(r^2+pθ^2), a*pθ*pφ;
     a*pr*pφ, a*pθ*pφ, b+a*pφ^2]
theorem induced_det (a b r pr pθ pφ:ℝ):
    (induced a b r pr pθ pφ).det=
    a^2*(b*(r^2*(1+pr^2)+pθ^2)+a*r^2*pφ^2) := by
  simp [induced,Matrix.det_fin_three];ring
theorem wrapped_calibration (L c r h pr pθ pφ:ℝ)(hc:0≤c)(hh:0<h) :
    c*L^2*graphFlux r h pr≤Real.sqrt (induced (L^2/h^2) (c^2) r pr pθ pφ).det := by
  have ha:0≤L^2/h^2:=by positivity
  let X:=r^2*(1+pr^2)+pθ^2
  have hx:0≤X:=by dsimp [X];positivity
  rw [induced_det]
  change _ ≤ Real.sqrt ((L^2/h^2)^2*(c^2*X+(L^2/h^2)*r^2*pφ^2))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]
  calc
    _ ≤ c*L^2*graphDensity r h pr pθ := mul_le_mul_of_nonneg_left (graph_flux_le r h pr pθ hh) (by positivity)
    _ = (L^2/h^2)*Real.sqrt (c^2*X) := by rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc];unfold graphDensity X;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) ha
def tension (ell:ℝ):ℝ:=1/((2*Real.pi)^2*ell^3)
def m2Cut (p:SevenSphere)(R ell a eps:ℝ)(k:ℕ):ℝ :=
  tension ell * wrappedLength p R k * radialArea (R/2) eps a (hemisphere a) (fun z=> -2*z)
def perimeterCT (R ell a eps:ℝ)(k:ℕ):ℝ :=
  tension ell*(2*Real.pi*circleRadius R k)*(2*Real.pi*(R/2)^2)*(a/eps)
theorem cutoff_subtraction (p:SevenSphere){R ell a eps:ℝ}(hR:0≤R)(he:0<eps)(hea:eps≤a)(k:ℕ):
    m2Cut p R ell a eps k-perimeterCT R ell a eps k= -R^3/(4*k*ell^3) := by
  rw [m2Cut,wrapped_length p hR,hemisphere_area _ _ _ he hea]
  unfold perimeterCT tension circleRadius
  field_simp [Real.pi_ne_zero];ring
theorem m2_action {k N:ℕ}{R ell a eps:ℝ}(p:SevenSphere)(hk:0<k)(hR:0<R)(hl:0<ell)(he:0<eps)(hea:eps≤a)
    (hf:(6/R)*(R^7*unitLensVolume k)=(2*Real.pi*ell)^6*N):
    m2Cut p R ell a eps k-perimeterCT R ell a eps k= -Real.pi*Real.sqrt (2*(N:ℝ)/k) := by
  rw [cutoff_subtraction p hR.le he hea]
  have hkr:0<(k:ℝ):=by exact_mod_cast hk
  have hn:0≤2*(N:ℝ)/k:=by positivity
  have hq:=flux_radius_sixth hk hR hf
  have heq:(R^3/(4*(k:ℝ)*ell^3))^2=(Real.pi*Real.sqrt (2*(N:ℝ)/k))^2:=by
    rw [mul_pow,Real.sq_sqrt hn]
    field_simp [hkr.ne',hl.ne'];linear_combination hq
  have hpos:0≤R^3/(4*(k:ℝ)*ell^3):=by positivity
  have hh:= (sq_eq_sq₀ hpos (by positivity : 0≤Real.pi*Real.sqrt (2*(N:ℝ)/k))).mp heq
  simpa only [neg_div,neg_mul] using congrArg Neg.neg hh
#print axioms hopf_returns
#print axioms wrapped_calibration
#print axioms m2_action
end AdS4CFT3.Wilson
