import AdS4CFT3.SphereBallFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Independent Dirichlet-to-Neumann scattering on the hyperbolic ball.
The zonal harmonic is a genuine regular polynomial at both poles. The leading
trace is integrated with the spherical measure and an exact stereographic Jacobian;
the independently differentiated conormal is normalized by that leading trace. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def zonal (l:ℕ)(t:ℝ):ℝ:=(Polynomial.Chebyshev.U ℝ l).eval t/((l:ℝ)+1)
def poleArg (r:ℝ):ℝ:=(1-r^2)/(1+r^2)
def poleSource (d:ℝ)(l:ℕ)(y:E3):ℝ:=(1+‖y‖^2)^(d-3)*zonal l (poleArg ‖y‖)

private theorem zonal_cont (l:ℕ):Continuous (zonal l):=by unfold zonal;fun_prop
@[simp] theorem zonal_one (l:ℕ):zonal l 1=1:=by
  unfold zonal;rw[Polynomial.Chebyshev.U_eval_one];push_cast;exact div_self (by positivity)
private theorem poleArg_cont:Continuous poleArg:=by unfold poleArg;exact (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2)) (fun r=>show 1+r^2≠0 by positivity)
private theorem poleArg_Icc (r:ℝ):poleArg r∈Icc (-1:ℝ) 1:=by
  have hr:0<1+r^2:=by positivity
  constructor
  · unfold poleArg;rw[le_div_iff₀ hr];nlinarith[sq_nonneg r]
  · unfold poleArg;rw[div_le_iff₀ hr];nlinarith[sq_nonneg r]
theorem poleSource_cont (d:ℝ)(l:ℕ):Continuous (poleSource d l):=by
  have H:Continuous (fun y:E3=>(1+‖y‖^2)^(d-3)):=continuous_iff_continuousAt.mpr fun y=>((continuousAt_const.add (continuous_norm.continuousAt.pow 2)).rpow_const (Or.inl (show 1+‖y‖^2≠0 by positivity)))
  exact H.mul ((zonal_cont l).comp (poleArg_cont.comp continuous_norm))
@[simp] theorem poleSource_zero (d:ℝ)(l:ℕ):poleSource d l 0=1:=by simp[poleSource,poleArg]
private theorem poleSource_bounds {d:ℝ}(hD:d<3/2)(l:ℕ):
    Integrable (poleSource d l) ∧ ∃B:ℝ,∀y,|poleSource d l y|≤B:=by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn ((zonal_cont l).continuousOn (s:=Icc (-1:ℝ) 1))
  have H (y:E3):|poleSource d l y|≤(1+‖y‖^2)^(d-3)*B:=by
    unfold poleSource;rw[abs_mul,abs_of_nonneg (rpow_nonneg (by positivity) _)]
    exact mul_le_mul_of_nonneg_left (hB _ (poleArg_Icc _)) (rpow_nonneg (by positivity) _)
  constructor
  · apply ((kernelShape_integrable (d:=3-d) (by linarith)).mul_const B).mono' (poleSource_cont d l).aestronglyMeasurable
    filter_upwards with y;simpa only[Real.norm_eq_abs,kernelShape,show -(3-d)=d-3 by ring] using H y
  · refine ⟨B,fun y=>(H y).trans ?_⟩
    have BP:0≤B:=(norm_nonneg _).trans (hB 1 ⟨by norm_num,le_rfl⟩)
    exact mul_le_of_le_one_left BP (rpow_le_one_of_one_le_of_nonpos (by linarith[sq_nonneg ‖y‖]) (by linarith))

private def radialSpec (d:ℝ)(l:ℕ)(r:ℝ):ℝ:=r^2*(r^(-(2*d))*((1+r^2)^(d-3)*zonal l (poleArg r)))

private theorem radial_trace (d:ℝ)(l:ℕ):traceRiesz d (poleSource d l)=4*π*∫ r in Ioi (0:ℝ),radialSpec d l r:=by
  have H:=integral_fun_norm_addHaar (volume:Measure E3) (fun r:ℝ=>r^(-(2*d))*((1+r^2)^(d-3)*zonal l (poleArg r)))
  have HB:(volume:Measure E3).real (Metric.ball 0 1)=π*4/3:=by
    rw[Measure.real,EuclideanSpace.volume_ball_fin_three];simp[ENNReal.toReal_ofReal (show 0≤π*4/3 by positivity)]
  simp only[show Module.finrank ℝ E3 = 3 by simp[E3],HB,show 3-1=2 by decide,nsmul_eq_mul,smul_eq_mul] at H
  unfold traceRiesz Riesz.power poleSource;rw[H];unfold radialSpec;push_cast;ring

private theorem tan_image_pos:tan '' Ioo (0:ℝ) (π/2)=Ioi 0:=by
  ext r;constructor
  · rintro ⟨x,hx,rfl⟩;exact tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  · intro hr;exact ⟨arctan r,⟨arctan_pos.mpr hr,arctan_lt_pi_div_two _⟩,tan_arctan _⟩
private theorem tan_inj_pos:InjOn tan (Ioo (0:ℝ) (π/2)):=by
  intro a ha b hb he;have E:=congrArg arctan he
  simpa only[arctan_tan (show -(π/2)<a by linarith[ha.1,pi_pos]) ha.2,arctan_tan (show -(π/2)<b by linarith[hb.1,pi_pos]) hb.2] using E

private theorem cosPoly_eq_eval {t:ℝ}(ht:0<t)(hp:t≤π)(l:ℕ):
    cosPoly l t=(1+cos t)*(Polynomial.Chebyshev.U ℝ l).eval (cos t):=by
  have D:1-cos t≠0:=by
    have C:cos t<1:=by simpa using cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hp ht
    linarith
  have U:=Polynomial.Chebyshev.U_real_cos t (l:ℤ);push_cast at U
  rw[←angular_eq ht hp,angularNumerator,←U,div_eq_iff D]
  linear_combination (Polynomial.Chebyshev.U ℝ l).eval (cos t)*(sin_sq_add_cos_sq t)

private theorem radial_change {x:ℝ}(hx:x∈Ioo 0 (π/2))(d:ℝ)(l:ℕ):
    |1/cos x^2| *radialSpec d l (tan x)=(1/(2*((l:ℝ)+1)))*(angularWeight (1-d) x*cosPoly l (2*x)):=by
  have S:=sin_pos_of_pos_of_lt_pi hx.1 (show x<π by linarith[hx.2,pi_pos])
  have C:=cos_pos_of_mem_Ioo (show x∈Ioo (-(π/2)) (π/2) from ⟨by linarith[hx.1,pi_pos],hx.2⟩)
  have T:=tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have E:0<1+tan x^2:=by positivity
  have A:1+tan x^2=(cos x^2)⁻¹:=by apply inv_injective;simpa only[inv_inv] using inv_one_add_tan_sq C.ne'
  have W:poleArg (tan x)=cos (2*x):=by
    rw[poleArg,cos_two_mul_eq_one_sub,←tan_sq_div_one_add_tan_sq C.ne'];field_simp[E.ne'];ring
  have P:tan x^2*(tan x)^(-(2*d))=(tan x)^(2-2*d):=by
    rw[←rpow_natCast (tan x) 2,←rpow_add T];congr 1
  have Q:(1+tan x^2)*(1+tan x^2)^(d-3)=(cos x)^(4-2*d):=by
    rw[mul_comm,←rpow_add_one E.ne',A,inv_rpow (sq_nonneg _),←rpow_neg (sq_nonneg _),←rpow_natCast (cos x) 2,←rpow_mul C.le];congr 1;push_cast;ring
  have Z:(tan x)^(2-2*d)*(cos x)^(4-2*d)=(sin x)^(2*(1-d))*(cos x)^2:=by
    rw[tan_eq_sin_div_cos,div_rpow S.le C.le,show 4-2*d=(2-2*d)+2 by ring,rpow_add C,rpow_two,show 2*(1-d)=2-2*d by ring];field_simp[(rpow_pos_of_pos C (2-2*d)).ne']
  have K:=cosPoly_eq_eval (show 0<2*x by linarith[hx.1]) (show 2*x≤π by linarith[hx.2]) l
  have J:1+cos (2*x)=2*cos x^2:=by rw[cos_two_mul];ring
  rw[abs_of_pos (by positivity : 0<1/cos x^2),one_div,←A,radialSpec,W]
  calc
    _=(tan x^2*(tan x)^(-(2*d)))*((1+tan x^2)*(1+tan x^2)^(d-3))*zonal l (cos (2*x)):=by ring
    _=_:=by rw[P,Q,Z,K,J];unfold zonal angularWeight;field_simp[show (l:ℝ)+1≠0 by positivity] <;> ring

private theorem radial_angular (d:ℝ)(l:ℕ):
    (∫ r in Ioi (0:ℝ),radialSpec d l r)=(1/(2*((l:ℝ)+1)))*weightedPolyMoment (1-d) l:=by
  have M:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo 0 (π/2)) (f:=tan) measurableSet_Ioo (fun x hx=>(hasDerivAt_tan (cos_pos_of_mem_Ioo (show x∈Ioo (-(π/2)) (π/2) from ⟨by linarith[hx.1,pi_pos],hx.2⟩)).ne').hasDerivWithinAt) tan_inj_pos (radialSpec d l)
  rw[tan_image_pos] at M
  rw[M,weightedPolyMoment,intervalIntegral.integral_of_le pi_div_two_pos.le,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo;intro x hx;exact radial_change hx d l

/-- Actual integral over the boundary at finite bulk depth. The unit-trace
normalization below depends on neither an assumed scattering formula nor a
postulated multiplier. -/
def ballHarmonic (d:ℝ)(l:ℕ)(z:ℝ):ℝ:=ballSource d (poleSource d l) z

theorem ballHarmonic_trace {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    Tendsto (ballHarmonic d l) (𝓝[>]0) (𝓝 (conformalCov d l)):=by
  obtain ⟨I,B,H⟩:=poleSource_bounds hD l
  have L:=subPoisson_trace (by linarith : 0<d) hD I H
  have Hh:Tendsto (fun z:ℝ=>z/2) (𝓝[>]0) (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_id.div_const (2:ℝ)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)),by filter_upwards[self_mem_nhdsWithin] with z hz using div_pos (show 0<z from hz) (by norm_num : (0:ℝ)<2)⟩
  have T:4/π^2*(4:ℝ)^(-d)*traceRiesz d (poleSource d l)=conformalCov d l:=by
    rw[radial_trace,radial_angular,conformalCov_moment];field_simp[pi_ne_zero,show (l:ℝ)+1≠0 by positivity];ring
  rw[←T];exact (L.comp Hh).const_mul _

theorem ballHarmonic_flux {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (ballHarmonic d l) z) (𝓝[>]0) (𝓝 (sphereFlux d)):=by
  change Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (ballSource d (poleSource d l)) z) _ _
  simpa only[poleSource_zero,mul_one] using ball_flux_limit hd (poleSource_bounds hD l).1 (poleSource_cont d l).continuousAt

/-- The bulk mode normalized to one unit of leading source. -/
def unitBallMode (d:ℝ)(l:ℕ)(z:ℝ):ℝ:=ballHarmonic d l z/conformalCov d l

theorem unitBallMode_trace {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    Tendsto (unitBallMode d l) (𝓝[>]0) (𝓝 1):=by
  change Tendsto (fun z=>ballHarmonic d l z/conformalCov d l) _ _
  simpa only[div_self (conformalCov_positive hd hD l).ne'] using (ballHarmonic_trace hd hD l).div_const (conformalCov d l)

theorem ball_DtN_inverse {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (unitBallMode d l) z) (𝓝[>]0) (𝓝 (sphereFlux d/conformalCov d l)):=by
  apply ((ballHarmonic_flux hd hD l).div_const (conformalCov d l)).congr'
  filter_upwards with z;unfold unitBallMode;rw[deriv_div_const];ring

private theorem spectrum_normalization (k a b g u v c q:ℝ)(hk:k≠0)(hb:b≠0)(hg:g≠0)(hu:u≠0)(hv:v≠0)(hc:c≠0)(hqc:q=c^2):
    ((1/4)/k)*a/b*v/u=(a/(c*g))/(4*k*b*c/(q*g)*u/v):=by
  rw[hqc];field_simp[hk,hb,hg,hu,hv,hc]

/-- Complete spherical scattering multiplier in geodesic defining function.
For ν=3/2−d it is 2^(1−2ν) Γ(1−ν)/Γ(ν) times the conformal fractional-Laplacian
spectrum. Both pieces of boundary data were computed as actual independent limits. -/
theorem full_ball_scattering {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (unitBallMode d l) z) (𝓝[>]0)
      (𝓝 ((2:ℝ)^(2*d-2)*Gamma (d-1/2)/Gamma (3/2-d)*Gamma ((l:ℝ)+3-d)/Gamma ((l:ℝ)+d))):=by
  have R:=ball_DtN_inverse hd hD l
  rw[sphereFlux_gamma hd,sphere_covariance_gamma hd hD,sphereCoefficient,Gamma_one_half_eq] at R
  have dp:0<d:=by linarith
  have pow4:(4:ℝ)^(-d)*(2:ℝ)^(2*d-2)=1/4:=by
    rw[show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,←rpow_mul (by norm_num : (0:ℝ)≤2),←rpow_add (by norm_num : (0:ℝ)<2),show 2*(-d)+(2*d-2)= -(2:ℝ) by ring,rpow_neg (by norm_num : (0:ℝ)≤2)];norm_num
  suffices C:(2:ℝ)^(2*d-2)*Gamma (d-1/2)/Gamma (3/2-d)*Gamma ((l:ℝ)+3-d)/Gamma ((l:ℝ)+d)=
      (Gamma (d-1/2)/(sqrt π*Gamma d))/(4*(4:ℝ)^(-d)*Gamma (3/2-d)*sqrt π/(π*Gamma d)*Gamma ((l:ℝ)+d)/Gamma ((l:ℝ)+3-d)) by rw[C];exact R
  have g0:=Gamma_pos_of_pos dp;have gs:=Gamma_pos_of_pos (show 0<3/2-d by linarith)
  have ga:=Gamma_pos_of_pos (show 0<(l:ℝ)+d by positivity);have gb:=Gamma_pos_of_pos (show 0<(l:ℝ)+3-d by linarith [Nat.cast_nonneg (α:=ℝ) l])
  have fp:0<(4:ℝ)^(-d):=by positivity
  have G:(2:ℝ)^(2*d-2)=(1/4)/(4:ℝ)^(-d):=by apply (eq_div_iff fp.ne').2;rw[mul_comm];exact pow4
  rw[G];exact spectrum_normalization _ _ _ _ _ _ _ _ fp.ne' gs.ne' g0.ne' ga.ne' gb.ne' (sqrt_pos.mpr pi_pos).ne' (sq_sqrt pi_pos.le).symm

#print axioms ballHarmonic_trace
#print axioms full_ball_scattering
end
end AdS4CFT3.Scalar.SphereFlow
