import AdS4CFT3.SphereKernelMatch
import AdS4CFT3.JacobiNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact full-window angular spectrum, derived from the convergent Funk--Hecke
integral by a two-mode radial integration-by-parts recurrence. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

def angularWeight (a x:ℝ):ℝ:=(sin x)^(2*a)
def cosineMoment (a:ℝ)(n:ℕ):ℝ:=∫x in 0..π/2,angularWeight a x*cos (2*(n:ℝ)*x)
def weightedPolyMoment (a:ℝ)(n:ℕ):ℝ:=∫x in 0..π/2,angularWeight a x*cosPoly n (2*x)

private theorem weightI {a:ℝ}(ha:-(1/2:ℝ)<a):IntervalIntegrable (angularWeight a) volume 0 (π/2):=by
  by_cases hp:0≤2*a
  · exact ((continuous_rpow_const hp).comp continuous_sin).intervalIntegrable _ _
  have hpi:0<(2:ℝ)/π:=by positivity
  have hi:=((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=π/2) (by linarith : -1<2*a)).const_mul ((2/π)^(2*a)))
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le pi_div_two_pos.le] at hi ⊢
  apply hi.mono' (show Measurable (angularWeight a) by unfold angularWeight;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=π/2))] with x hx
  obtain ⟨hx0,hx1⟩:=hx
  have hs:0<sin x:=sin_pos_of_pos_of_lt_pi hx0 (by linarith[pi_pos])
  unfold angularWeight;rw[norm_of_nonneg (rpow_nonneg hs.le _),←mul_rpow hpi.le hx0.le]
  exact rpow_le_rpow_of_nonpos (mul_pos hpi hx0) (mul_le_sin hx0.le hx1) (le_of_not_ge hp)
private theorem cosI' {a:ℝ}(ha:-(1/2:ℝ)<a)(n:ℕ):IntervalIntegrable (fun x=>angularWeight a x*cos (2*(n:ℝ)*x)) volume 0 (π/2):=
  (weightI ha).mul_continuousOn (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
private theorem polyI' {a:ℝ}(ha:-(1/2:ℝ)<a)(n:ℕ):IntervalIntegrable (fun x=>angularWeight a x*cosPoly n (2*x)) volume 0 (π/2):=
  (weightI ha).mul_continuousOn ((polyC n).comp (continuous_const.mul continuous_id)).continuousOn

/-- Integrate the derivative of sin(x)^(2a+1) cos((2n+1)x). Both endpoint
terms vanish, including at the singular lower endpoint when a<0. -/
theorem cosine_moment_recurrence {a:ℝ}(ha:-(1/2:ℝ)<a)(n:ℕ):
    ((n:ℝ)+1+a)*cosineMoment a (n+1)=((n:ℝ)-a)*cosineMoment a n:=by
  let b:ℝ:=2*(n:ℝ)+1
  let F:=fun x:ℝ=>(sin x)^(2*a+1)*cos (b*x)
  let old:=fun x:ℝ=>angularWeight a x*cos (2*(n:ℝ)*x)
  let new:=fun x:ℝ=>angularWeight a x*cos (2*((n+1:ℕ):ℝ)*x)
  let C:ℝ:=(n:ℝ)+1+a;let D:ℝ:=a-(n:ℝ)
  have hF:Continuous F:=((continuous_rpow_const (by linarith : 0≤2*a+1)).comp continuous_sin).mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have H (x:ℝ)(hx:x∈Ioo 0 (π/2)):HasDerivAt F (C*new x+D*old x) x:=by
    have hxS:0<sin x:=sin_pos_of_pos_of_lt_pi hx.1 (by linarith[hx.2,pi_pos])
    have A:=((hasDerivAt_rpow_const (p:=2*a+1) (Or.inl hxS.ne')).comp x (hasDerivAt_sin x)).mul (((hasDerivAt_id x).const_mul b).cos)
    apply A.congr_deriv
    dsimp only[Function.comp_apply,id_eq]
    simp only[add_sub_cancel_right,mul_one]
    rw[rpow_add_one hxS.ne']
    unfold new old C D angularWeight b;push_cast
    rw[show 2*((n:ℝ)+1)*x=(2*(n:ℝ)+1)*x+x by ring,show 2*(n:ℝ)*x=(2*(n:ℝ)+1)*x-x by ring,cos_add,cos_sub];ring
  have OI:=cosI' ha n;have NI:=cosI' ha (n+1)
  have X:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_div_two_pos.le hF.continuousOn H ((NI.const_mul C).add (OI.const_mul D))
  have HE:cos (b*(π/2))=0:=by rw[show b*(π/2)=(n:ℝ)*π+π/2 by dsimp[b];ring,cos_add];simp[sin_nat_mul_pi]
  have F0:F 0=0:=by simp[F,zero_rpow (by linarith : 2*a+1≠0)]
  have FE:F (π/2)=0:=by simp[F,HE]
  rw[intervalIntegral.integral_add (f:=fun x=>C*new x) (g:=fun x=>D*old x) (NI.const_mul C) (OI.const_mul D),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,FE,F0] at X
  change C*cosineMoment a (n+1)+D*cosineMoment a n=0-0 at X;dsimp[C,D] at X;linear_combination X

private theorem poly_start {a:ℝ}(ha:-(1/2:ℝ)<a):weightedPolyMoment a 0=cosineMoment a 0+cosineMoment a 1:=by
  unfold weightedPolyMoment cosineMoment
  simp only[cosPoly,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,cos_zero,mul_one,mul_add]
  rw[intervalIntegral.integral_add (weightI ha) (show IntervalIntegrable (fun x:ℝ=>angularWeight a x*cos (2*x)) volume 0 (π/2) from by simpa using cosI' ha 1)]
private theorem poly_step {a:ℝ}(ha:-(1/2:ℝ)<a)(n:ℕ):
    weightedPolyMoment a (n+1)=weightedPolyMoment a n+cosineMoment a (n+2)+cosineMoment a (n+1):=by
  unfold weightedPolyMoment cosineMoment
  simp only[cosPoly,mul_add];push_cast
  have hx (v x:ℝ):v*(2*x)=2*v*x:=by ring
  simp_rw[hx]
  have HI (k:ℕ):=cosI' ha k
  have H1:=HI (n+1);have H2:=HI (n+2);push_cast at H1 H2
  rw[intervalIntegral.integral_add (f:=fun x=>angularWeight a x*cosPoly n (2*x)+angularWeight a x*cos (2*((n:ℝ)+2)*x)) (g:=fun x=>angularWeight a x*cos (2*((n:ℝ)+1)*x)) ((polyI' ha n).add H2) H1,intervalIntegral.integral_add (polyI' ha n) H2]

/-- A recurrence for the moments of the genuine spherical harmonic, including
a=0 without dividing by a. -/
theorem projected_recurrence {a:ℝ}(ha:-(1/2:ℝ)<a)(n:ℕ):
    ((n:ℝ)+1)*((n:ℝ)+2+a)*weightedPolyMoment a (n+1)=((n:ℝ)+2)*((n:ℝ)+1-a)*weightedPolyMoment a n:=by
  have key (j:ℕ):((j:ℝ)+1)*cosineMoment a (j+1)= -a*weightedPolyMoment a j:=by
    induction j with
    | zero=>have C:=cosine_moment_recurrence ha 0;norm_num at C ⊢;rw[poly_start ha];linear_combination C
    | succ m ih=>
      have C:=cosine_moment_recurrence ha (m+1);push_cast at C ⊢
      rw[poly_step ha];linear_combination C+ih
  have K:=key n;have C:=cosine_moment_recurrence ha (n+1);push_cast at C
  rw[poly_step ha];linear_combination ((n:ℝ)+1)*C+(2*(n:ℝ)+3)*K

/-- Actual Fourier-Zonal projection of a Δ-primary inverse-chord^(2Δ)
covariance in unit round S³ measure. -/
def conformalCov (d:ℝ)(l:ℕ):ℝ:=2/(π*((l:ℝ)+1))*∫t in 0..π,sin t*sin (((l:ℝ)+1)*t)*(2*(1-cos t))^(-d)
private theorem factor_half {x:ℝ}(hx:0<x)(hp:x≤π/2)(d:ℝ)(l:ℕ):
    sin (2*x)*sin (((l:ℝ)+1)*(2*x))*(2*(1-cos (2*x)))^(-d)=2*(4:ℝ)^(-d)*(angularWeight (1-d) x*cosPoly l (2*x)):=by
  have sp:0<sin x:=sin_pos_of_pos_of_lt_pi hx (by linarith[pi_pos])
  have eq:=angular_eq (show 0<2*x by positivity) (show 2*x≤π by linarith) l
  have Z:1-cos (2*x)=2*(sin x)^2:=by rw[cos_two_mul_eq_one_sub];ring
  unfold angularNumerator at eq;rw[Z] at eq
  have hnr:2*sin x^2≠0:=by positivity
  have E:= (div_eq_iff hnr).mp eq
  rw[Z,E,show 2*(2*sin x^2)=4*sin x^2 by ring,mul_rpow (by norm_num : (0:ℝ)≤4) (sq_nonneg _),←rpow_natCast (sin x) 2,←rpow_mul sp.le]
  unfold angularWeight;norm_num only[Nat.cast_ofNat]
  have hpow:(sin x)^(2:ℝ)*(sin x)^(2*(-d))=(sin x)^(2*(1-d)):=by rw[←rpow_add sp];congr 1;ring
  rw[←hpow];ring

theorem conformalCov_moment (d:ℝ)(l:ℕ):
    conformalCov d l=8*(4:ℝ)^(-d)/(π*((l:ℝ)+1))*weightedPolyMoment (1-d) l :=by
  let F:=fun t:ℝ=>sin t*sin (((l:ℝ)+1)*t)*(2*(1-cos t))^(-d)
  have X:=intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=π/2) F (2:ℝ)
  simp only[mul_zero,show (2:ℝ)*(π/2)=π by ring,smul_eq_mul] at X
  have Y:(∫x in 0..π/2,F (2*x))=∫x in 0..π/2,2*(4:ℝ)^(-d)*(angularWeight (1-d) x*cosPoly l (2*x)):=by
    apply intervalIntegral.integral_congr_ae;filter_upwards with x hx;rw[uIoc_of_le pi_div_two_pos.le] at hx;exact factor_half hx.1 hx.2 d l
  change 2/(π*((l:ℝ)+1))*(∫t in 0..π,F t)=_;rw[←X,Y,intervalIntegral.integral_const_mul];unfold weightedPolyMoment;ring

/-- Exact full-window ratio, derived including the singular endpoint of the
CFT chordal integral. -/
theorem full_window_ratio {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    conformalCov d (l+1)=((l:ℝ)+d)/((l:ℝ)+3-d)*conformalCov d l:=by
  have C:=projected_recurrence (a:=1-d) (by linarith) l
  rw[conformalCov_moment,conformalCov_moment];push_cast
  have l0:(0:ℝ)<l+1:=by positivity
  have l1:(0:ℝ)<l+1+1:=by positivity
  have l2:(0:ℝ)<l+3-d:=by linarith[Nat.cast_nonneg (α:=ℝ) l]
  field_simp[pi_ne_zero,l0.ne',l1.ne',l2.ne'];linear_combination C

/-- Absolute normalization from the same angular integral by the monotone change
u=sin²x. The endpoint where the Jacobian vanishes is not treated as a pointwise cancellation. -/
theorem zero_moment_beta {a:ℝ}(ha:-(1/2:ℝ)<a):cosineMoment a 0=Gamma (a+1/2)*Gamma (1/2)/(2*Gamma (a+1)):=by
  let f:=fun x:ℝ=>(sin x)^2;let fp:=fun x:ℝ=>2*sin x*cos x
  let g:=fun u:ℝ=>u^(a-1/2)*(1-u)^(-(1/2:ℝ))
  have hD (x:ℝ):HasDerivAt f (fp x) x:=by apply ((hasDerivAt_sin x).pow 2).congr_deriv;norm_num[fp]
  have U:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=(0:ℝ)) (b:=π/2) (g:=g) (f:=f) (f':=fp) (continuous_sin.pow 2).continuousOn (fun x _=>hD x) (by
    intro x hx;rw[min_eq_left pi_div_two_pos.le,max_eq_right pi_div_two_pos.le] at hx
    have hS:0<sin x:=sin_pos_of_pos_of_lt_pi hx.1 (by linarith[hx.2,pi_pos]);have hC:0<cos x:=cos_pos_of_mem_Ioo ⟨by linarith[hx.1,pi_pos],hx.2⟩
    unfold fp;positivity)
  have I:(∫x in 0..π/2,(g ∘ f) x*fp x)=∫x in 0..π/2,2*angularWeight a x:=by
    apply intervalIntegral.integral_congr_ae;filter_upwards [show ∀ᵐ x:ℝ ∂volume,x≠π/2 by simp[ae_iff]] with x he hx
    rw[uIoc_of_le pi_div_two_pos.le] at hx
    have hS:0<sin x:=sin_pos_of_pos_of_lt_pi hx.1 (by linarith[hx.2,pi_pos]);have hC:0<cos x:=cos_pos_of_mem_Ioo ⟨by linarith[hx.1,pi_pos],lt_of_le_of_ne hx.2 he⟩
    have h1:((sin x)^2)^(a-1/2)=(sin x)^(2*(a-1/2)):=by rw[←rpow_natCast (sin x) 2,←rpow_mul hS.le];norm_num
    have h2:((cos x)^2)^(-(1/2:ℝ))=(cos x)⁻¹:=by rw[←rpow_natCast (cos x) 2,←rpow_mul hC.le];norm_num;exact rpow_neg_one _
    have h3:1-sin x^2=cos x^2:=by linarith[sin_sq_add_cos_sq x]
    have h4:(sin x)^(2*(a-1/2))*sin x=(sin x)^(2*a):=by rw[←rpow_add_one hS.ne',show 2*(a-1/2)+1=2*a by ring]
    change ((sin x^2)^(a-1/2)*(1-sin x^2)^(-(1/2:ℝ)))*(2*sin x*cos x)=2*(sin x)^(2*a)
    rw[h1,h3,h2,←h4];field_simp[hC.ne']
  rw[I,intervalIntegral.integral_const_mul] at U
  have f0:f 0=0:=by simp[f]
  have fE:f (π/2)=1:=by simp[f]
  rw[f0,fE] at U
  have eB:g=fun u:ℝ=>u^(a+1/2-1)*(1-u)^((1/2:ℝ)-1):=by funext u;unfold g;rw[show a+1/2-1=a-1/2 by ring,show (1/2:ℝ)-1= -(1/2) by ring]
  rw[eB,AdS4CFT3.JacobiNorm.beta_integral (by linarith) (by norm_num),show a+1/2+1/2=a+1 by ring] at U
  unfold cosineMoment;simp only[Nat.cast_zero,mul_zero,zero_mul,cos_zero,mul_one];linear_combination U/2

private theorem projected_seed {a:ℝ}(ha:-(1/2:ℝ)<a):
    weightedPolyMoment a 0=Gamma (a+1/2)*Gamma (1/2)/(2*Gamma (a+2)):=by
  have C:=cosine_moment_recurrence ha 0;norm_num at C
  have R:(1+a)*weightedPolyMoment a 0=cosineMoment a 0:=by rw[poly_start ha];linear_combination C
  have hp:0<a+1:=by linarith
  have U:weightedPolyMoment a 0=cosineMoment a 0/(a+1):=by apply (eq_div_iff hp.ne').2;linear_combination R
  rw[U,zero_moment_beta ha,show a+2=(a+1)+1 by ring,Gamma_add_one hp.ne'];simp only[div_eq_mul_inv,mul_inv_rev];ring

def sphereCoefficient (d:ℝ):ℝ:=4*(4:ℝ)^(-d)*Gamma (3/2-d)*Gamma (1/2)/(π*Gamma d)

/-- The gamma ratio on every mode is a *theorem about the actual CFT integral*,
not an input spectral definition. It contains the full normalization of the
squared chordal distance kernel with total S³ volume normalized to one. -/
theorem sphere_covariance_gamma {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):
    conformalCov d l=sphereCoefficient d*Gamma ((l:ℝ)+d)/Gamma ((l:ℝ)+3-d):=by
  have dp:0<d:=by linarith
  induction l with
  | zero=>rw[conformalCov_moment,projected_seed (by linarith : -(1/2:ℝ)<1-d)]
          simp only[Nat.cast_zero,zero_add,mul_one];unfold sphereCoefficient
          rw[show 1-d+1/2=3/2-d by ring,show 1-d+2=3-d by ring]
          have hp:0<3-d:=by linarith
          field_simp[pi_ne_zero,(Gamma_pos_of_pos dp).ne',(Gamma_pos_of_pos hp).ne'];ring
  | succ n ih=>rw[full_window_ratio hd hD,ih];push_cast
               have A:0<(n:ℝ)+d:=by positivity
               have B:0<(n:ℝ)+3-d:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
               rw[show (n:ℝ)+1+d=((n:ℝ)+d)+1 by ring,show (n:ℝ)+1+3-d=((n:ℝ)+3-d)+1 by ring,Gamma_add_one A.ne',Gamma_add_one B.ne'];simp only[div_eq_mul_inv,mul_inv_rev];ring

theorem conformalCov_positive {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):0<conformalCov d l:=by
  rw[sphere_covariance_gamma hd hD];unfold sphereCoefficient
  have dp:0<d:=by linarith
  have gd:=Gamma_pos_of_pos dp;have gu:=Gamma_pos_of_pos (show 0<3/2-d by linarith)
  have gh:=Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
  have gA:=Gamma_pos_of_pos (show 0<(l:ℝ)+d by positivity);have gB:=Gamma_pos_of_pos (show 0<(l:ℝ)+3-d by linarith[Nat.cast_nonneg (α:=ℝ) l]);positivity

/-- Genuine integrability before the harmonic quotient is taken; the
spectrally evaluated improper integral never relies on a totalized value. -/
theorem conformalCov_integrability {d:ℝ}(hd:1/2<d)(hD:d<3/2)(l:ℕ):IntervalIntegrable (fun t=>sin t*sin (((l:ℝ)+1)*t)*(2*(1-cos t))^(-d)) volume 0 π:=by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero;intro H;have C:=conformalCov_positive hd hD l;unfold conformalCov at C;rw[H,mul_zero] at C;exact (lt_irrefl _ C)

#print axioms sphere_covariance_gamma
#print axioms conformalCov_integrability
#print axioms cosine_moment_recurrence
#print axioms full_window_ratio
end
end AdS4CFT3.Scalar.SphereFlow
