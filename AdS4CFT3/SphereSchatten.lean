import AdS4CFT3.SphereFunkHecke
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries

/-! True ultraviolet degree of the mixed-scalar S³ determinant, including the
S³ angular multiplicity. Gamma asymptotics here follow from Euler's product
limit, not from a postulated continuum spectral density. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real Filter Asymptotics
open scoped Topology BigOperators
noncomputable section

theorem sphereCoefficient_pos {d:ℝ}(hd:1/2<d)(hD:d<3/2):0<sphereCoefficient d:=by
  unfold sphereCoefficient;have a:=Gamma_pos_of_pos (show 0<3/2-d by linarith);have b:=Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2);have c:=Gamma_pos_of_pos (show 0<d by linarith);positivity

private theorem prod_gamma {x:ℝ}(hx:0<x)(n:ℕ):
    (∏j ∈ Finset.range (n+1),(x+j))=Gamma ((n:ℝ)+1+x)/Gamma x:=by
  induction n with
  | zero=>simp[add_comm,Gamma_add_one hx.ne',(Gamma_pos_of_pos hx).ne']
  | succ n ih=>rw[Finset.prod_range_succ,ih];push_cast
               rw[show (n:ℝ)+1+1+x=((n:ℝ)+1+x)+1 by ring,Gamma_add_one (show (n:ℝ)+1+x≠0 by positivity)];ring

private def scaledGamma (x:ℝ)(n:ℕ):ℝ:=(n:ℝ)^x*(n.factorial:ℝ)/Gamma ((n:ℝ)+1+x)
private theorem scaledGamma_limit {x:ℝ}(hx:0<x):Tendsto (scaledGamma x) atTop (𝓝 1):=by
  have T:=(GammaSeq_tendsto_Gamma x).div_const (Gamma x);rw[div_self (Gamma_pos_of_pos hx).ne'] at T;apply T.congr
  intro n;unfold scaledGamma GammaSeq;rw[prod_gamma hx n];field_simp[(Gamma_pos_of_pos hx).ne',(Gamma_pos_of_pos (show 0<(n:ℝ)+1+x by positivity)).ne']

/-- The UV coefficient and exponent appear as a genuine harmonic limit; no
assumption identifying the integer modes with a flat-space momentum integral. -/
theorem covariance_UV {d:ℝ}(hd:1/2<d)(hD:d<3/2):
    Tendsto (fun n:ℕ=>(n:ℝ)^(3-2*d)*conformalCov d (n+1)) atTop (𝓝 (sphereCoefficient d)):=by
  have dx:0<d:=by linarith
  have dy:0<3-d:=by linarith
  have H:=((scaledGamma_limit dy).div (scaledGamma_limit dx) one_ne_zero).const_mul (sphereCoefficient d)
  simp only[div_one,mul_one] at H;apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hx:=Gamma_pos_of_pos (show 0<(n:ℝ)+1+d by positivity)
  have hy:=Gamma_pos_of_pos (show 0<(n:ℝ)+1+(3-d) by positivity)
  have hf:(n.factorial:ℝ)≠0:=by positivity
  have hpow:(n:ℝ)^(3-2*d)=(n:ℝ)^(3-d)/(n:ℝ)^d:=by rw[←rpow_sub hn'];congr 1;ring
  rw[sphere_covariance_gamma hd hD,hpow];push_cast;rw[show (n:ℝ)+1+3-d=(n:ℝ)+1+(3-d) by ring]
  simp only[Pi.div_apply];unfold scaledGamma;field_simp[hf,hx.ne',hy.ne',(rpow_pos_of_pos hn' d).ne']

/-- Complete sharp convergence criterion, including logarithmic borderline.
For p>0 this is the Schatten-p test for the S³ harmonic spectrum; the
mathematical equivalence is valid for all real p since kℓ is positive. -/
theorem covariance_schatten_iff {d:ℝ}(hd:1/2<d)(hD:d<3/2)(p:ℝ):
    Summable (fun l:ℕ=>((l:ℝ)+1)^2*(conformalCov d l)^p) ↔ 3<(3-2*d)*p :=by
  let b:=3-2*d;let C:=sphereCoefficient d
  have cp:0<C:=sphereCoefficient_pos hd hD
  have hk:=covariance_UV hd hD
  have hr:Tendsto (fun n:ℕ=>((n:ℝ)+2)/(n:ℝ)) atTop (𝓝 1):=by
    have N:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have H:=(N.const_mul 2).const_add 1;simp only[mul_zero,add_zero] at H;apply H.congr'
    filter_upwards[eventually_gt_atTop (0:ℕ)] with n hn;field_simp[(show (n:ℝ)≠0 by exact_mod_cast hn.ne')]
  have H:=(hr.pow 2).mul ((continuousAt_rpow_const C p (Or.inl cp.ne')).tendsto.comp hk)
  simp only[one_pow,one_mul] at H
  let M:=fun n:ℕ=>((n:ℝ)+2)^2*(conformalCov d (n+1))^p
  let S:=fun n:ℕ=>(n:ℝ)^(2-b*p)
  have D:Tendsto (fun n:ℕ=>M n/S n) atTop (𝓝 (C^p)):=by
    apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn':0<(n:ℝ):=by exact_mod_cast hn
    have P:=conformalCov_positive hd hD (n+1)
    change (((n:ℝ)+2)/(n:ℝ))^2*((n:ℝ)^b*conformalCov d (n+1))^p=((n:ℝ)+2)^2*(conformalCov d (n+1))^p/(n:ℝ)^(2-b*p)
    rw[mul_rpow (rpow_nonneg hn'.le _) P.le,←rpow_mul hn'.le,rpow_sub hn',rpow_two,div_pow];simp only[div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  have T:Summable M ↔ Summable S:=(isTheta_of_div_tendsto_nhds_ne_zero D (rpow_pos_of_pos cp p).ne').symm.summable_iff_nat
  have E:Summable (fun l:ℕ=>((l:ℝ)+1)^2*(conformalCov d l)^p) ↔ Summable M:=by
    rw[←summable_nat_add_iff 1];apply summable_congr;intro n;unfold M;push_cast;ring
  rw[E,T];change Summable (fun n:ℕ=>(n:ℝ)^(2-b*p)) ↔ _;rw[summable_nat_rpow];dsimp[b];constructor <;> intro h <;> linarith

#print axioms covariance_UV
#print axioms covariance_schatten_iff
end
end AdS4CFT3.Scalar.SphereFlow
