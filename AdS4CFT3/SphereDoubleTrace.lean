import AdS4CFT3.BulkRelativeDeterminant
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Round-S³ one-loop scalar double-trace free-energy difference at m²L²=−2.
The angular interface is the standard S³ scalar harmonic decomposition, one
(ℓ/2,ℓ/2) block under SU(2)×SU(2). The bulk radial equation, FG source/response,
convergent spectral series and its zeta-regularized determinant are evaluated.
The physical free-energy convention is +½ log det P with P the positive DtN. -/
namespace AdS4CFT3.Scalar.SphereFlow
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Positive conformal factor for g_H = x(r)⁻² g_flat on the unit four-ball. -/
def ballX (r:ℝ):ℝ:=(1-r^2)/2
def ballKG (l:ℕ)(u:ℝ→ℝ)(r:ℝ):ℝ:=
  (ballX r)^2*(deriv (deriv u) r+3/r*deriv u r-(l:ℝ)*(l+2)/r^2*u r)+2*ballX r*r*deriv u r+2*u r
def flatRadial (l:ℕ)(u:ℝ→ℝ)(r:ℝ):ℝ:=r^2*deriv (deriv u) r+3*r*deriv u r-(l:ℝ)*(l+2)*u r
private theorem XD (r:ℝ):HasDerivAt ballX (-r) r:=by
  apply (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_pow 2 r)).div_const 2).congr_deriv;norm_num;ring

/-- The conformal scalar operator is conjugate to the flat radial Laplacian
with exactly the S³ harmonic eigenvalue ℓ(ℓ+2). -/
theorem ball_conjugacy (l:ℕ){r:ℝ}(hr:r≠0)(u:ℝ→ℝ)(hu:Differentiable ℝ u)(hdu:DifferentiableAt ℝ (deriv u) r):
    ballKG l (fun t=>ballX t*u t) r=(ballX r)^3/r^2*flatRadial l u r:=by
  have D:deriv (fun t=>ballX t*u t)=fun t=>(-t)*u t+ballX t*deriv u t:=funext fun t=>((XD t).mul (hu t).hasDerivAt).deriv
  have DD:HasDerivAt (fun t=>(-t)*u t+ballX t*deriv u t)
      ((-1)*u r+(-r)*deriv u r+((-r)*deriv u r+ballX r*deriv (deriv u) r)) r:=
    (((hasDerivAt_id r).neg).mul (hu r).hasDerivAt).add ((XD r).mul hdu.hasDerivAt)
  unfold ballKG flatRadial;rw[D,DD.deriv];unfold ballX;field_simp[hr];ring

private theorem powDiff (l:ℕ):Differentiable ℝ (fun r:ℝ=>r^l):=fun r=>(hasDerivAt_pow l r).differentiableAt
private theorem powPrime (l:ℕ):deriv (fun r:ℝ=>r^l)=fun r=>(l:ℝ)*r^(l-1):=funext fun r=>deriv_pow_field l
private theorem powPrimeDiff (l:ℕ):Differentiable ℝ (deriv (fun r:ℝ=>r^l)):=by rw[powPrime];exact (powDiff _).const_mul _

theorem regular_ball_mode (l:ℕ){r:ℝ}(hr:r≠0):ballKG l (fun t=>ballX t*t^l) r=0:=by
  rw[ball_conjugacy l hr _ (powDiff l) (powPrimeDiff l r)];suffices flatRadial l (fun t=>t^l) r=0 by rw[this,mul_zero]
  unfold flatRadial;rw[powPrime,((hasDerivAt_pow (l-1) r).const_mul (l:ℝ)).deriv];cases l with
  | zero=>norm_num
  | succ n=>cases n with
    | zero=>norm_num
    | succ m=>simp [Nat.cast_add,pow_succ];ring

/-- Fefferman–Graham radial coordinate z on the hyperbolic four-ball: r(z)=(1−z/2)/(1+z/2).
Using x=(1−r²)/2 itself instead of geodesic z would miss the curvature +1. -/
def radius (z:ℝ):ℝ:=(1-z/2)/(1+z/2)
def rescaledMode (l:ℕ)(z:ℝ):ℝ:=((1+z/2)^2)⁻¹*(radius z)^l

theorem physical_mode_FG (l:ℕ){z:ℝ}(hz:1+z/2≠0):ballX (radius z)*(radius z)^l=z*rescaledMode l z:=by
  let a:=1+z/2
  have ha:1-z/2=2-a:=by dsimp[a];ring
  have X:ballX (radius z)=z*(a^2)⁻¹:=by
    change (1-((1-z/2)/a)^2)/2=z*(a^2)⁻¹
    rw[ha,div_pow];field_simp[show a≠0 from hz];dsimp[a];ring
  rw[X];unfold rescaledMode;change z*(a^2)⁻¹*radius z^l=z*((a^2)⁻¹*radius z^l);ring

theorem sphere_DtN (l:ℕ):rescaledMode l 0=1 ∧ deriv (rescaledMode l) 0= -((l:ℝ)+1):=by
  constructor
  · simp[rescaledMode,radius]
  · have N:=((hasDerivAt_const (0:ℝ) 1).sub ((hasDerivAt_id (0:ℝ)).div_const 2))
    have D:=((hasDerivAt_const (0:ℝ) 1).add ((hasDerivAt_id (0:ℝ)).div_const 2))
    have R:HasDerivAt radius (-1) 0:=by apply (N.div D (by norm_num)).congr_deriv;norm_num
    have A:=((D.pow 2).inv (by norm_num)).mul (R.pow l)
    have H:HasDerivAt (rescaledMode l) (-((l:ℝ)+1)) 0:=by apply A.congr_deriv;norm_num[radius]
    exact H.deriv

/-- Magnetic indices of the two SU(2) factors in the degree-ℓ S³ harmonic block. -/
abbrev AngularBlock (l:ℕ):=Fin (l+1)×Fin (l+1)
theorem block_multiplicity (l:ℕ):Fintype.card (AngularBlock l)=(l+1)^2:=by simp[AngularBlock,pow_two]

/-- Unit round sphere: the spectral zeta of P₁, normalized by the actual
bulk-derived eigenvalues ℓ+1. The shifted zeta is an analytic continuation,
not the assertion that the raw series converges at the physical point. -/
def sphereZeta (v:ℂ):ℂ:=riemannZeta (v-2)
theorem sphereZeta_series {v:ℂ}(hv:3<v.re):
    sphereZeta v=∑'l:ℕ,(Fintype.card (AngularBlock l):ℂ)/((l:ℂ)+1)^v:=by
  have hr:1<(v-2).re:=by simp at *;linarith
  rw[sphereZeta,zeta_eq_tsum_one_div_nat_add_one_cpow hr];apply tsum_congr;intro l
  rw[block_multiplicity];push_cast
  have hn:((l:ℂ)+1)≠0:=by exact_mod_cast (show (l+1:ℕ)≠0 by omega)
  rw[Complex.cpow_sub v 2 hn,one_div_div];norm_num

private theorem no_pole {z:ℂ}(h:0<z.re)(n:ℕ):z≠ -(n:ℂ):=by
  intro H;rw[H] at h;have h':0< -(n:ℝ):=by simpa using h
  linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The derivative at the negative even integer is derived from mathlib's
functional equation; this is the exact finite part of the S³ determinant. -/
theorem zeta_prime_neg_two:deriv riemannZeta (-2)= -riemannZeta 3/(4*(Real.pi:ℂ)^2):=by
  let p:ℂ:=Real.pi
  have p0:p≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let A:=fun z:ℂ=>2*(2*p)^(-z)*Complex.Gamma z*riemannZeta z
  have hn:(2*p)≠0:=mul_ne_zero (by norm_num) p0
  letI : NeZero (2*p):=⟨hn⟩
  have hd:DifferentiableAt ℂ A 3:=by
    exact (((((differentiableAt_const_cpow_of_neZero (2*p) (-3)).comp 3 differentiableAt_id.neg).const_mul 2).mul (Complex.differentiableAt_Gamma 3 (no_pole (by norm_num)))).mul (differentiableAt_riemannZeta (by norm_num)))
  have cr:Continuous (fun z:ℂ=>z.re):=Complex.continuous_re
  have N:∀ᶠ z:ℂ in 𝓝 3,1<z.re:=cr.continuousAt.eventually (lt_mem_nhds (show (1:ℝ)<(3:ℂ).re by norm_num))
  have eq:(fun z:ℂ=>riemannZeta (1-z))=ᶠ[𝓝 3] fun z=>A z*Complex.cos (p*z/2):=by
    filter_upwards [N] with z hz
    have h1:z≠1:=by intro h;rw[h] at hz;norm_num at hz
    rw[riemannZeta_one_sub (no_pole (by linarith)) h1];unfold A;ring
  have cd:=(((hasDerivAt_id (3:ℂ)).const_mul p).div_const 2).ccos
  have dR:HasDerivAt (fun z:ℂ=>A z*Complex.cos (p*z/2)) _ 3:=hd.hasDerivAt.mul cd
  have H:=(deriv_comp_const_sub riemannZeta 1 (3:ℂ)).symm.trans (eq.deriv_eq.trans dR.deriv)
  rw[show (1-3:ℂ)= -2 by norm_num] at H
  have hc:Complex.cos (p*3/2)=0:=by rw[show p*3/2=p/2+p by ring,Complex.cos_add];simp[p,Complex.cos_pi_div_two,Complex.cos_pi]
  have hs:Complex.sin (p*3/2)= -1:=by rw[show p*3/2=p/2+p by ring,Complex.sin_add];simp[p,Complex.sin_pi_div_two,Complex.cos_pi]
  have hg:Complex.Gamma 3=2:=by simpa using Complex.Gamma_nat_eq_factorial 2
  have hpow:(2*p)^(-(3:ℂ))=((2*p)^3)⁻¹:=by rw[Complex.cpow_neg];norm_num
  change -deriv riemannZeta (-2)=deriv A 3*Complex.cos (p*3/2)+A 3*(-Complex.sin (p*3/2)*(p*1/2)) at H
  rw[hc,hs] at H;unfold A at H;rw[hg,hpow] at H;change _= -riemannZeta 3/(4*p^2);field_simp[p0] at H ⊢;linear_combination -H

/-- UV minus IR, for one real Hubbard–Stratonovich scalar. Equivalently
this is +½ log det(P₁) since the UV covariance is P₁⁻¹. -/
def sphereFDrop:ℝ:=(-(deriv sphereZeta 0).re)/2

theorem sphereFDrop_exact:sphereFDrop=(riemannZeta 3).re/(8*Real.pi^2):=by
  have h:deriv sphereZeta 0=deriv riemannZeta (-2):=by
    change deriv (fun z:ℂ=>riemannZeta (z-2)) 0=_;rw[deriv_comp_sub_const,zero_sub]
  unfold sphereFDrop;rw[h,zeta_prime_neg_two]
  have eq:(-riemannZeta 3/(4*(Real.pi:ℂ)^2))= -(riemannZeta 3)*((4*Real.pi^2:ℝ)⁻¹:ℝ):=by push_cast;ring
  rw[eq];simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re];field_simp[Real.pi_ne_zero] <;> ring

/-- The sign uses the convergent, strictly positive ζ(3) sum, not numerical evaluation. -/
theorem sphereFDrop_positive:0<sphereFDrop:=by
  let t:=fun n:ℕ=>1/((n:ℝ)+1)^3
  have tP (n:ℕ):0<t n:=by unfold t;positivity
  have hI:Summable t:=by
    have H:=(Real.summable_one_div_nat_add_rpow 1 3).mpr (by norm_num)
    apply H.congr;intro n;simp[t,abs_of_pos (show 0<(n:ℝ)+1 by positivity)]
  have hZ:riemannZeta 3=((∑'n:ℕ,t n:ℝ):ℂ):=by
    rw[zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1<(3:ℂ).re),Complex.ofReal_tsum];apply tsum_congr;intro n;norm_num[t]
  rw[sphereFDrop_exact,hZ,Complex.ofReal_re];apply div_pos _ (by positivity)
  exact (tP 0).trans_le (hI.le_tsum 0 (fun n _=>(tP n).le))

#print axioms sphere_DtN
#print axioms sphereZeta_series
#print axioms sphereFDrop_exact
end
end AdS4CFT3.Scalar.SphereFlow
