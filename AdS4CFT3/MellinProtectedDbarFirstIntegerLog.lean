import AdS4CFT3.MellinProtectedDbarRadialCompression
/-!
# Identify the actual ordinary logarithmic threshold on every even KK shell

For p=2a with a≥1 the first doubled pole is x=a+2. Its log is
not a premature double at x=a or x=a+1: both lower would-be
divergences canceled in the original finite-radius bulk source.
We keep separate the coefficient of the radial Laurent series,
its sign in U^x, and the angular OPE descendants.
-/
namespace AdS4CFT3.MellinProtectedDbarFirstIntegerLog
open Complex Filter
open scoped Topology
open MellinProtectedDbarRadialCompression (radial reduced H germ pole)
noncomputable section

def ord (a j:ℕ):ℕ:=a+2+j
def doubleCoeff (a j:ℕ):ℂ:=
  4*((-1:ℂ)^(a+1+j)/(a+1+j).factorial)*((-1:ℂ)^j/j.factorial)*H (2*a) (ord a j)

theorem full (a j:ℕ):Tendsto (fun z:ℂ=>z^2*radial (2*a) ((ord a j:ℂ)-z))
    (𝓝[≠] 0) (𝓝 (doubleCoeff a j)):=by
  have C:ContinuousAt (fun z:ℂ=>H (2*a) ((ord a j:ℂ)-z)) 0:=by unfold H;fun_prop
  have E:=(((tendsto_const_nhds (x:=(4:ℂ))).mul (pole (a+1+j))).mul (pole j)).mul
    (C.continuousWithinAt (s:={0}ᶜ)).tendsto
  simp only [sub_zero] at E
  apply E.congr'
  filter_upwards [germ (2*a) (ord a j)] with z eqn
  rw [eqn,reduced,
    show (1:ℂ)-((ord a j:ℂ)-z)=z-(a+1+j:ℕ) by unfold ord;push_cast;ring,
    show (2*(a:ℂ))/2+2-((ord a j:ℂ)-z)=z-j by unfold ord;push_cast;ring]
  ring

def first (a:ℕ):ℝ:=4*(-1:ℝ)^(a+1)*(a+2)*(a+3)*(2*(a:ℝ)-1)*(2*a+1)/(a+1).factorial

theorem first_value (a:ℕ):doubleCoeff a 0=(first a:ℂ):=by
  unfold doubleCoeff ord first
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_ofNat,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [MellinProtectedDbarRadialCompression.resonance_shape]
  push_cast;ring

theorem first_ne {a:ℕ} (ha:0<a):first a≠0:=by
  have P:(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
  have K:2*(a:ℝ)-1≠0:=by linarith
  unfold first
  exact div_ne_zero (by repeat' apply mul_ne_zero <;> first | assumption | positivity | norm_num) (by positivity)

theorem below (a j:ℕ) (hj:j≤a):
    Tendsto (fun z:ℂ=>z^2*radial (2*a) ((j+1:ℕ)-z)) (𝓝[≠] 0) (𝓝 0):=by
  have E:=MellinProtectedDbarRadialCompression.integer_branch (p:=2*a) j
    (by have : (j:ℝ)≤(a:ℝ):=by exact_mod_cast hj; linarith)
  have Z:Tendsto (fun z:ℂ=>z) (𝓝[≠] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zero_mul,pow_two,mul_assoc] using Z.mul E

/-- The factor exp(−z log U) in U^{n−z} flips the logarithmic
coefficient of the doubled pole, independently of a sign convention
for the original unpolarized Mellin polynomial. -/
theorem U_exponential (U:ℝ):
    Tendsto (fun z:ℂ=>(Complex.exp (z*(-Real.log U:ℝ))-1)/z) (𝓝[≠] 0)
      (𝓝 (-(Real.log U:ℂ))):=by
  let c:ℂ:= -(Real.log U:ℂ)
  have D:=((Complex.hasDerivAt_exp (0*c)).comp 0 ((hasDerivAt_id (0:ℂ)).mul_const c))
  have S:=D.tendsto_slope_zero
  simpa [slope_def,c,div_eq_mul_inv,smul_eq_mul,mul_comm] using S

theorem logarithmic_first (a:ℕ) (U:ℝ):
    Tendsto (fun z:ℂ=>z*(Complex.exp (z*(-Real.log U:ℝ))-1)*radial (2*a) ((ord a 0:ℂ)-z))
      (𝓝[≠] 0) (𝓝 (-(Real.log U:ℂ)*(first a:ℂ))):=by
  rw [←first_value]
  apply ((U_exponential U).mul (full a 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with z nz
  field_simp [show z≠0 from nz] <;> ring
#print axioms below
#print axioms logarithmic_first
end
end AdS4CFT3.MellinProtectedDbarFirstIntegerLog
