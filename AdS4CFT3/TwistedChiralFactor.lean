import AdS4CFT3.TwistedCircleProduct
/-! From the finite, genuine charged mode superdeterminant, with
paired ultraviolet cutoffs, to the holomorphic N=2 chiral one-loop
factor in the A-twisted S²×S¹ localized integrand. The chosen Ramond
normalization fixes its parity-anomaly sign under large gauge rotations. -/
noncomputable section
namespace AdS4CFT3.TwistedChiralFactor
open Complex Filter TwistedMonopoleHessian TwistedCircleProduct
open scoped Topology BigOperators
def raw (S:Finset ℕ) (p:ℤ) (R β:ℝ) (u:ℂ) (k:ℤ):ℂ:=
  fermCut S p R (eigen β u k)/bosCut S p R (eigen β u k)
def normalizedPair (S:Finset ℕ) (p:ℤ) (R β:ℝ) (u:ℂ) (n:ℕ):ℂ:=
  let j:ℤ:=(n:ℤ)+1
  raw S p R β u j*raw S p R β u (-j)/(raw S p R β 0 j*raw S p R β 0 (-j))
def finite (S:Finset ℕ) (p:ℤ) (R β:ℝ) (u:ℂ) (N:ℕ):ℂ:=
  (-(β:ℂ))^(-p)*raw S p R β u 0*∏n∈Finset.range N,normalizedPair S p R β u n
theorem raw_eq (S:Finset ℕ) (p:ℤ) (R β:ℝ) (u:ℂ) (k:ℤ) (hn:eigen β u k≠0):
    raw S p R β u k=(eigen β u k)^(-p):=cutoff_ratio S p R hn
theorem pair_eq (S:Finset ℕ) (p:ℤ) (R:ℝ) {β:ℝ} (hb:0<β) {u:ℂ} (hu:regular u) (n:ℕ):
    normalizedPair S p R β u n=(pair β u n)^(-p):=by
  have j:(n:ℤ)+1≠0:=by omega
  unfold normalizedPair pair;dsimp only
  rw [raw_eq _ _ _ _ _ _ (eigen_ne hb hu _),raw_eq _ _ _ _ _ _ (eigen_ne hb hu _),
      raw_eq _ _ _ _ _ _ (ref_ne hb j),raw_eq _ _ _ _ _ _ (ref_ne hb (neg_ne_zero.mpr j))]
  simp only [div_zpow,mul_zpow]
theorem finite_eq (S:Finset ℕ) (p:ℤ) (R:ℝ) {β:ℝ} (hb:0<β) {u:ℂ} (hu:regular u) (N:ℕ):
    finite S p R β u N=(cut β u N)^(-p):=by
  unfold finite cut;rw [raw_eq _ _ _ _ _ _ (eigen_ne hb hu 0)];simp_rw [pair_eq S p R hb hu]
  rw [Finset.prod_zpow];simp only [mul_zpow]

def weight (u:ℂ):ℂ:=half u/(1-fugacity u)
def exponent (magnetic Rcharge:ℤ):ℤ:=magnetic-Rcharge+1
def factor (magnetic Rcharge:ℤ) (u:ℂ):ℂ:=(weight u)^(exponent magnetic Rcharge)
theorem inverse_denom (u:ℂ):weight u=(denom u)⁻¹:=by rw [weight,holonomy,inv_div]
theorem determinant (magnetic Rcharge:ℤ) (S:ℕ→Finset ℕ) (R:ℝ) {β:ℝ} (hb:0<β) {u:ℂ} (hu:regular u):
    Tendsto (fun N=>finite (S N) (exponent magnetic Rcharge) R β u N) atTop (𝓝 (factor magnetic Rcharge u)):=by
  let p:=exponent magnetic Rcharge
  have h:=(convergence hb u).zpow₀ (-p) (Or.inl (denominator_ne hu))
  simpa only [finite_eq _ _ _ hb hu,factor,inverse_denom,inv_zpow,zpow_neg,p] using h
theorem off_poles {u:ℂ} (h:regular u):weight u≠0:=by rw [inverse_denom];exact inv_ne_zero (denominator_ne h)
theorem denominator_shift (u:ℂ) (m:ℤ):denom (u+2*(Real.pi:ℂ)*m)=(-1:ℂ)^m*denom u:=by
  have co:Complex.cos ((m:ℂ)*Real.pi)=(-1:ℂ)^m:=by
    simpa only [Complex.ofReal_cos,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_zpow,Complex.ofReal_neg,Complex.ofReal_one] using congrArg ((↑):ℝ→ℂ) (Real.cos_int_mul_pi m)
  rw [denom,denom,show (u+2*(Real.pi:ℂ)*m)/2=u/2+(m:ℂ)*Real.pi by ring,Complex.sin_add,Complex.sin_int_mul_pi,co];ring
theorem weight_shift (u:ℂ) (m:ℤ):weight (u+2*(Real.pi:ℂ)*m)=(-1:ℂ)^m*weight u:=by
  rw [inverse_denom,inverse_denom,denominator_shift,mul_inv,←inv_zpow];simp
theorem factor_shift (magnetic Rcharge:ℤ) (u:ℂ) (m:ℤ):
    factor magnetic Rcharge (u+2*(Real.pi:ℂ)*m)=(-1:ℂ)^(m*exponent magnetic Rcharge)*factor magnetic Rcharge u:=by
  unfold factor;rw [weight_shift,mul_zpow,zpow_mul]

end AdS4CFT3.TwistedChiralFactor
#print axioms AdS4CFT3.TwistedChiralFactor.determinant
#print axioms AdS4CFT3.TwistedChiralFactor.factor_shift
