import AdS4CFT3.MellinOddRRAllOddWeight
/-!
# Three exact rational telescopers for every RR radial twist

For the true physical weight w(r,k), moments 1,k,k(k−1)
all converge because w~1/(pi k^4). Their exact quartic
telescopers share a rational denominator in 2r±1,2r+3;
the first r=0 term is signed, and higher twists positive.
No hypergeometric sum or extrapolated finite moment is assumed.
-/
namespace AdS4CFT3.MellinOddRRAllOddMomentCoefficients
open MellinOddRRAllOddWeight (weight)
noncomputable section

def D₀ (r:ℚ):ℚ:=(2*r-1)*(2*r+1)*(2*r+3)
def D₁ (r:ℚ):ℚ:=(2*r+1)*(2*r+3)
def D₂ (r:ℚ):ℚ:=2*r+3

theorem half_nonzero (r:ℕ):2*(r:ℚ)-1≠0:=by
  cases r with
  | zero=>norm_num
  | succ r=>push_cast;linarith [Nat.cast_nonneg (α:=ℚ) r]

theorem d0 (r:ℕ):D₀ r≠0:=by unfold D₀;exact mul_ne_zero (mul_ne_zero (half_nonzero r) (by positivity)) (by positivity)
theorem d1 (r:ℕ):D₁ r≠0:=by unfold D₁;positivity
theorem d2 (r:ℕ):D₂ r≠0:=by unfold D₂;positivity

def g0 (r k:ℚ):ℚ:=(-4)/(105*D₀ r)*
  ((r+3)*(140*r^2+168*r+1)*k+(252*r^2+576*r+217)*k^2+
     24*(6*r+7)*k^3+32*k^4)

def g1 (r k:ℚ):ℚ:=4/(35*D₁ r)*
  ((r+3)*(14*r+13)*k-(14*r^2+37*r+14)*k^2-3*(6*r+7)*k^3-4*k^4)

def g2 (r k:ℚ):ℚ:=(-4)/(7*D₂ r)*
  (2*(r+3)*k-(3*r+7)*k^2+r*k^3+k^4)

theorem telescoper0 (r k:ℕ):g0 r k*weight r k-g0 r (k+1:ℕ)*weight r (k+1)=weight r k:=by
  rw [MellinOddRRAllOddWeight.radial_step]
  unfold g0 D₀
  push_cast
  field_simp [half_nonzero r,show (2:ℚ)*r+1≠0 by positivity,show (2:ℚ)*r+3≠0 by positivity] <;> ring

theorem telescoper1 (r k:ℕ):g1 r k*weight r k-g1 r (k+1:ℕ)*weight r (k+1)=k*weight r k:=by
  rw [MellinOddRRAllOddWeight.radial_step]
  unfold g1 D₁
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem telescoper2 (r k:ℕ):g2 r k*weight r k-g2 r (k+1:ℕ)*weight r (k+1)=
    k*((k:ℚ)-1)*weight r k:=by
  rw [MellinOddRRAllOddWeight.radial_step]
  unfold g2 D₂
  push_cast
  field_simp (disch:=positivity) <;> ring

#print axioms telescoper0
#print axioms telescoper1
#print axioms telescoper2
end
end AdS4CFT3.MellinOddRRAllOddMomentCoefficients
