import AdS4CFT3.TwistedAbelianFlavor
/-! # Closed coefficient formula for the fully summed unequal-fugacity index
For N=1, arbitrary k>0 and quantized genus g=2m+1>1, the complete
universal-flux Bethe sum is (-k^4)^m k^2 times the sum of those
coefficients of P(X)^m whose degrees are congruent to 2m modulo k,
where P=(X−y₁)(X−y₂)(1−y₃X)(1−y₄X). The coefficient formula includes
both center multiplicity and every inequivalent ratio; no unknown roots
remain, even at fugacities with a singular (zero weight) ratio. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
open Complex Finset Polynomial AdS4CFT3.RankOneBF
def slice (P:Polynomial ℂ)(k:ℕ)(d:ℤ):ℂ:=∑j∈range (P.natDegree+1),if (k:ℤ)∣(j:ℤ)-d then P.coeff j else 0
theorem character_sum {k:ℕ}(hk:0<k)(n:ℤ):
    (∑j∈range k,(unitRoot k^n)^j)=if (k:ℤ)∣n then (k:ℂ) else 0:=by
  letI:NeZero k:=⟨hk.ne'⟩;have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have e:=unit_filter k n;by_cases h:(k:ℤ)∣n
  · rw [if_pos h] at e ⊢;field_simp [kn] at e;exact e
  · rw [if_neg h] at e ⊢;exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero kn)
theorem projected_poly {k:ℕ}(hk:0<k)(P:Polynomial ℂ)(d:ℕ):
    (∑j∈range k,P.eval (unitRoot k^j)/(unitRoot k^j)^d)=(k:ℂ)*slice P k d:=by
  classical
  let w:=unitRoot k
  have wn:w≠0:=Complex.exp_ne_zero _
  have equ (l j:ℕ):(w^j)^l/(w^j)^d=(w^((l:ℤ)-(d:ℤ)))^j:=by
    rw [zpow_sub₀ wn,zpow_natCast,zpow_natCast,div_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm j l,Nat.mul_comm j d]
  have split (j:ℕ):P.eval (w^j)/(w^j)^d=∑l∈range (P.natDegree+1),P.coeff l*(w^((l:ℤ)-(d:ℤ)))^j:=by
    rw [Polynomial.eval_eq_sum_range,Finset.sum_div];apply sum_congr rfl;intro l _;rw [←equ];ring
  change (∑j∈range k,P.eval (w^j)/(w^j)^d)=_;simp_rw [split];rw [sum_comm]
  unfold slice;rw [Finset.mul_sum];apply sum_congr rfl;intro l _
  rw [←Finset.mul_sum,show (∑j∈range k,(w^((l:ℤ)-(d:ℤ)))^j)=_ from character_sum hk _]
  split_ifs <;>ring
theorem complete_odd_formula {k m:ℕ}(hk:0<k)(hm:0<m){Y:Four}(nz:∀a,Y a≠0):
    fullOdd k m Y=(k:ℂ)^2*(-(k:ℂ)^4)^m*slice ((flavourPoly Y)^m) k (2*m):=by
  let w:=unitRoot k
  have rn(j:ℕ):w^j≠0:=pow_ne_zero _ (Complex.exp_ne_zero _)
  have term(j:ℕ):fibre k m Y (w^j)=((k:ℂ)*(-(k:ℂ)^4)^m)*((((flavourPoly Y)^m).eval (w^j))/(w^j)^(2*m)):=by
    rw [fibre_power hk hm nz (rn j),Polynomial.eval_pow,mul_pow,div_pow,pow_mul];ring
  change (∑j∈range k,fibre k m Y (w^j))=_;simp_rw [term];rw [←Finset.mul_sum,projected_poly hk];push_cast;ring
theorem complete_physical {k m:ℕ}(hk:0<k)(hm:0<m)(p:Mass):
    fullOdd k m (fug p)=(k:ℂ)^2*(-(k:ℂ)^4)^m*slice ((flavourPoly (fug p))^m) k (2*m):=complete_odd_formula hk hm (fug_nz p)
#print axioms complete_odd_formula
#print axioms complete_physical
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
