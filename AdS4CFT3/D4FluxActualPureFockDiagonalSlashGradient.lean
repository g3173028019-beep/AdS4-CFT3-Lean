import AdS4CFT3.D4FluxActualPureFockDiracSelection
import AdS4CFT3.D4FluxRaritaHopfPolynomialSlash

/-! # Actual diagonal spin readout of the complex normal Dirac gradient

For a single actual Weyl ket the diagonal component of normal slash
of the Dirac gradient can only return through the dual null Clifford
direction in the same complex plane. Its two Clifford coefficients
multiply to four in each active direction; the inverse null metric
factor divides by two. Thus the true same-ket component is precisely
2 times the weighted Euler derivatives over the four active axes.
On any literal exponent monomial its diagonal coefficient is
2 times the total active occupation. This is the independent mixed
overlap input for the complex Haar Fischer norm splitting.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureFockDiagonalSlashGradient
open D4FluxActualPureFockDiracSelection (ketField enabled read_enabled_derivative)
open D4FluxRaritaHopfNullClifford (active coefficient dual)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaHopfPolynomialDirac (nullD liftSubst lift_apply D_intertwiner)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaHopfPolynomialCoordinates (substitute)
open D4FluxRaritaActualPolynomialOps (P actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxEightCliffordChiralRealization (Ket flip)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem dual_flip : ∀(i:Axis)(s:Ket),flip (dual i) s=flip i s:=by decide
theorem dual_coeff_zero : ∀(b:Bool)(s:Ket)(i:Axis),
    enabled b s i=false→coefficient b (dual i) s=0:=by decide
theorem coefficient_pair : ∀(b:Bool)(s:Ket)(i:Axis),
    coefficient b (dual i) s*coefficient (!b) i (flip i s)=
      if enabled b s i=true then 4 else 0:=by decide

theorem exact_null_diagonal (b:Bool) (s:Ket) (f:P):
    nullSlash (nullD (ketField b s f)) b s=
      ∑i:Axis,if enabled b s i=true then (2:ℂ) • (X i*pderiv i f) else 0:=by
  unfold nullSlash
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:enabled b s i=true
  · rw [if_pos H,dual_flip,read_enabled_derivative b s f i H]
    have Q:((coefficient b (dual i) s:ℂ)/2)*(coefficient (!b) i (flip i s):ℂ)=2:=by
      rw [div_mul_eq_mul_div,←Int.cast_mul,coefficient_pair,if_pos H]
      norm_num
    calc
      _=C (((coefficient b (dual i) s:ℂ)/2)*(coefficient (!b) i (flip i s):ℂ))*
          (X i*pderiv i f):=by rw [map_mul];ring
      _=_:=by rw [Q,smul_eq_C_mul]
  · have Z:=dual_coeff_zero b s i (Bool.eq_false_iff.mpr H)
    simp [H,Z]

def activeDegree (b:Bool) (s:Ket) (e:Axis→₀ℕ):ℕ:=∑i:Axis,if enabled b s i=true then e i else 0

theorem active_le_degree (b:Bool) (s:Ket) (e:Axis→₀ℕ):activeDegree b s e≤e.degree:=by
  rw [Finsupp.degree_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;>omega

theorem exact_null_monomial_diagonal (b:Bool) (s:Ket) (e:Axis→₀ℕ):
    nullSlash (nullD (ketField b s (monomial e 1))) b s=
      (2*(activeDegree b s e:ℂ)) • (monomial e 1:P):=by
  rw [exact_null_diagonal]
  calc
    _=∑i:Axis,(2*((if enabled b s i=true then e i else 0:ℕ):ℂ)) • (monomial e 1:P):=by
      apply Finset.sum_congr rfl
      intro i _
      by_cases H:enabled b s i=true
      · rw [if_pos H,if_pos H,X_mul_pderiv_monomial,←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      · simp [H]
    _=_:=by
      rw [←Finset.sum_smul,←Finset.mul_sum,←Nat.cast_sum,activeDegree]

theorem exact_actual_monomial_diagonal (b:Bool) (s:Ket) (e:Axis→₀ℕ):
    slash actual (D actual (liftSubst (ketField b s (monomial e 1)))) b s=
      (2*(activeDegree b s e:ℂ)) • substitute (monomial e 1):=by
  rw [D_intertwiner,slash_intertwiner,lift_apply,exact_null_monomial_diagonal,map_smul]

end D4FluxActualPureFockDiagonalSlashGradient
#print axioms AdS4CFT3.D4FluxActualPureFockDiagonalSlashGradient.exact_actual_monomial_diagonal
