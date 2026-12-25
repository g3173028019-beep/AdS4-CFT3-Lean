import AdS4CFT3.TwistedABJMActualTripledAntipodalBlockSimilarity
import AdS4CFT3.TwistedABJMCyclicOnShellHandle

/-! # Exact all-rank transverse determinant product on the antipodal subfamily

Both nonzero actual Fourier modes have the same genuine
determinant as the neutral block. The verified neutral
physical Jacobian is exactly 3 times the reduced base
logarithmic Jacobian. Hence the nonzero-mode product is
3^(4m) times the squared base determinant, with no
transverse invertibility premise. At actual base solutions
the ordinary original Jacobian equals its logarithmic
version, so this is the physical on-shell determinant
appearing in the original signed handle formula.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
open Finset Matrix Complex
open AdS4CFT3.Twisted.CyclicSector
variable {J:Type*}[Fintype J]

theorem actual_paired_transverse_product {ω b:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)
    (κ:ℕ)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)
    (R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3)):
    transverseProduct (d:=3) ω κ (pairedFugacity b) u v=
      ((3:ℂ)^(2*Fintype.card J)*
        (originalLogJacobian κ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v)).det)^2:=by
  classical
  let k:ℂ:=((3*κ:ℕ):ℂ)
  have E:=paired_transverse_det_equal hω hb k u v nu nv R
  have C:block ω k (pairedFugacity b) u v 0=
      (3:ℂ) • originalLogJacobian κ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v):=
    true_constant_sector hω (by decide) κ _ u v (paired_fugacity_nonzero hb) R
  change (∏s∈univ.erase (0:Fin 3),(block ω k (pairedFugacity b) u v s).det)=_
  have S:univ.erase (0:Fin 3)={1,2}:=by decide
  rw [S,Finset.prod_insert (by decide: (1:Fin 3)∉({2}:Finset (Fin 3))),Finset.prod_singleton,E.1,E.2,C,
    Matrix.det_smul,Fintype.card_sum,←two_mul,pow_two]

theorem actual_paired_on_shell_transverse_product {ω b τ:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)
    (κ:ℕ)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)
    (R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3))
    (S:solutions κ τ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v)):
    transverseProduct (d:=3) ω κ (pairedFugacity b) u v=
      (3:ℂ)^(4*Fintype.card J)*
        (originalJacobian κ τ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v)).det^2:=by
  rw [actual_paired_transverse_product hω hb κ u v nu nv R,original_on_solutions S,mul_pow,←pow_mul]
  congr 2 <;>omega

theorem actual_paired_all_transverse_active {ω b τ:ℂ}(hω:IsPrimitiveRoot ω 3)(hb:b≠0)
    (κ:ℕ)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0)
    (R:∀i j,regular (powered 3 (pairedFugacity b)) ((v j/u i)^3))
    (S:solutions κ τ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v))
    (D:(originalJacobian κ τ (powered 3 (pairedFugacity b)) (quotientPoint 3 u) (quotientPoint 3 v)).det≠0):
    transverseProduct (d:=3) ω κ (pairedFugacity b) u v≠0:=by
  rw [actual_paired_on_shell_transverse_product hω hb κ u v nu nv R S]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)

end AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
#print axioms AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.actual_paired_on_shell_transverse_product
