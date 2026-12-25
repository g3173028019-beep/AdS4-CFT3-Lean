import AdS4CFT3.M2DunklFiniteCubicExchange
/-! # Arbitrary-rank nonlinear spherical cubic Ward identity
In ℏ=1 units, x is the paper's second coordinate and D the first.
The mixed insertion is the average of six genuinely ordered words.
The nonlinear residual on every symmetric polynomial is
(3/2) N [1−c(1+c)(N−1)] times the identity. This is an operator
identity, not an identification of a polynomial functional with the
physical sphere partition function. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def anomalyBase (N:ℕ)(c:ℂ):ℂ:=(N:ℂ)*(1-c*(1+c)*((N:ℂ)-1))
def mixedTwoTwo (N:ℕ)(c:ℂ):Endo N:=(1/6:ℂ) • sixTrace N c
def trueCubicAnomaly (N:ℕ)(c:ℂ):ℂ:=(3/2:ℂ)*anomalyBase N c

theorem oriented_pairs_removed (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    (∑i:Fin N,∑j:Fin N,(D c i (separation i j*P)+separation i j*(D c j P)))=
      (N:Wave N)*((N:Wave N)*(C (1-c*(N:ℂ))*P)-C (1-c*(N:ℂ))*P):=by
  simp only [single_pair_accounting c _ _ P inv,Finset.sum_add_distrib,no_oriented_gradient,
    one_color_deleted,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]

theorem full_color_anomaly (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    (∑i:Fin N,(((colorContact c i)^2) P+anti (D c i) (bracket (colorContact c i) (coordinate i)) P))=
      C (anomalyBase N c)*P:=by
  rw [Finset.sum_add_distrib]
  simp only [squared_spherical_contact c _ P inv,
    antisymmetrized_gradient c _ P inv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,oriented_pairs_removed c P inv,anomalyBase,linearSlope,
    map_sub,map_mul,map_add,map_one,C_eq_natCast];ring

theorem natural_operator_on (n:ℕ)(A:Endo N)(P:Wave N):
    (((n:Endo N)*A):Endo N) P=(n:ℂ) • A P:=by
  rw [Module.End.mul_apply,Module.End.natCast_apply,Nat.cast_smul_eq_nsmul]

theorem triple_exchange_ward (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    (2:ℂ) • bracket (traceMomentum N c 3) (tracePosition N 3) P-
      (3:ℂ) • sixTrace N c P=(3:ℂ) • (anomalyBase N c • P):=by
  have e:=congrArg (fun A:Endo N=>A P) (cubic_trace_reduction (N:=N) c)
  change ((2*bracket (traceMomentum N c 3) (tracePosition N 3)-3*sixTrace N c):Endo N) P=_ at e
  have two(A:Endo N):((2:Endo N)*A) P=(2:ℂ) • A P:=natural_operator_on 2 A P
  have three(A:Endo N):((3:Endo N)*A) P=(3:ℂ) • A P:=natural_operator_on 3 A P
  rw [LinearMap.sub_apply,two,three,three] at e
  simp only [LinearMap.sum_apply,LinearMap.add_apply,full_color_anomaly c P inv,
    ←scalar_as_constant,Nat.cast_ofNat] at e
  exact e

/-- The first nonlinear row of Gaiotto–Abajian (2.11), now on all
polynomial spherical states at once. -/
theorem actual_nonlinear_cubic_ward (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    bracket (traceMomentum N c 3) (tracePosition N 3) P-
      (9:ℂ) • mixedTwoTwo N c P=trueCubicAnomaly N c • P:=by
  calc
    _=(1/2:ℂ) • ((2:ℂ) • bracket (traceMomentum N c 3) (tracePosition N 3) P-
      (3:ℂ) • sixTrace N c P):=by
        simp only [mixedTwoTwo,LinearMap.smul_apply,smul_sub,smul_smul];module
    _=_:=by rw [triple_exchange_ward c P inv];simp only [smul_smul,trueCubicAnomaly];congr 1;ring

#print axioms full_color_anomaly
#print axioms actual_nonlinear_cubic_ward
end AdS4CFT3.M2DunklFinite
