import AdS4CFT3.TwistedABJMFiniteCollisionRows
import Mathlib.Algebra.Polynomial.RingDivision
/-! # Characteristic polynomials for the full quotient Bethe equations
The lower and upper cleared rows are evaluations of one polynomial
each, whose coefficients depend symmetrically on the opposite node.
At genuine Weyl-distinct solutions each entire node characteristic
divides its row polynomial. Thus the physical quotient equations are
two monic polynomial remainders, rather than singular equations in
ordered roots. This is the algebraic foundation for passing to
same-node multiple-root boundaries without losing multiplicities. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {J:Type*}[Fintype J]
variable {R S:Type*}[CommRing R][CommRing S]

def characteristic(x:J→R):R[X]:=∏i:J,(X-C (x i))
def lowerRowPolynomial (k:ℕ)(Y:Fin 4→R)(y:J→R):R[X]:=
  X^k*C ((Y 0*Y 1)^(Fintype.card J))*
    (∏j:J,(X-C (Y 2*y j))*(X-C (Y 3*y j)))-
    (∏j:J,(C (Y 0)*X-C (y j))*(C (Y 1)*X-C (y j)))
def upperRowPolynomial (k:ℕ)(τ:R)(Y:Fin 4→R)(x:J→R):R[X]:=
  C τ*(X^k*C ((Y 0*Y 1)^(Fintype.card J)))*
    (∏i:J,(C (x i)-C (Y 2)*X)*(C (x i)-C (Y 3)*X))-
    (∏i:J,(C (Y 0*x i)-X)*(C (Y 1*x i)-X))

theorem characteristic_monic(x:J→R):(characteristic x).Monic:=
  monic_prod_of_monic univ (fun i:J=>X-C (x i)) (fun i _=>monic_X_sub_C (x i))

def lowerRemainder(k:ℕ)(Y:Fin 4→R)(x y:J→R):R[X]:=
  lowerRowPolynomial k Y y %ₘ characteristic x
def upperRemainder(k:ℕ)(τ:R)(Y:Fin 4→R)(x y:J→R):R[X]:=
  upperRowPolynomial k τ Y x %ₘ characteristic y

theorem characteristic_map (f:R→+*S)(x:J→R):
    (characteristic x).map f=characteristic (f∘x):=by
  simp [characteristic,Polynomial.map_prod]

theorem lowerRowPolynomial_map (f:R→+*S)(k:ℕ)(Y:Fin 4→R)(y:J→R):
    (lowerRowPolynomial k Y y).map f=lowerRowPolynomial k (f∘Y) (f∘y):=by
  simp [lowerRowPolynomial,Polynomial.map_prod]

theorem upperRowPolynomial_map (f:R→+*S)(k:ℕ)(τ:R)(Y:Fin 4→R)(x:J→R):
    (upperRowPolynomial k τ Y x).map f=upperRowPolynomial k (f τ) (f∘Y) (f∘x):=by
  simp [upperRowPolynomial,Polynomial.map_prod]

theorem lowerRemainder_map (f:R→+*S)(k:ℕ)(Y:Fin 4→R)(x y:J→R):
    (lowerRemainder k Y x y).map f=lowerRemainder k (f∘Y) (f∘x) (f∘y):=by
  rw [lowerRemainder,Polynomial.map_modByMonic f (characteristic_monic x),lowerRowPolynomial_map,
    characteristic_map,lowerRemainder]

theorem upperRemainder_map (f:R→+*S)(k:ℕ)(τ:R)(Y:Fin 4→R)(x y:J→R):
    (upperRemainder k τ Y x y).map f=upperRemainder k (f τ) (f∘Y) (f∘x) (f∘y):=by
  rw [upperRemainder,Polynomial.map_modByMonic f (characteristic_monic y),upperRowPolynomial_map,
    characteristic_map,upperRemainder]

theorem actual_lower_polynomial_eval(k:ℕ)(Y:Flavors)(y:J→ℂ)(z:ℂ):
    (lowerRowPolynomial k Y y).eval z=
      z^k*(Y 0*Y 1)^(Fintype.card J)*(∏j:J,edgeNum Y z (y j))-
      ∏j:J,edgeDen Y z (y j):=by
  simp [lowerRowPolynomial,edgeNum,edgeDen,Polynomial.eval_prod]

theorem actual_upper_polynomial_eval(k:ℕ)(τ:ℂ)(Y:Flavors)(x:J→ℂ)(z:ℂ):
    (upperRowPolynomial k τ Y x).eval z=
      τ*(z^k*(Y 0*Y 1)^(Fintype.card J))*(∏i:J,edgeNum Y (x i) z)-
      ∏i:J,edgeDen Y (x i) z:=by
  simp [upperRowPolynomial,edgeNum,edgeDen,Polynomial.eval_prod]

theorem injective_characteristic_divides {x:J→ℂ}(nx:Function.Injective x){p:ℂ[X]}
    (H:∀i,p.eval (x i)=0):characteristic x∣p:=by
  unfold characteristic
  refine Fintype.prod_dvd_of_coprime (s:=fun i:J=>X-C (x i)) ?_ ?_
  · intro i j h
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (fun E=>h (nx E))).isUnit
  · intro i
    exact dvd_iff_isRoot.mpr (H i)

theorem true_original_vacuum_remainders {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}
    (nx:Function.Injective x)(ny:Function.Injective y)
    (R:configurationRegular Y x y)(H:solutions k τ Y x y):
    lowerRemainder k Y x y=0∧upperRemainder k τ Y x y=0:=by
  constructor
  · apply (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic x)).mpr
    exact injective_characteristic_divides nx (fun i=>by rw [actual_lower_polynomial_eval,cleared_lower_row R H i,sub_self])
  · apply (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic y)).mpr
    exact injective_characteristic_divides ny (fun j=>by rw [actual_upper_polynomial_eval,cleared_upper_row R H j,sub_self])

theorem zero_remainders_and_regular_imply_original {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:J→ℂ}
    (R:configurationRegular Y x y)(E:lowerRemainder k Y x y=0∧upperRemainder k τ Y x y=0):
    solutions k τ Y x y:=by
  have dividesL:characteristic x∣lowerRowPolynomial k Y y:=
    (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic x)).mp E.1
  have dividesU:characteristic y∣upperRowPolynomial k τ Y x:=
    (Polynomial.modByMonic_eq_zero_iff_dvd (characteristic_monic y)).mp E.2
  have root(z:J→ℂ)(i:J):(characteristic z).eval (z i)=0:=by
    simp only [characteristic,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (f:=fun j=>z i-z j) (mem_univ i) (sub_self _)
  constructor
  · intro i
    obtain ⟨p,P⟩:=dividesL
    have C:(lowerRowPolynomial k Y y).eval (x i)=0:=by rw [P,eval_mul,root,zero_mul]
    rw [actual_lower_polynomial_eval,sub_eq_zero] at C
    unfold lowRow
    simp_rw [←homogeneousLink_is_actual _ (R.1 i),homogeneousLink]
    rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc]
    apply (div_eq_iff (prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2))).mpr
    simpa only [mul_assoc,one_mul] using C
  · intro j
    obtain ⟨p,P⟩:=dividesU
    have C:(upperRowPolynomial k τ Y x).eval (y j)=0:=by rw [P,eval_mul,root,zero_mul]
    rw [actual_upper_polynomial_eval,sub_eq_zero] at C
    unfold highRow
    have link(i:J):matter Y (y j/x i)=homogeneousLink Y (x i) (y j):=(homogeneousLink_is_actual _ (R.1 i)).symm
    simp_rw [link,homogeneousLink]
    rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
    apply (div_eq_iff (prod_ne_zero_iff.mpr (fun i _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2))).mpr
    simpa only [mul_assoc,one_mul] using C

#print axioms true_original_vacuum_remainders
#print axioms zero_remainders_and_regular_imply_original
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
