import AdS4CFT3.TwistedABJMMonicCoefficientChart
import AdS4CFT3.TwistedABJMSymmetricCharacteristicRows
/-! # Symmetric finite-dimensional quotient row map
A point has exactly N nonleading coefficients at each node.
Apply the actual two symmetric characteristic row polynomials,
take their monic remainders, and read out those same 2N
coefficients. This global polynomial-coordinate chart never
divides by a Weyl root difference. Evaluating its remainder
coefficients at a root recovers the complete cleared physical
row, including the upper node's common nonzero flavor factor. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
abbrev CoeffIndex(N:ℕ):=Fin N⊕Fin N
abbrev CoeffPoint(N:ℕ):=CoeffIndex N→ℂ

def lowerTuple {N:ℕ}{R:Type*}(z:CoeffIndex N→R):Fin N→R:=fun i=>z (.inl i)
def upperTuple {N:ℕ}{R:Type*}(z:CoeffIndex N→R):Fin N→R:=fun j=>z (.inr j)
def joinTuples {N:ℕ}{R:Type*}(x y:Fin N→R):CoeffIndex N→R:=Sum.elim x y

def coefficientMap {N:ℕ}(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (lowerCoefficients (characteristic (lowerTuple z)))
    (lowerCoefficients (characteristic (upperTuple z)))

def symmetricLowerR {R:Type*}[CommRing R](k:ℕ)(Y Yi:Fin 4→R)(Q:R[X]):R[X]:=
  X^k*Q.comp (C (Yi 2)*X)*Q.comp (C (Yi 3)*X)-
    Q.comp (C (Y 0)*X)*Q.comp (C (Y 1)*X)
def symmetricUpperR {R:Type*}[CommRing R](k:ℕ)(τ:R)(Y Yi:Fin 4→R)(P:R[X]):R[X]:=
  C τ*X^k*P.comp (C (Y 2)*X)*P.comp (C (Y 3)*X)-
    P.comp (C (Yi 0)*X)*P.comp (C (Yi 1)*X)

def quotientLowerR {N:ℕ}{R:Type*}[CommRing R](k:ℕ)(Y Yi:Fin 4→R)(z:CoeffIndex N→R):R[X]:=
  symmetricLowerR k Y Yi (monicCoefficientPoly (upperTuple z)) %ₘ monicCoefficientPoly (lowerTuple z)
def quotientUpperR {N:ℕ}{R:Type*}[CommRing R](k:ℕ)(τ:R)(Y Yi:Fin 4→R)(z:CoeffIndex N→R):R[X]:=
  symmetricUpperR k τ Y Yi (monicCoefficientPoly (lowerTuple z)) %ₘ monicCoefficientPoly (upperTuple z)

def quotientRows {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (lowerCoefficients (quotientLowerR k Y (fun a=>(Y a)⁻¹) z))
    (lowerCoefficients (quotientUpperR k τ Y (fun a=>(Y a)⁻¹) z))

theorem symmetricLowerR_map {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(k:ℕ)(Y Yi:Fin 4→R)(Q:R[X]):
    (symmetricLowerR k Y Yi Q).map f=symmetricLowerR k (f∘Y) (f∘Yi) (Q.map f):=by
  simp [symmetricLowerR,Polynomial.map_comp]

theorem symmetricUpperR_map {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(k:ℕ)(τ:R)(Y Yi:Fin 4→R)(P:R[X]):
    (symmetricUpperR k τ Y Yi P).map f=symmetricUpperR k (f τ) (f∘Y) (f∘Yi) (P.map f):=by
  simp [symmetricUpperR,Polynomial.map_comp]

theorem quotientLowerR_map {N:ℕ}{R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(k:ℕ)(Y Yi:Fin 4→R)(z:CoeffIndex N→R):
    (quotientLowerR k Y Yi z).map f=quotientLowerR k (f∘Y) (f∘Yi) (f∘z):=by
  rw [quotientLowerR,Polynomial.map_modByMonic f (monicCoefficientPoly_monic _),symmetricLowerR_map,
    monicCoefficientPoly_map,monicCoefficientPoly_map]
  rfl

theorem quotientUpperR_map {N:ℕ}{R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(k:ℕ)(τ:R)(Y Yi:Fin 4→R)(z:CoeffIndex N→R):
    (quotientUpperR k τ Y Yi z).map f=quotientUpperR k (f τ) (f∘Y) (f∘Yi) (f∘z):=by
  rw [quotientUpperR,Polynomial.map_modByMonic f (monicCoefficientPoly_monic _),symmetricUpperR_map,
    monicCoefficientPoly_map,monicCoefficientPoly_map]
  rfl

theorem coefficientMap_lower_characteristic {N:ℕ}(z:CoeffPoint N):
    monicCoefficientPoly (lowerTuple (coefficientMap z))=characteristic (lowerTuple z):=
  actual_characteristic_coefficient_chart _
theorem coefficientMap_upper_characteristic {N:ℕ}(z:CoeffPoint N):
    monicCoefficientPoly (upperTuple (coefficientMap z))=characteristic (upperTuple z):=
  actual_characteristic_coefficient_chart _

theorem quotientLower_coefficientMap {N:ℕ}(k:ℕ)(Y:Flavors)(z:CoeffPoint N):
    quotientLowerR k Y (fun a=>(Y a)⁻¹) (coefficientMap z)=
      symmetricLower k N Y (characteristic (upperTuple z)) %ₘ characteristic (lowerTuple z):=by
  unfold quotientLowerR
  rw [coefficientMap_upper_characteristic,coefficientMap_lower_characteristic]
  rfl

theorem quotientUpper_coefficientMap {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):
    quotientUpperR k τ Y (fun a=>(Y a)⁻¹) (coefficientMap z)=
      symmetricUpper k N τ Y (characteristic (lowerTuple z)) %ₘ characteristic (upperTuple z):=by
  unfold quotientUpperR
  rw [coefficientMap_lower_characteristic,coefficientMap_upper_characteristic]
  rfl

theorem characteristic_at_root {N:ℕ}(x:Fin N→ℂ)(i:Fin N):
    (characteristic x).eval (x i)=0:=by
  rw [characteristic_eval]
  exact prod_eq_zero (f:=fun j=>x i-x j) (mem_univ _) (sub_self _)

theorem remainder_eval_at_own_root {N:ℕ}(p:ℂ[X])(x:Fin N→ℂ)(i:Fin N):
    (p%ₘ characteristic x).eval (x i)=p.eval (x i):=by
  have E:=congrArg (fun q:ℂ[X]=>q.eval (x i)) (modByMonic_add_div p (characteristic x))
  simpa [eval_add,eval_mul,characteristic_at_root] using E

theorem actual_lower_evaluation_of_quotient {N:ℕ}(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(i:Fin N):
    (lowerRowPolynomial k Y (upperTuple z)).eval (lowerTuple z i)=
      ∑m:Fin N,(lowerTuple z i)^m.val*(quotientRows k τ Y (coefficientMap z)) (.inl m):=by
  have E:=modByMonic_coefficient_reconstruction
    (symmetricLowerR k Y (fun a=>(Y a)⁻¹) (monicCoefficientPoly (upperTuple (coefficientMap z))))
    (lowerTuple (coefficientMap z))
  change coefficientPoly (lowerTuple (quotientRows k τ Y (coefficientMap z)))=
    quotientLowerR k Y (fun a=>(Y a)⁻¹) (coefficientMap z) at E
  rw [quotientLower_coefficientMap] at E
  have R:=congrArg (fun p:ℂ[X]=>p.eval (lowerTuple z i)) E
  rw [remainder_eval_at_own_root,coefficientPoly_eval] at R
  rw [genuine_lower_characteristic_row k ny B]
  simpa only [lowerTuple,Fintype.card_fin] using R.symm

theorem actual_upper_evaluation_of_quotient {N:ℕ}(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)
    (z:CoeffPoint N)(j:Fin N):
    (upperRowPolynomial k τ Y (lowerTuple z)).eval (upperTuple z j)=
      (Y 0*Y 1)^N*∑m:Fin N,(upperTuple z j)^m.val*(quotientRows k τ Y (coefficientMap z)) (.inr m):=by
  have E:=modByMonic_coefficient_reconstruction
    (symmetricUpperR k τ Y (fun a=>(Y a)⁻¹) (monicCoefficientPoly (lowerTuple (coefficientMap z))))
    (upperTuple (coefficientMap z))
  change coefficientPoly (upperTuple (quotientRows k τ Y (coefficientMap z)))=
    quotientUpperR k τ Y (fun a=>(Y a)⁻¹) (coefficientMap z) at E
  rw [quotientUpper_coefficientMap] at E
  have R:=congrArg (fun p:ℂ[X]=>p.eval (upperTuple z j)) E
  rw [remainder_eval_at_own_root,coefficientPoly_eval] at R
  rw [genuine_upper_characteristic_row k τ ny,eval_mul,eval_C,Fintype.card_fin]
  simpa only [upperTuple] using congrArg (fun c:ℂ=>(Y 0*Y 1)^N*c) R.symm

theorem true_vacuum_zero_quotient_rows {N k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(x:Function.Injective (lowerTuple z))(y:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    quotientRows k τ Y (coefficientMap z)=0:=by
  obtain ⟨L,U⟩:=actual_symmetric_divisibility ny B x y R S
  have A:= (modByMonic_eq_zero_iff_dvd (characteristic_monic (lowerTuple z))).mpr L
  have C:= (modByMonic_eq_zero_iff_dvd (characteristic_monic (upperTuple z))).mpr U
  rw [Fintype.card_fin] at A C
  funext u
  rcases u with i|j
  · change (quotientLowerR k Y (fun a=>(Y a)⁻¹) (coefficientMap z)).coeff i=0
    rw [quotientLower_coefficientMap,A,coeff_zero]
  · change (quotientUpperR k τ Y (fun a=>(Y a)⁻¹) (coefficientMap z)).coeff j=0
    rw [quotientUpper_coefficientMap,C,coeff_zero]

#print axioms true_vacuum_zero_quotient_rows
#print axioms actual_lower_evaluation_of_quotient
#print axioms actual_upper_evaluation_of_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
