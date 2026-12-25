import AdS4CFT3.TwistedABJMActualSameFlavorReciprocalEdge
import AdS4CFT3.TwistedABJMActualFlavorHolonomyReflectionRows
/-! The same-flavor reciprocal matter symmetry transports the literal
complete original lower/upper Bethe equations under node exchange
(x,y)↦(c y,Kc x), c^k=τ. The transformed topological source is
(K^k τ)^-1, so staying at the same source requires τ²K^k=1. The
true on-shell Jacobian is just a simultaneous permutation of nodes. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Matrix Finset
variable {N k:ℕ}{Y:Flavors}{τ c:ℂ}

def actualSameFlavorReciprocalPoint (Y:Flavors)(c:ℂ)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (fun i=>c*upperTuple z i) (fun j=>actualSameFlavorPairProduct Y*c*lowerTuple z j)
def actualSameFlavorReciprocalTau (k:ℕ)(Y:Flavors)(τ:ℂ):ℂ:=
  ((actualSameFlavorPairProduct Y)^k*τ)⁻¹

lemma actual_same_flavor_reciprocal_point_lower (Y:Flavors)(c:ℂ)(z:CoeffPoint N)(i:Fin N):
    lowerTuple (actualSameFlavorReciprocalPoint Y c z) i=c*upperTuple z i:=rfl
lemma actual_same_flavor_reciprocal_point_upper (Y:Flavors)(c:ℂ)(z:CoeffPoint N)(j:Fin N):
    upperTuple (actualSameFlavorReciprocalPoint Y c z) j=actualSameFlavorPairProduct Y*c*lowerTuple z j:=rfl

theorem actual_same_flavor_reciprocal_point_ratio (nc:c≠0)(z:CoeffPoint N)(i j:Fin N)
    (nx:lowerTuple z j≠0)(ny:upperTuple z i≠0):
    upperTuple (actualSameFlavorReciprocalPoint Y c z) j/lowerTuple (actualSameFlavorReciprocalPoint Y c z) i=
      actualSameFlavorPairProduct Y/(upperTuple z i/lowerTuple z j):=by
  rw [actual_same_flavor_reciprocal_point_lower,actual_same_flavor_reciprocal_point_upper]
  field_simp [nc,nx,ny]

theorem actual_same_flavor_reciprocal_point_regular(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z)):=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  refine ⟨fun i=>mul_ne_zero nc (R.2.1 i),fun j=>mul_ne_zero (mul_ne_zero K nc) (R.1 j),?_⟩
  intro i j
  rw [actual_same_flavor_reciprocal_point_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact actual_same_flavor_reciprocal_regular Y ny B (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i)

theorem actual_same_flavor_reciprocal_solution (ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    solutions k (actualSameFlavorReciprocalTau k Y τ) Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z)):=by
  let x:=lowerTuple z;let y:=upperTuple z
  let K:=actualSameFlavorPairProduct Y
  have K0:K≠0:=mul_ne_zero (ny 0) (ny 1)
  have M(i j:Fin N):matter Y (upperTuple (actualSameFlavorReciprocalPoint Y c z) j/lowerTuple (actualSameFlavorReciprocalPoint Y c z) i)=
      matter Y (y i/x j):=by
    rw [actual_same_flavor_reciprocal_point_ratio nc z i j (R.1 j) (R.2.1 i)]
    exact actual_same_flavor_reciprocal_matter Y ny B (div_ne_zero (R.2.1 i) (R.1 j))
  constructor
  · intro i
    unfold lowRow
    simp_rw [M]
    rw [actual_same_flavor_reciprocal_point_lower,mul_pow,C]
    change τ*(y i)^k*(∏j:Fin N,matter Y (y i/x j))=1
    exact (mul_assoc _ _ _).trans (S.2 i)
  · intro j
    unfold highRow
    simp_rw [M]
    rw [actual_same_flavor_reciprocal_point_upper,mul_pow,mul_pow,C]
    change (K^k*τ)⁻¹*(K^k*τ*(x j)^k*(∏i:Fin N,matter Y (y i/x j)))=1
    calc
      _=((K^k*τ)⁻¹*(K^k*τ))*((x j)^k*(∏i:Fin N,matter Y (y i/x j))):=by ring
      _=1:=by rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ K0) nt),one_mul];exact S.1 j

theorem actual_same_flavor_reciprocal_regular_vacuum (ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    {z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    OriginalRegularVacuum k (actualSameFlavorReciprocalTau k Y τ) Y (actualSameFlavorReciprocalPoint Y c z):=by
  have K:actualSameFlavorPairProduct Y≠0:=mul_ne_zero (ny 0) (ny 1)
  refine ⟨?_,?_,actual_same_flavor_reciprocal_point_regular ny B nc z V.2.2.1,
    actual_same_flavor_reciprocal_solution ny B nc nt C z V.2.2.1 V.2.2.2⟩
  · intro i j H;exact V.2.1 (mul_left_cancel₀ nc H)
  · intro i j H;exact V.1 (mul_left_cancel₀ (mul_ne_zero K nc) H)

theorem actual_same_flavor_reciprocal_point_tangent(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N):
    tangentEdge Y (upperTuple (actualSameFlavorReciprocalPoint Y c z) j/lowerTuple (actualSameFlavorReciprocalPoint Y c z) i)=
      -tangentEdge Y (upperTuple z i/lowerTuple z j):=by
  rw [actual_same_flavor_reciprocal_point_ratio nc z i j (R.1 j) (R.2.1 i)]
  exact actual_same_flavor_reciprocal_tangent Y ny B (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i)

theorem actual_same_flavor_reciprocal_logJacobian_matrix(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(q:ℂ)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    originalLogJacobian q Y (lowerTuple z) (upperTuple z)=
      (originalLogJacobian q Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
        (upperTuple (actualSameFlavorReciprocalPoint Y c z))).submatrix (antiNodeExchange N) (antiNodeExchange N):=by
  ext i j
  change originalLogJacobian q Y (lowerTuple z) (upperTuple z) i j=
    originalLogJacobian q Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z)) (antiNodeExchange N i) (antiNodeExchange N j)
  cases i <;>cases j <;>
    simp [originalLogJacobian,edgeJacobian,antiNodeExchange,actual_same_flavor_reciprocal_point_tangent ny B nc z R,sum_neg_distrib] <;>
    split_ifs <;>simp_all <;>ring

theorem actual_same_flavor_reciprocal_Jacobian_det(ny:∀a,Y a≠0)(B:balanced Y)(nc:c≠0)(nt:τ≠0)(C:c^k=τ)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))(S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    (originalJacobian k (actualSameFlavorReciprocalTau k Y τ) Y (lowerTuple (actualSameFlavorReciprocalPoint Y c z))
      (upperTuple (actualSameFlavorReciprocalPoint Y c z))).det=(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det:=by
  rw [original_on_solutions (actual_same_flavor_reciprocal_solution ny B nc nt C z R S),original_on_solutions S,
    actual_same_flavor_reciprocal_logJacobian_matrix ny B nc k z R,Matrix.det_submatrix_equiv_self]

#print axioms actual_same_flavor_reciprocal_solution
#print axioms actual_same_flavor_reciprocal_Jacobian_det
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
