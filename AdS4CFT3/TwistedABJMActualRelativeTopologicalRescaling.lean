import AdS4CFT3.TwistedABJMActualFlavorHolonomyReflectionRows
/-! # Exact nonabelian topological source absorption by relative node scaling

Scale only the upper Cartan node y→c y, c≠0, keeping
the lower node x unchanged. Transform chemical fugacities
Y'=(cY₀,cY₁,Y₂/c,Y₃/c), τ'=τ/c^k. Each genuine normalized
matter letter stays identical at r'=cr, as does the exact
matter factor M and its log slope. Thus every original
regular Bethe solution, including all nonabelian competing
roots, maps to an original solution at the new parameters.
Actual vector Weyl distinctness, physical regularity, and
ordinary on-shell Jacobian are preserved. This is an exact
change of coordinates, not a large-rank approximation.
It allows variable τ to be absorbed locally into the
balanced flavor torus after choosing a nonzero kth root.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ c:ℂ}{Y:Flavors}

def relativeTopologicalFlavor(c:ℂ)(Y:Flavors):Flavors:=![c*Y 0,c*Y 1,Y 2/c,Y 3/c]

def relativeTopologicalRoot(c:ℂ)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (lowerTuple z) (fun j=>c*upperTuple z j)

def relativeTopologicalHolonomy(k:ℕ)(c τ:ℂ):ℂ:=τ/c^k

@[simp] theorem relative_topological_flavor_zero(c:ℂ)(Y:Flavors):
    relativeTopologicalFlavor c Y 0=c*Y 0:=rfl
@[simp] theorem relative_topological_flavor_one(c:ℂ)(Y:Flavors):
    relativeTopologicalFlavor c Y 1=c*Y 1:=rfl
@[simp] theorem relative_topological_flavor_two(c:ℂ)(Y:Flavors):
    relativeTopologicalFlavor c Y 2=Y 2/c:=rfl
@[simp] theorem relative_topological_flavor_three(c:ℂ)(Y:Flavors):
    relativeTopologicalFlavor c Y 3=Y 3/c:=rfl

@[simp] theorem relative_topological_root_lower(c:ℂ)(z:CoeffPoint N)(i:Fin N):
    lowerTuple (relativeTopologicalRoot c z) i=lowerTuple z i:=rfl
@[simp] theorem relative_topological_root_upper(c:ℂ)(z:CoeffPoint N)(j:Fin N):
    upperTuple (relativeTopologicalRoot c z) j=c*upperTuple z j:=rfl

theorem relative_topological_flavor_nonzero(nc:c≠0)(ny:∀a,Y a≠0):
    ∀a,relativeTopologicalFlavor c Y a≠0:=by
  intro a
  fin_cases a <;>simp only [relative_topological_flavor_zero,relative_topological_flavor_one,
    relative_topological_flavor_two,relative_topological_flavor_three] <;>
    first | exact mul_ne_zero nc (ny _) | exact div_ne_zero (ny _) nc

theorem relative_topological_flavor_balanced(nc:c≠0)(B:balanced Y):
    balanced (relativeTopologicalFlavor c Y):=by
  unfold balanced at *
  rw [Fin.prod_univ_four] at *
  simp only [relative_topological_flavor_zero,relative_topological_flavor_one,
    relative_topological_flavor_two,relative_topological_flavor_three]
  field_simp [nc]
  linear_combination B

theorem relative_topological_flavor_inverse(nc:c≠0)(Y:Flavors):
    relativeTopologicalFlavor c⁻¹ (relativeTopologicalFlavor c Y)=Y:=by
  funext a
  fin_cases a <;>simp [nc,div_eq_mul_inv,←mul_assoc]

theorem relative_topological_root_inverse(nc:c≠0)(z:CoeffPoint N):
    relativeTopologicalRoot c⁻¹ (relativeTopologicalRoot c z)=z:=by
  funext a
  cases a with
  | inl i=>rfl
  | inr j=>change c⁻¹*(c*z (.inr j))=z (.inr j);rw [←mul_assoc,inv_mul_cancel₀ nc,one_mul]

theorem relative_topological_holonomy_inverse(k:ℕ)(nc:c≠0)(τ:ℂ):
    relativeTopologicalHolonomy k c⁻¹ (relativeTopologicalHolonomy k c τ)=τ:=by
  unfold relativeTopologicalHolonomy
  rw [inv_pow,div_inv_eq_mul,div_mul_cancel₀ _ (pow_ne_zero _ nc)]

theorem relative_topological_numerator(nc:c≠0)(Y:Flavors)(r:ℂ):
    numerator (relativeTopologicalFlavor c Y) (c*r)=numerator Y r:=by
  unfold numerator
  simp only [relative_topological_flavor_two,relative_topological_flavor_three]
  field_simp [nc] <;>ring

theorem relative_topological_denominator(c:ℂ)(Y:Flavors)(r:ℂ):
    denominator (relativeTopologicalFlavor c Y) (c*r)=c^2*denominator Y r:=by
  unfold denominator
  simp only [relative_topological_flavor_zero,relative_topological_flavor_one]
  ring

theorem relative_topological_regular_iff(nc:c≠0)(Y:Flavors)(r:ℂ):
    regular (relativeTopologicalFlavor c Y) (c*r)↔regular Y r:=by
  unfold regular
  rw [relative_topological_numerator nc,relative_topological_denominator,mul_ne_zero_iff]
  simp [nc]

theorem relative_topological_matter(nc:c≠0)(Y:Flavors)(r:ℂ):
    matter (relativeTopologicalFlavor c Y) (c*r)=matter Y r:=by
  unfold matter
  rw [relative_topological_numerator nc,relative_topological_denominator]
  simp only [relative_topological_flavor_zero,relative_topological_flavor_one]
  rw [show c*Y 0*(c*Y 1)=c^2*(Y 0*Y 1) by ring]
  calc
    _ = (c^2*(Y 0*Y 1*numerator Y r))/(c^2*denominator Y r) := by rw [←mul_div_assoc];ring
    _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero _ nc),mul_div_assoc]

theorem relative_topological_letter(nc:c≠0)(ny:∀a,Y a≠0)(r:ℂ):
    normalizedLetter (relativeTopologicalFlavor c Y) (c*r)=normalizedLetter Y r:=by
  funext a
  fin_cases a
  · change c*r/(c*Y 0)=r/Y 0
    exact mul_div_mul_left _ _ nc
  · change c*r/(c*Y 1)=r/Y 1
    exact mul_div_mul_left _ _ nc
  · change (Y 2/c)*(c*r)=Y 2*r
    field_simp [nc]
  · change (Y 3/c)*(c*r)=Y 3*r
    field_simp [nc]

theorem relative_topological_tangent(nc:c≠0)(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    tangentEdge (relativeTopologicalFlavor c Y) (c*r)=tangentEdge Y r:=by
  rw [actual_slope_orientations _ _ ((relative_topological_regular_iff nc Y r).mpr R)
    (relative_topological_flavor_nonzero nc ny),actual_slope_orientations _ _ R ny]
  unfold fourSlope
  rw [relative_topological_letter nc ny]

theorem relative_topological_ratio(c:ℂ)(z:CoeffPoint N)(i j:Fin N):
    upperTuple (relativeTopologicalRoot c z) j/lowerTuple (relativeTopologicalRoot c z) i=
      c*(upperTuple z j/lowerTuple z i):=by simp [div_eq_mul_inv,mul_assoc]

theorem relative_topological_regular(nc:c≠0)(z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z)):=by
  refine ⟨R.1,fun j=>mul_ne_zero nc (R.2.1 j),?_⟩
  intro i j
  rw [relative_topological_ratio]
  exact (relative_topological_regular_iff nc Y _).mpr (R.2.2 i j)

theorem relative_topological_solution(nc:c≠0)(z:CoeffPoint N)
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    solutions k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z)):=by
  constructor
  · intro i
    unfold lowRow
    simp_rw [relative_topological_ratio,relative_topological_matter nc]
    exact S.1 i
  · intro j
    unfold highRow
    simp_rw [relative_topological_ratio,relative_topological_matter nc]
    simp only [relative_topological_root_upper,relativeTopologicalHolonomy,mul_pow]
    calc
      _ = highRow k τ Y (lowerTuple z) (upperTuple z) j := by
        unfold highRow
        field_simp [pow_ne_zero k nc]
      _ = 1 := S.2 j

theorem relative_topological_original_regular(nc:c≠0){z:CoeffPoint N}(V:OriginalRegularVacuum k τ Y z):
    OriginalRegularVacuum k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y) (relativeTopologicalRoot c z):=by
  refine ⟨V.1,?_,relative_topological_regular nc z V.2.2.1,relative_topological_solution nc z V.2.2.2⟩
  intro i j E
  exact V.2.1 (mul_left_cancel₀ nc E)

theorem relative_topological_log_jacobian(nc:c≠0)(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    originalLogJacobian (k:ℂ) (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z):=by
  unfold originalLogJacobian
  apply congrArg (edgeJacobian (k:ℂ))
  funext i j
  rw [relative_topological_ratio,relative_topological_tangent nc ny (R.2.2 i j)]

theorem relative_topological_original_jacobian(nc:c≠0)(ny:∀a,Y a≠0)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    originalJacobian k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y)
      (lowerTuple (relativeTopologicalRoot c z)) (upperTuple (relativeTopologicalRoot c z))=
      originalJacobian k τ Y (lowerTuple z) (upperTuple z):=by
  rw [original_on_solutions (relative_topological_solution nc z S),original_on_solutions S,
    relative_topological_log_jacobian nc ny z R]

#print axioms relative_topological_original_regular
#print axioms relative_topological_original_jacobian
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
