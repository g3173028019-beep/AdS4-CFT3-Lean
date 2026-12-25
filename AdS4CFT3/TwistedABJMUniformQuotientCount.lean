import AdS4CFT3.TwistedABJMJointQuotientSmooth
import AdS4CFT3.TwistedABJMActiveQuotientFinity
/-! # Uniform finite rank count independent of chemical parameters
The auxiliary pure-leading count can be made uniform over every
balanced complex-mass point at fixed rank, level and twist τ.
The same universal two-node remainder polynomials are used;
specializing the eight chemical and inverse variables to constants
cannot increase total degree. This bound does not assert that the
actual number is constant or include singular quotient zeros. -/
noncomputable section
open scoped Classical Matrix Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset MvPolynomial
variable {N:ℕ}

theorem totalDegree_linear_specialization {σ υ:Type*}
    (p:MvPolynomial σ ℂ)(x:σ→MvPolynomial υ ℂ)
    (L:∀i,(x i).totalDegree≤1):
    (eval₂Hom C x p).totalDegree≤p.totalDegree:=by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,Finsupp.prod]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (sum_le_sum (fun i _=>
    (totalDegree_pow (x i) (d i)).trans (by nlinarith [L i])))
  exact le_totalDegree hd

def universalRowPolynomial(k:ℕ)(τ:ℂ)(u:CoeffIndex N):MvPolynomial (JointVar N) ℂ:=
  match u with
  | .inl i=>(quotientLowerR k (jointY (N:=N)) jointYi jointC).coeff i.val
  | .inr j=>(quotientUpperR k (MvPolynomial.C τ) (jointY (N:=N)) jointYi jointC).coeff j.val

def freezeChemicals(Y:Flavors):JointVar N→MvPolynomial (CoeffIndex N) ℂ:=
  Sum.elim (fun a=>MvPolynomial.C (Y a))
    (Sum.elim (fun a=>MvPolynomial.C ((Y a)⁻¹)) MvPolynomial.X)

theorem freezeChemicals_degree(Y:Flavors)(i:JointVar N):
    (freezeChemicals Y i).totalDegree≤1:=by
  rcases i with a|(a|u) <;> simp [freezeChemicals]

theorem freezeChemicals_actual_row(k:ℕ)(τ:ℂ)(Y:Flavors)(u:CoeffIndex N):
    eval₂Hom MvPolynomial.C (freezeChemicals Y) (universalRowPolynomial k τ u)=
      quotientRowPolynomial k τ Y u:=by
  let f:=eval₂Hom MvPolynomial.C (freezeChemicals (N:=N) Y)
  have y:f∘jointY=(fun a=>MvPolynomial.C (Y a)):=by
    funext a;simp [f,jointY,freezeChemicals]
  have yi:f∘jointYi=(fun a=>MvPolynomial.C ((Y a)⁻¹)):=by
    funext a;simp [f,jointYi,freezeChemicals]
  have c:f∘jointC=(MvPolynomial.X:CoeffIndex N→MvPolynomial (CoeffIndex N) ℂ):=by
    funext i;simp [f,jointC,freezeChemicals]
  rcases u with i|j
  · change f ((quotientLowerR k jointY jointYi jointC).coeff i.val)=_
    rw [←Polynomial.coeff_map,quotientLowerR_map,y,yi,c]
    rfl
  · change f ((quotientUpperR k (MvPolynomial.C τ) jointY jointYi jointC).coeff j.val)=_
    rw [←Polynomial.coeff_map,quotientUpperR_map,y,yi,c]
    simp [f,quotientRowPolynomial]

def universalDegreeBox(N k:ℕ)(τ:ℂ):ℕ:=
  (∑u:CoeffIndex N,(universalRowPolynomial k τ u).totalDegree)+1

theorem quotientDegreeBox_le_universal(N k:ℕ)(τ:ℂ)(Y:Flavors):
    quotientDegreeBox N k τ Y≤universalDegreeBox N k τ:=by
  unfold quotientDegreeBox universalDegreeBox
  gcongr with u
  rw [←freezeChemicals_actual_row]
  exact totalDegree_linear_specialization _ _ (freezeChemicals_degree Y)

theorem uniform_active_quotient_cardinality(N k:ℕ)(τ:ℂ)(Y:Flavors)
    [Fintype (ActiveQuotientPoint N k τ Y)]:
    Fintype.card (ActiveQuotientPoint N k τ Y)≤(universalDegreeBox N k τ)^(2*N):=by
  have H:=finite_active_coefficient_list_bound
    (fun x:ActiveQuotientPoint N k τ Y=>x.val) Subtype.val_injective
    (fun x=>x.property.1.2) (fun x=>x.property.2)
  exact H.trans (Nat.pow_le_pow_left (quotientDegreeBox_le_universal N k τ Y) _)

theorem uniform_active_original_orbit_cardinality(N k:ℕ)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)[Fintype (Quotient (activeWeylSetoid N k τ Y))]:
    Fintype.card (Quotient (activeWeylSetoid N k τ Y))≤(universalDegreeBox N k τ)^(2*N):=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [Fintype.card_congr (actualActiveWeylQuotientEquiv ny B)]
  exact uniform_active_quotient_cardinality N k τ Y

#print axioms uniform_active_original_orbit_cardinality
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
